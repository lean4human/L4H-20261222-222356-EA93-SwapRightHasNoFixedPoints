import Target

theorem rightArrangement_step (t i : ℕ) :
    rightArrangement (t+1) i =
      if i = t+1 then rightArrangement t (t+1 + rightArrangement t (t+2))
      else if i = t+1 + rightArrangement t (t+2) then rightArrangement t (t+1)
      else rightArrangement t i := rfl

theorem rightArrangement_pos (t i : ℕ) (hi : 0 < i) : 0 < rightArrangement t i := by
  induction t generalizing i with
  | zero => exact hi
  | succ t ih =>
    rw [rightArrangement_step]
    split
    · apply ih
      omega
    · split
      · exact ih _ (by omega)
      · exact ih _ hi

theorem rightArrangement_future (t n i : ℕ) (hnt : t < n) (hit : t < i)
    (h : rightArrangement t i = n) : i = n := by
  induction t generalizing i with
  | zero => exact h
  | succ t ih =>
    rw [rightArrangement_step] at h
    have hi : i ≠ t+1 := by omega
    rw [ite_eq_right hi] at h
    split at h
    · have h' := ih (i := t+1) (by omega) (by omega) h
      omega
    · exact ih (i := i) (by omega) (by omega) h

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn he
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change rightArrangement (t+1) (t+1) = t+1 at he
  rw [rightArrangement_step,ite_eq_left rfl] at he
  have hp := rightArrangement_pos t (t+2) (by omega)
  have ho := rightArrangement_future t (t+1) (t+1+rightArrangement t (t+2))
    (by omega) (by omega) he
  omega
