module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.RefineEstimate

/-! Reduction to subbands, with a summable local error. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand

variable {L : ℝ} {I J K : FBand L}

structure Bisect (I J K : FBand L) : Prop where
  lo : I.lo = J.lo
  cut : J.hi = K.lo
  hi : K.hi = I.hi

namespace Bisect

variable (h : Bisect I J K)
include h

lemma left : J ≤ I :=
  ⟨h.lo.le, h.cut.trans_le (K.lt.le.trans h.hi.le)⟩

lemma right : K ≤ I :=
  ⟨h.lo.trans_le (J.lt.le.trans h.cut.le), h.hi.le⟩

lemma len : I.len = J.len + K.len := by
  unfold FBand.len
  linarith [h.lo,h.cut,h.hi]

lemma moment : I.moment = J.moment + K.moment := by
  unfold FBand.moment upper lower
  rw [h.lo,h.cut,h.hi]
  ring

lemma shift (s) : (I.shift s).Bisect (J.shift s) (K.shift s) :=
  ⟨congrArg (·+s) h.lo,congrArg (·+s) h.cut,congrArg (·+s) h.hi⟩

lemma region : I.region = J.region ∪ K.region := by
  unfold FBand.region
  rw [h.lo,h.cut,← h.hi,
    Set.Ioc_union_Ioc_eq_Ioc (J.lt.le.trans h.cut.le) K.lt.le]

lemma disjoint : Disjoint J.region K.region := by
  exact Set.disjoint_left.mpr fun _ j k => k.1.not_ge (j.2.trans h.cut.le)

end Bisect

lemma exists_bisect (I : FBand L) :
    ∃ J K, Bisect I J K ∧ J.len = I.len / 2 ∧ K.len = I.len / 2 := by
  have := I.lt
  have := I.short
  refine ⟨⟨I.lo,(I.lo+I.hi)/2,by linarith,by linarith⟩,
    ⟨(I.lo+I.hi)/2,I.hi,by linarith,by linarith⟩,⟨rfl,rfl,rfl⟩,?_,?_⟩ <;>
    simp only [len] <;> ring

lemma bisect (P : FBand L → Prop) {δ : ℝ} (pos : 0 < δ)
    (localCase : ∀ J, J ≤ I → J.len ≤ δ → P J)
    (join : ∀ A B C, Bisect A B C → A ≤ I → P B → P C → P A) :
    P I := by
  have all (n : ℕ) : ∀ J, J ≤ I → J.len ≤ 2^n * δ → P J := by
    induction n with
    | zero => simpa using localCase
    | succ n ih =>
      intro J h len
      obtain ⟨A,B,e,la,lb⟩ := J.exists_bisect
      rw [pow_succ] at len
      exact join _ _ _ e h
        (ih A (e.left.trans h) (by linarith))
        (ih B (e.right.trans h) (by linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (I.len/δ) (show (1:ℝ) < 2 by norm_num)
  exact all n I le_rfl ((div_lt_iff₀ pos).mp hn).le

lemma vanish (f : FBand L → ℝ) (C : ℝ)
    (rough : ∀ J, J ≤ I → f J ≤ C * J.len * J.moment)
    (join : ∀ A B D, Bisect A B D → A ≤ I → f A ≤ f B + f D) :
    f I ≤ 0 := by
  by_cases c : C ≤ 0
  · exact (rough I le_rfl).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg c I.len_pos.le) I.moment_pos.le)
  refine le_of_forall_pos_le_add fun ε h => ?_
  let q := ε / I.moment
  have qp : 0 < q := div_pos h I.moment_pos
  have qi : q * I.moment = ε := div_mul_cancel₀ _ I.moment_pos.ne'
  rw [zero_add,← qi]
  replace c := not_le.mp c
  refine bisect (fun J => f J ≤ q * J.moment) (div_pos qp c) ?_ ?_
  · intro J j len
    exact (rough J j).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀' c).mp len) J.moment_pos.le)
  · intro A B D e h l r
    rw [e.moment,mul_add]
    exact (join A B D e h).trans (add_le_add l r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand
