module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Proof


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
open P2 SharedCat

variable {R : Realization} [R.World] {p ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps qs : List (Cut (STw ℓ I))}
variable {x y : I} {s : Cut ℝ}
variable {E H : Cut Seam}

/-- Ratio and return in y,x orientation. -/
lemma formulas
    (prime : p ≠ ℓ)
    (pin : S.Killed ps (STw.ordPin ℓ x (WKey.duration (.finite (ratPlace p)) s)))
    {k : ℕ}
    (span : ∀ z z', 0 < E.val z → 0 < E.val z' → |z.t - z'.t| < Real.log p.val)
    (near : ∀ z z', 0 < E.val z → 0 < H.val z' →
      |z.t - z'.t - k * Real.log p.val| < Real.log p.val) :
    Formulas S ps p x E H k := by
  exact formulas_impl prime pin span near

private lemma positive_rev {A : Cut Seam} {z : TimeAxis}
    (h : 0 < (revCut A).val z) : 0 < A.val z⁻¹ := by
  change 0 < A.val.toProfile.transpose z at h
  rw [Profile.transpose_apply] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr z.R_pos.le)

lemma trip
    (prime : p ≠ ℓ)
    (pin : S.Killed ps (STw.ordPin ℓ x (WKey.duration (.finite (ratPlace p)) s)))
    {P Q : Cut Seam} {k : ℕ}
    (span : ∀ z z', 0 < P.val z → 0 < P.val z' → |z.t - z'.t| < Real.log p.val)
    (near : ∀ z z', 0 < P.val z → 0 < Q.val z' →
      |z'.t - z.t - k * Real.log p.val| < Real.log p.val)
    {w b a c t u U V}
    (hr : (rise w x c a).Admits S ps)
    (he : (hop w y x b a (revCut P) t U).Admits S ps)
    (hh : (hop w x y c b Q u V).Admits S ps)
    (cost : 0 ≤ STw.ofTT ℓ (rise w x c a).cost +
        STw.ofTT ℓ (hop w y x b a (revCut P) t U).cost +
        STw.ofTT ℓ (hop w x y c b Q u V).cost) :
    (((rise w x c a).eval S ps).comp ((hop w y x b a (revCut P) t U).eval S ps)).comp
        ((hop w x y c b Q u V).eval S ps) =
      (p.val ^ k) • ((Sat.id _).relax cost) := by
  obtain ⟨H,rfl⟩ : ∃ H, revCut H = Q := ⟨_,revCut_revCut Q⟩
  apply (formulas prime pin (E:=revCut P) (H:=H) ?_ ?_).trip hr he hh cost
  · intro z z' hz hz'
    simpa [sub_eq_add_neg,add_comm] using span _ _ (positive_rev hz') (positive_rev hz)
  · intro z z' hz hz'
    have ht : 0 < (revCut H).val z'⁻¹ :=
      positive_rev (by rwa [revCut_revCut])
    simpa [sub_eq_add_neg,add_comm] using near _ _ (positive_rev hz) ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
