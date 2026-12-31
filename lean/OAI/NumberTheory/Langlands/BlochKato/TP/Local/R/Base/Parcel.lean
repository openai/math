module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Burst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Fee

/-!
# Charging for masks, with no factor of number of colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open scoped ENNReal

variable {l h b u : ℝ}

lemma up_mass (he : Fray e) (n) (hd : B.Hot a d) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    B.E.length (B.H a e n t d) ≤
      mr (((B.F n).up (B.cuts a e (t+u)) (B.plus a d hu)).cycles 0) := by
  let t' := (B.thin a n e d ht (le_add_of_nonneg_right hu)).map.cycles 0
  have h : mr t' = B.E.length (B.H a e n t d) := by
    rw [mr, LinearMap.range_eq_top.mpr (B.thin_surj a he n ht (le_add_of_nonneg_right hu) hd)]
    simp
  rw [← h]
  apply mr.of_ker
  intro x hx
  exact Subtype.ext (B.thin_zero a he ht hu (congrArg Subtype.val hx))

namespace Fee

variable {B a} {F : GField} (fee : B.Fee a e F u) (he : e.Sash l h b)
include fee he

lemma cover (n) (hd : B.Hot a d) (ht : 0 ≤ t) :
    ∑ σ, B.E.length (B.H a (e.piece F σ) n t d) ≤
      B.E.length (B.H a e n (t+u) (d + B.tick a.x u)) := by
  have k := fee.tariff n (add_nonneg ht fee.nn)
  exact (Finset.sum_le_sum (fun σ _ => B.up_mass a (he.piece F σ).fray n hd ht fee.nn)).trans
    (mr.cover _ _ (k.patch_cycles le_rfl (B.plus a d fee.nn) 0))

lemma split (n) (hd : B.Hot a d) (ht : 0 ≤ t) (r) :
    B.mass a he.fray n d ht r ≤
      ∑ σ, B.mass a (he.piece F σ).fray n d (add_nonneg ht fee.nn) r := by
  have hu := add_nonneg ht fee.nn
  have k := fee.tariff n hu
  have le : t ≤ t+u := le_add_of_nonneg_right fee.nn
  rw [mass, ← mr.surj _ _ (B.thin_surj a he.fray n ht le hd)]
  refine mr.split _ _ (fun σ => ((k.cover σ).map d).cycles 0) (fun x hx => ?_)
  rw [LinearMap.comp_apply, ← B.op_to a he.fray hu he.fray ht _ le_rfl]
  refine Subtype.ext (fee.joint he.fray ht (fun σ => ?_))
  exact congrArg Subtype.val
    ((B.op_to a he.fray hu _ hu ((k.cover σ).to d) le_rfl r x).trans (hx σ))

lemma charge (hd : B.Hot a d) (ht : 0 ≤ t) (r) (err : ℝ≥0∞)
    (small : ∀ σ, B.mass a (he.piece F σ).fray n d (add_nonneg ht fee.nn) r ≤
      err * B.E.length (B.H a (e.piece F σ) n (t+u) d)) :
    B.mass a he.fray n d ht r ≤
      err * B.E.length (B.H a e n (t+u+u) (d + B.tick a.x u)) := by
  refine (fee.split he n hd ht r).trans ((Finset.sum_le_sum (fun σ _ => small σ)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (fee.cover he n hd (add_nonneg ht fee.nn))

end Fee
end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
