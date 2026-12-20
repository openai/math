module

public import OAI.NumberTheory.BSD.C14.Dual.Spec
public import OAI.NumberTheory.BSD.C03.Place.Loss
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Rebate inequalities

Specialization can enlarge intersections. Across a bundle arrow, a
relative intersection deficit (local intersection minus specializing
the generic intersection) equals a relative image deficit (specialized
image minus local image). It is nonnegative and, for rational inputs,
paid for by fee savings. The latter is the dual form of `altLoss_le`
(and its version summing over places).

We also record the case of a simple image; and of sorting two cuts in
the same bundle. In particular specialization preserves meets and
joins of clear cuts exactly.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

theorem len_dgrade {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y)
    (U : Y.DCut) (V : X.DCut) :
    len (U ⊓ f.dcomap V) + len (V ⊔ f.dmap U) = len U + len V := by
  have h := f.gap_dmap U V
  rw [gap_eq_sup, sup_comm, gap] at h
  cash only [h]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {B D : A.Bundle}

/-- Interpret primal regret as a dual fee saving. -/
theorem Bundle.Hom.regret_dual (f : B ⟶ᵦ D) (X : D.DCut) (Y : B.DCut) :
    f.regret (ofDual Y) (ofDual X) = D.fee X + B.fee Y -
      (D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X)) := by
  simp only [regret, fee, ofDual_inf, ofDual_sup, Hom.ofDual_dmap, Hom.ofDual_dcomap]
  abel

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ)

/-- Interpret primal loss as a relative intersection deficit. -/
theorem altLoss_dual (f : B ⟶ᵦ D) (X : D.DCut) (Y : B.DCut) :
    v.altLoss t f (ofDual Y) (ofDual X) =
      v.n * (len (v.dsp t D X ⊓ ((v.redL t).map f.obj).dcomap (v.dsp t B Y)) -
        len (v.dsp t D (X ⊓ f.fiber.dcomap Y))) := by
  simp only [altLoss, DCut.len_def, ofDual_inf, ofDual_dsp, Hom.ofDual_dcomap]
  rw [← wrapRHom_red, wrapRHom_map, ← map_sup, sub_sub_sub_cancel_left,
    len_wrapR, len_wrapR, ord_len, ord_len, ← sub_div, mul_div_cancel₀ _ v.n_pos.ne']

end BarePlace

namespace Place

variable [A.Tensor]
section
variable (v : A.Place) (t : ℝ) (f : B ⟶ᵦ D) (X : D.DCut) (Y : B.DCut)

/-- Relative intersection deficit. -/
def deficit : ℝ :=
  len (v.dspec t D X ⊓ ((v.redL t).map f.obj).dcomap (v.dspec t B Y)) -
  len (v.dspec t D (X ⊓ f.fiber.dcomap Y))

theorem deficit_nonneg : 0 ≤ v.deficit t f X Y :=
  sub_nonneg.mpr (len_mono (le_inf (v.dspec_mono t D inf_le_left)
    (v.le_dcomap_dspec t f inf_le_right)))

theorem deficit_image :
    v.deficit t f X Y =
      len (v.dspec t B (Y ⊔ f.fiber.dmap X)) -
        len (v.dspec t B Y ⊔ ((v.redL t).map f.obj).dmap (v.dspec t D X)) := by
  rw [deficit, sub_eq_sub_iff_add_eq_add, Hom.len_dgrade, add_comm
    (len (v.dspec t B (Y ⊔ _)))]
  simp only [len_dspec, ← mul_add, Hom.len_dgrade]

variable {X Y}

theorem deficit_eq_altLoss (hx : D.DGood X) (hy : B.DGood Y) :
    v.n * v.deficit t f X Y = v.altLoss t f (ofDual Y) (ofDual X) := by
  rw [deficit, v.dspec_eq_dsp t hx, v.dspec_eq_dsp t hy,
    v.dspec_eq_dsp t (hx.inf (hy.dcomap f)), v.altLoss_dual]

theorem rebate (hx : D.DGood X) (hy : B.DGood Y) :
    D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X) +
      v.n * v.deficit t f X Y ≤ D.fee X + B.fee Y := by
  rw [v.deficit_eq_altLoss t f hx hy, add_comm, ← le_sub_iff_add_le, ← f.regret_dual]
  exact v.altLoss_le f hy.good hx.good t

end

theorem sum_rebate {ι : Type*} (v : ι → A.Place) (t : ι → ℝ)
    (f : B ⟶ᵦ D) {X : D.DCut} {Y : B.DCut} (hx : D.DGood X) (hy : B.DGood Y)
    (S : Finset ι) (hc : (S : Set ι).Pairwise fun i j => (v i).coprime (v j)) :
    D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X) +
      ∑ i ∈ S, (v i).n * (v i).deficit (t i) f X Y ≤ D.fee X + B.fee Y := by
  simp_rw [deficit_eq_altLoss _ _ f hx hy]
  rw [add_comm, ← le_sub_iff_add_le, ← f.regret_dual]
  exact BarePlace.sum_altLoss_le _ t f hy.good hx.good S hc

/-! ### Special cases -/

variable (v : A.Place) (t : ℝ)

/-- Image deficit. -/
theorem rebate_image (f : B ⟶ᵦ D) {X : D.DCut} (hx : D.DGood X) :
    D.fee (X ⊓ f.fiber.dker) + B.fee (f.fiber.dmap X) +
      v.n * (len (v.dspec t B (f.fiber.dmap X)) -
        len (((v.redL t).map f.obj).dmap (v.dspec t D X))) ≤ D.fee X := by
  simpa [deficit_image] using v.rebate t f hx B.dgood_bot

theorem rebate_pull (f : B ⟶ᵦ D) {Y : B.DCut} (hy : B.DGood Y) :
    D.fee (f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.drange) +
      v.n * (len (((v.redL t).map f.obj).dcomap (v.dspec t B Y)) -
        len (v.dspec t D (f.fiber.dcomap Y))) ≤ D.mass + B.fee Y := by
  simpa [deficit] using v.rebate t f D.dgood_top hy

variable {X Y : B.DCut}

theorem deficit_id (X Y : B.DCut) :
    v.deficit t B.id X Y = len (v.dspec t B X ⊓ v.dspec t B Y) -
      len (v.dspec t B (X ⊓ Y)) := by
  simp [deficit]

theorem deficit_id_sup (X Y : B.DCut) :
    v.deficit t B.id X Y = len (v.dspec t B (X ⊔ Y)) -
      len (v.dspec t B X ⊔ v.dspec t B Y) := by
  simp only [deficit_image, Bundle.id_fiber, Bundle.id_obj, AddFun.map_id, Hom.id_dmap,
    sup_comm Y X, sup_comm (v.dspec t B Y) (v.dspec t B X)]

theorem rebate_id (hx : B.DGood X) (hy : B.DGood Y) :
    B.fee (X ⊓ Y) + B.fee (X ⊔ Y) +
      v.n * (len (v.dspec t B X ⊓ v.dspec t B Y) - len (v.dspec t B (X ⊓ Y))) ≤
      B.fee X + B.fee Y := by
  simpa [deficit_id, sup_comm Y X] using v.rebate t B.id hx hy

theorem deficit_id_zero (hx : B.DGood X) (hy : B.DGood Y)
    (he : B.fee (X ⊓ Y) + B.fee (X ⊔ Y) = B.fee X + B.fee Y) :
    v.deficit t B.id X Y = 0 := by
  refine le_antisymm ?_ (v.deficit_nonneg ..)
  have r := v.rebate_id t hx hy
  rw [← deficit_id, he, add_le_iff_nonpos_right] at r
  by_contra! h
  exact (mul_pos v.n_pos h).not_ge r

theorem dclear_deficit_id (hx : B.DClear X) (hy : B.DClear Y) :
    v.deficit t B.id X Y = 0 := by
  have hn := hx.neutral
  have hi := hn.fee_nonneg (hx.dgood.inf hy.dgood)
  have hs := hn.fee_nonneg (hx.dgood.sup hy.dgood)
  apply v.deficit_id_zero t hx.dgood hy.dgood
  refine le_antisymm (B.fee_submod hx.dgood hy.dgood) ?_
  simpa only [hx.fee_eq_zero, hy.fee_eq_zero] using add_le_add hi hs

theorem dclear_dspec_inf (hx : B.DClear X) (hy : B.DClear Y) :
    v.dspec t B (X ⊓ Y) = v.dspec t B X ⊓ v.dspec t B Y := by
  refine eq_of_len_eq (le_inf (v.dspec_mono _ _ inf_le_left)
    (v.dspec_mono _ _ inf_le_right)) ?_
  rw [eq_comm, ← sub_eq_zero, ← deficit_id, v.dclear_deficit_id t hx hy]

theorem dclear_dspec_sup (hx : B.DClear X) (hy : B.DClear Y) :
    v.dspec t B (X ⊔ Y) = v.dspec t B X ⊔ v.dspec t B Y := by
  symm
  refine eq_of_len_eq (sup_le (v.dspec_mono _ _ le_sup_left)
    (v.dspec_mono _ _ le_sup_right)) ?_
  rw [eq_comm, ← sub_eq_zero, ← deficit_id_sup, v.dclear_deficit_id t hx hy]

end Place
end OAI.NumberTheory.BSD.AC
