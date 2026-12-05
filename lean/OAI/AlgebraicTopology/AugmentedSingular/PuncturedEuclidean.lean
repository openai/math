module

public import OAI.AlgebraicTopology.AugmentedComplex.ConcentratedHomology

namespace OAI

@[expose] public section

/-!
# Punctured Euclidean space on arbitrary point, in all dimensions (including 0).

Directions for MV: instead of deleted north/south pole on a sphere, delete two rays on a line
through the puncture in `ℝ × V`; overlap retracts to a punctured `V`.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex Suspension
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {V : Type v} [TopologicalSpace V] {n : ℕ}
variable (x : V)
abbrev punct : Set V := {x}ᶜ
abbrev Punct := ↥(punct x)
abbrev PuncturedProduct := Punct ((0 : ℝ), x)

namespace PuncturedProduct
-- x,y coordinates in factor order
abbrev Side (e : ℝ) := {w : PuncturedProduct x | e*w.val.1>0 ∨ w.val.2 ≠ x}
theorem open_s [T2Space V] (e : ℝ) : IsOpen (Side x e) :=
 (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst)).union
   (isOpen_ne_fun continuous_subtype_val.snd continuous_const)
lemma cover_interiors [T2Space V] : Set.univ ⊆ interior (Side x 1) ∪ interior (Side x (-1)) := by
 rw [(open_s x 1).interior_eq, (open_s x (-1)).interior_eq]; rintro y _
 by_cases p : y.val.2 = x
 · have a : y.val.1 ≠ 0 := fun e => y.2 (show y.val = (0, x) from Prod.ext e p)
   rcases lt_or_gt_of_ne a with h|h
   · exact Or.inr (Or.inl (mul_pos_of_neg_of_neg (by norm_num) h))
   exact Or.inl (Or.inl (mul_pos (by norm_num) h))
 exact Or.inl (Or.inr p)

variable {x}
def mk' {e : ℝ} (a : ℝ) (y : V) (p : e*a>0 ∨ y ≠ x) : Side x e :=
 ⟨⟨(a, y), fun h => by
   replace h : (a, y) = (0, x) := h
   rw [Prod.mk.injEq] at h; rcases p with u|u; simp [h.1] at u; exact u h.2⟩, p⟩
variable (x)
def projection (e : ℝ) : C(Side x e, V) :=
    ⟨fun z => z.val.val.2, (continuous_subtype_val.comp continuous_subtype_val).snd⟩
variable {e : ℝ} (h : 0<e*e)
def constantSection : C(V, Side x e) where
 toFun y := mk' e y (Or.inl h)
 continuous_toFun := by
   apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

def slide {x : V} (a : ℝ) (y : Side x e) := (1-a)*e + a*y.val.val.1
include h in
omit [TopologicalSpace V] in
lemma slide_mem (y : Side x e) (t : I) : 0 < e*slide t y ∨ y.val.val.2 ≠ x := by
 rcases y.property with p|p
 · refine Or.inl ?_; rw [slide, mul_add, show e*((1-(t : ℝ))*e) = (1-t.val)*(e*e) by ring, show e*(t.val*_) = t.val*(e*y.val.val.1) by ring]
   by_cases u : t.val = 0; simp [u, h]
   exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) h.le) (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm u)) p)
 exact Or.inr p

-- Equivalences

def homotopyEquiv_factor : (Side x e) ≃ₕ V where
 toFun := projection x e
 invFun := constantSection x h
 left_inv := by
   let y (w : I × Side x e) : Side x e := mk' (slide w.1 w.2) w.2.val.val.2 (slide_mem x h w.2 w.1)
   refine ⟨{ toFun := y
             continuous_toFun := ?_
             map_zero_left := ?_
             map_one_left := ?_ }⟩
   · dsimp only [y]; apply Continuous.subtype_mk; apply Continuous.subtype_mk; dsimp [slide]; fun_prop
   · intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change slide (0 : I) z = e; simp [slide]
   intro z; refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)); change slide (1 : I) z = z.val.val.1; simp [slide]
 right_inv := ContinuousMap.Homotopic.refl _

omit [TopologicalSpace V] in
lemma mem_overlap {y : PuncturedProduct x} : y ∈ Side x 1 ∩ Side x (-1) ↔ y.val.2 ≠ x := by
 change ( _ ∨ y.val.2 ≠ x) ∧ (_ ∨ y.val.2 ≠ x) ↔ _; rw [← and_or_right]; simp; grind

def overlapHomeomorph : (↥(Side x 1 ∩ Side x (-1))) ≃ₜ ℝ × Punct x where
 toFun w := (w.val.val.1, ⟨w.val.val.2, (mem_overlap x).mp w.2⟩)
 invFun w := by
   refine ⟨⟨(w.1, w.2), fun e => w.2.2 (show w.2.val = x from congrArg Prod.snd (show (w.1, w.2.val) = (0, x) from e))⟩, (mem_overlap x).mpr w.2.2⟩
 left_inv x := rfl
 right_inv x := rfl
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop
end PuncturedProduct
-- product with a contractible factor
variable {W : Type*} [TopologicalSpace W]
def contractible_factor (V W : Type*) [TopologicalSpace V] [TopologicalSpace W]
    [ContractibleSpace W] : (W × V) ≃ₕ V :=
 ((Classical.choice (ContractibleSpace.hequiv_unit W)).prodCongr (HomotopyEquiv.refl V)).trans
 (((Homeomorph.prodComm Unit V).trans (Homeomorph.prodUnique V Unit)).toHomotopyEquiv)

namespace Suspension
abbrev EuclideanSpaceModel (n : ℕ) := Fin n → ℝ

def splitCoordinates : EuclideanSpaceModel (n+1) ≃ₜ ℝ × EuclideanSpaceModel n where
 toFun z := (z 0, z ∘ Fin.succ)
 invFun z := Fin.cons z.1 z.2
 left_inv y := by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
 right_inv y := by ext k <;> simp
 continuous_toFun := by unfold Function.comp; fun_prop
 continuous_invFun := continuous_pi (fun i => Fin.cases (by simpa using (continuous_fst (X := ℝ) (Y := EuclideanSpaceModel n))) (fun i => by
   simpa [Function.comp_def] using (continuous_apply i).comp (continuous_snd (X := ℝ) (Y := EuclideanSpaceModel n))) i)

def puncturedHomeomorph {W : Type*} [TopologicalSpace W] (h : V ≃ₜ W) {x : V} {y : W}
    (w : h x=y) : Punct x≃ₜ Punct y :=
 Homeomorph.subtype h (fun i => by subst y; exact (not_congr h.injective.eq_iff).symm)
lemma splitCoordinates_zero : splitCoordinates (0 : EuclideanSpaceModel (n+1)) = (0, 0) := rfl

theorem concentrated_at_origin : RankOneAt (chain k (Punct (0 : EuclideanSpaceModel n))) n := by
 induction n with
 | zero =>
   let _ : IsEmpty (Punct (0 : EuclideanSpaceModel 0)) := ⟨fun y => y.2 (Subsingleton.elim (y.val) 0)⟩
   exact Suspension.empty
 | succ n ih =>
   apply (rankOneAt_iff_of_homotopyEquiv (puncturedHomeomorph splitCoordinates (x := 0) splitCoordinates_zero).toHomotopyEquiv).mpr
   apply suspension (PuncturedProduct.cover_interiors (0 : EuclideanSpaceModel n))
   · intro i; exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv (PuncturedProduct.homotopyEquiv_factor _ (by norm_num : (0 : ℝ)<1*1)) i)).mpr contractible_vanishes
   · intro i; exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv (PuncturedProduct.homotopyEquiv_factor _ (by norm_num : (0 : ℝ)<(-1)*(-1))) i)).mpr contractible_vanishes
   exact (rankOneAt_iff_of_homotopyEquiv ((PuncturedProduct.overlapHomeomorph _).toHomotopyEquiv.trans (contractible_factor _ ℝ))).mpr ih

lemma concentrated_puncture (x : EuclideanSpaceModel n) : RankOneAt (chain k (Punct x)) n :=
 (rankOneAt_iff_of_homotopyEquiv (puncturedHomeomorph (Homeomorph.addLeft x) (add_zero x)).toHomotopyEquiv).mp concentrated_at_origin
end Suspension
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
