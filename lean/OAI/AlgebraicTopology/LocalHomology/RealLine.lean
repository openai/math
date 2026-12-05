module

public import OAI.AlgebraicTopology.SingularChains.RelativeHomology

namespace OAI

@[expose] public section
/-!
# Start the suspension induction, isotopy orientation optional
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter SingularChains Chains Prism
noncomputable section
variable (R : Type*) [CommRing R]
variable {V : Type*} [TopologicalSpace V]
def puncturedSet (v : V) : Set V := {v}ᶜ
abbrev Punctured (v : V) := ↥(puncturedSet v)
omit [TopologicalSpace V] in
lemma mem_puncture {x y : V} : x ∈ puncturedSet y ↔ x ≠ y := Iff.rfl
abbrev coordinateSpace (n) := Fin n → ℝ
lemma home_eq {W V : Type*} [TopologicalSpace W] [TopologicalSpace V] (e : V ≃ₜ W) (v) :
    puncturedSet v=e ⁻¹' puncturedSet (e v) := by ext; simp [puncturedSet]
-- transfer home of pointed space at kernel level
open Rel
def punctureEquiv {W V : Type*} [TopologicalSpace W] [TopologicalSpace V] [T1Space W]
    (e : V ≃ₜ W) (v w) (eq : e v=w) (j) : relativeHomology R
    (puncturedSet v) j≃ₗ[R] relativeHomology R (puncturedSet w) j := by
 subst w; rw [home_eq e]; exact ChainMap.homologyEquiv _ (homeo R _ e isOpen_compl_singleton) j

namespace LineOne
abbrev PuncturedLine := Punctured (0 : ℝ)
abbrev negativeRay : Set PuncturedLine := {x | x.val<0}
abbrev positiveRay : Set PuncturedLine := {x | 0<x.val}
lemma isOpen_neg : IsOpen negativeRay := isOpen_lt continuous_subtype_val continuous_const
lemma isOpen_pos : IsOpen positiveRay := isOpen_lt continuous_const continuous_subtype_val
lemma disjoint_halfLines : Disjoint negativeRay positiveRay :=
    Set.disjoint_left.mpr fun x h e => lt_asymm (show x.val<0 from h) e
lemma rays_cover : negativeRay ∪ positiveRay = Set.univ :=
    eq_univ_of_forall (fun x => lt_or_gt_of_ne (show x.val ≠ 0 from x.prop))
def negativeHomeomorph : ↥negativeRay ≃ₜ (Iio (0:ℝ)) where
 toFun x := ⟨x.val.val, x.prop⟩
 invFun x := ⟨⟨x.val, ne_of_lt x.prop⟩, x.prop⟩
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop
def positiveHomeomorph : ↥positiveRay ≃ₜ (Ioi (0:ℝ)) where
 toFun x := ⟨x.val.val, x.prop⟩
 invFun x := ⟨⟨x.val, ne_of_gt x.prop⟩, x.prop⟩
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop
instance : ContractibleSpace (↥negativeRay) := negativeHomeomorph.contractibleSpace_iff.mpr ((convex_Iio (0:ℝ)).contractibleSpace ⟨-1, show (-1:ℝ)<0 by norm_num⟩) -- naming
instance : ContractibleSpace (↥positiveRay) :=
    positiveHomeomorph.contractibleSpace_iff.mpr ((convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, show (0 : ℝ)<1 from zero_lt_one⟩)
instance : Nonempty PuncturedLine := ⟨⟨1, one_ne_zero⟩⟩
abbrev puncturedSubcomplex := subcomplexOf R (puncturedSet (0 : ℝ))
def halfLineEquiv : (R× R) ≃ₗ[R] (puncturedSubcomplex R).complex.H 0 :=
    ((LinearEquiv.prodCongr (Homology.degreeZeroEquiv R (↥negativeRay)).symm (Homology.degreeZeroEquiv R (↥positiveRay)).symm).trans (Excision.disjointUnionEquiv R disjoint_halfLines isOpen_neg isOpen_pos rays_cover 0)).trans (subspaceHomologyEquiv R _ _)
lemma inclusion_sum (a b : R) : Homology.degreeZeroEquiv R ℝ
    ((puncturedSubcomplex R).inclusion.homologyMap 0 (halfLineEquiv R (a, b))) = a+b := by
 change Homology.augmentation R ((puncturedSubcomplex R).inclusion.homologyMap 0 (subspaceHomologyEquiv R _ _ (Excision.disjointUnionEquiv R disjoint_halfLines isOpen_neg isOpen_pos rays_cover 0 ((Homology.degreeZeroEquiv R (↥negativeRay)).symm a, (Homology.degreeZeroEquiv R (↥positiveRay)).symm b)))) = _; rw [inclusion_subspaceEquiv, Homology.augmentation_natural, Excision.disjointUnionEquiv_apply, map_add]; change Homology.augmentation R (Homology.inducedLinearMap R _ 0 _)+Homology.augmentation R (Homology.inducedLinearMap R _ 0 _) = _; rw [Homology.augmentation_natural, Homology.augmentation_natural]; exact congrArg₂ (·+·) (LinearEquiv.apply_symm_apply (Homology.degreeZeroEquiv R (↥negativeRay)) a) (LinearEquiv.apply_symm_apply (Homology.degreeZeroEquiv R (↥positiveRay)) b)
lemma inclusion_eq_zero (a b : R) : (puncturedSubcomplex R).inclusion.homologyMap 0
    (halfLineEquiv R (a, b)) = 0 ↔ b = -a := by
 rw [← (Homology.degreeZeroEquiv R ℝ).injective.eq_iff, inclusion_sum, _root_.map_zero]; rw [add_comm,← eq_neg_iff_add_eq_zero]
def equivKernel_degreeZero : R≃ₗ[R] LinearMap.ker ((puncturedSubcomplex R).inclusion.homologyMap 0) :=
 let g := (halfLineEquiv R).toLinearMap.comp ((LinearMap.id : R →ₗ[R] R).prod (-LinearMap.id))
 LinearEquiv.ofBijective (g.codRestrict _ (fun x => (inclusion_eq_zero R x (-x)).mpr rfl)) (by
   constructor
   · intro a b h; have i : halfLineEquiv R (a,-a) = halfLineEquiv R (b,-b) := congrArg (fun z : LinearMap.ker ((puncturedSubcomplex R).inclusion.homologyMap 0) => z.val) h; exact congrArg Prod.fst ((halfLineEquiv R).injective i)
   rintro ⟨c, h⟩; obtain ⟨⟨a, b⟩, rfl⟩ := (halfLineEquiv R).surjective c; obtain rfl := (inclusion_eq_zero R a b).1 h; exact ⟨a, rfl⟩)

def localHomology_one_equiv : relativeHomology R (puncturedSet (0:ℝ)) 1≃ₗ[R] R :=
    (Rank.equivKernel ((puncturedSubcomplex R).shortExact.exact_left 0) (by have : Subsingleton ((singularComplex R ℝ).H 1):= vanishes_of_contractible ..; exact Rank.injective_of_exact ((puncturedSubcomplex R).shortExact.exact_right 0))).trans (equivKernel_degreeZero R).symm
lemma vanishes_elsewhere (n : ℕ) (h : n ≠ 1) : Subsingleton
    (relativeHomology R (puncturedSet (0 : ℝ)) n) := by
 cases n with
 | zero => exact vanishes_zero ..
 | succ n =>
   cases n with
   | zero => exact False.elim (h rfl)
   | succ n => have x := (connectingEquiv R (puncturedSet (0 : ℝ)) n).trans (Excision.disjointUnionEquiv R disjoint_halfLines isOpen_neg isOpen_pos rays_cover (n+1)).symm; have : Subsingleton (Homology R (↥negativeRay) (n+1)) := vanishes_of_contractible ..; have : Subsingleton (Homology R (↥positiveRay) (n+1)) := vanishes_of_contractible ..; exact x.injective.subsingleton
end LineOne
end
end AlgebraicTopology.LocalHomology

end

end OAI
