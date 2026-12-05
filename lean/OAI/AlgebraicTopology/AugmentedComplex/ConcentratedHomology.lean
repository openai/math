module

public import OAI.AlgebraicTopology.AugmentedSingular.Excision
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-! Rank-one homology concentrated in a single degree and its behavior under suspension. -/

namespace OAI

@[expose] public section

/-!
# Homology concentrated in a degree, the beginning of spaces calculations
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology
open Set Function Topology TopologicalSpace Filter AugmentedComplex AugmentedComplex.Subcomplex AugmentedSingular
open scoped ContinuousMap
universe u v w w'
variable {k : Type u} [CommRing k]
 {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {n i : ℕ} {A : AugmentedComplex.{u, v} k} {B : AugmentedComplex.{u, w} k} {C : AugmentedComplex.{u, w'} k}
namespace AugmentedComplex
structure RankOneAt (A : AugmentedComplex k) (n : ℕ) : Prop where
 vanishes_elsewhere : ∀ i, i ≠ n → A.Vanishes i
 rank_one : Nonempty (A.H n ≃ₗ[k] k)
lemma Hom.rank_one_iff {f : A.Hom B} (h : f.QuasiIso) : RankOneAt A n ↔ RankOneAt B n := by
 constructor
 · intro q; exact ⟨fun i w => (f.vanishes_iff (h i)).mp (q.vanishes_elsewhere i w), q.rank_one.map fun e => (f.equiv (h n)).symm.trans e⟩
 intro q; exact ⟨fun i w => (f.vanishes_iff (h i)).mpr (q.vanishes_elsewhere i w), q.rank_one.map fun e => (f.equiv (h n)).trans e⟩
lemma shift_rank_one {f : A.Hom B} {g : B.Hom C} (s : ShortExact f g) (e : RankOneAt A n)
    (a : ∀ i, B.Vanishes i) : RankOneAt C (n+1) := by
 let l (m) := LinearEquiv.ofBijective (s.δ m) (s.bij_of_vanishes a)
 refine ⟨?_, e.rank_one.map (fun t => (l n).trans t)⟩
 rintro (_ | k) h
 · let _ := vanishes_iff.mp (a 0)
   exact vanishes_iff.mpr s.surjective_degree_zero.subsingleton
 let _ := vanishes_iff.mp (e.vanishes_elsewhere k (by omega)); exact vanishes_iff.mpr (l k).injective.subsingleton
lemma vanishes_directSum (u : A.Vanishes i) (v : B.Vanishes i) : (A.directSum B).Vanishes i := by
 let _ := vanishes_iff.mp u; let _ := vanishes_iff.mp v; exact vanishes_iff.mpr (directSum.homologyEquiv _ _ i).injective.subsingleton
end AugmentedComplex
namespace AugmentedSingular
open LinearMap FaceSystem.Tuple

lemma quasiIso_homotopyEquiv (v : X ≃ₕ Y) : (mapChains (k := k) v.toFun).QuasiIso :=
    quasiIso_of_homotopy_inverse v.left_inv v.right_inv
lemma rankOneAt_iff_of_homotopyEquiv (v : X ≃ₕ Y) : RankOneAt (chain k X) n ↔ RankOneAt
    (chain k Y) n := Hom.rank_one_iff (quasiIso_homotopyEquiv v)

namespace Suspension
def unitInterpolation : SimplexInterpolation Unit where
  κ _ := ContinuousMap.const _ ()
  map_vertex _ _ := Subsingleton.elim ..
  const _ _ := Subsingleton.elim ..
  map_face _ _ := Subsingleton.elim ..
-- all tuple and singular cells are constant. show bijective inverse operator via unique maps.
def unitToTupleChains (n) : ChainGroup k Unit n →ₗ[k] (complex k Unit).M n :=
    linearExtension (fun _ => FaceSystem.Tuple.generator (fun _ => ()))
lemma quasiIso_realize_unit : (unitInterpolation.realize (k := k)).QuasiIso :=
    Hom.quasiIso_of_bijective _ (fun i => by
 have a : unitToTupleChains (k:=k) i ∘ₗ unitInterpolation.realize.f=.id := FaceSystem.Tuple.ext_tupleMap (fun x => by
   change unitToTupleChains i (unitInterpolation.realize.f (FaceSystem.Tuple.generator x)) = _; rw [SimplexInterpolation.realize_basis, unitToTupleChains, linearExtension_basis]
   exact congrArg (fun x => (FaceSystem.Tuple.generator x : (complex k Unit).M i)) (Subsingleton.elim ..))
 have b : unitInterpolation.realize.f ∘ₗ unitToTupleChains (k:=k) i=.id := ext_on_simplices (fun x => by
   change unitInterpolation.realize.f (unitToTupleChains i (basis x)) = _; rw [unitToTupleChains, linearExtension_basis, SimplexInterpolation.realize_basis]; exact congrArg _ (Subsingleton.elim _ x))
 have A : LeftInverse (unitToTupleChains i) (unitInterpolation.realize.f (k := k)) := LinearMap.congr_fun a
 have B : RightInverse (unitToTupleChains i) (unitInterpolation.realize.f (k := k)) := LinearMap.congr_fun b
 exact ⟨A.injective, B.surjective⟩)
lemma vanishes_unit : (chain k Unit).Vanishes i :=
    ((unitInterpolation.realize).vanishes_iff (quasiIso_realize_unit i)).1 (fun x hx => ⟨FaceSystem.Tuple.cone () x, FaceSystem.Tuple.boundary_cone_cycle _ hx⟩)

lemma contractible_vanishes [ContractibleSpace X] : (chain k X).Vanishes i := by
 obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
 exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv e i)).mpr vanishes_unit

lemma vanishes_augmentation_of_nonempty [Nonempty X] : (chain k X).Vanishes 0 := by
 intro x _; apply FaceSystem.mem_of_support (f:=(LinearMap.id : ChainGroup k X 0 →ₗ[k] ChainGroup k X 0)) (L:=LinearMap.range (chain k X).d) (x:=x) ?_
 intro a; change (chain k X).IsBoundary (basis a)
 let c : Simplex X 1 := ContinuousMap.const _ (Classical.arbitrary X)
 refine ⟨basis c,?_⟩; rw [boundary_basis]; simp [Subsingleton.elim (c.comp _) (show Simplex X 0 from a)]

lemma eq_zero_of_empty [IsEmpty X] (x : ChainGroup k X (n+1)) : x = 0 := by
  have : (Set.univ : Set X) =∅ := Set.eq_empty_of_isEmpty _
  exact (vanish_empty x).mp (this ▸ supportedIn_all x)
lemma empty [IsEmpty X] : (chain k X).RankOneAt 0 := by
 refine ⟨?_,?_⟩
 · rintro (_|i) h; exacts [False.elim (h rfl), fun x _ => (eq_zero_of_empty x).symm ▸ IsBoundary.zero]
 let l := (chain k X).boundary 0
 have q : l =⊥ := eq_bot_iff.mpr (fun x hx => by
     rcases (show (chain k X).IsBoundary x.val from hx) with ⟨y, S⟩
     apply (Submodule.mem_bot k).mpr; apply Subtype.ext
     exact S.symm.trans ((congrArg ((chain k X).d) (eq_zero_of_empty y)).trans (map_zero _)))
 exact ⟨(l.quotEquivOfEqBot q).trans ((show (chain k X).Z 0 ≃ₗ[k] ChainGroup k X 0 from Submodule.topEquiv).trans
   (show ChainGroup k X 0 ≃ₗ[k] k from Finsupp.uniqueLinearEquiv k (α:=Simplex X 0) k (default : (Simplex X 0))))⟩
-- MV resulting case
lemma suspension {A B : Set X} (p : Set.univ ⊆ interior A ∪ interior B)
    (a : ∀ i, (chain k A).Vanishes i) (b : ∀ i, (chain k B).Vanishes i)
    (c : RankOneAt (chain k ↥(A ∩ B)) n) : RankOneAt (chain k X) (n+1) := by
 apply (Hom.rank_one_iff (quasiIso_of_interior_cover p)).mp
 apply shift_rank_one (unionSeq (supportedComplex k A) (supportedComplex k B))
 · rw [← meet]; exact (Hom.rank_one_iff (subspaceInclusion_iso (A ∩ B))).mp c
 intro i; exact vanishes_directSum ((Hom.vanishes_iff _ (subspaceInclusion_iso A i)).mp (a i)) ((Hom.vanishes_iff _ (subspaceInclusion_iso B i)).mp (b i))
end Suspension
end AugmentedSingular
end AlgebraicTopology

end

end

end OAI
