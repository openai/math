module

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
public import OAI.NumberTheory.Langlands.AG.InvSystem.Approx
public import OAI.NumberTheory.Langlands.AG.QC.Total
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import OAI.NumberTheory.Langlands.AG.InvSystem.Approximation
import OAI.NumberTheory.Langlands.IsBCTensor

/-! # Assorted algebra for approximation of sections -/

/-! ## Vanishing after scalar extension to a colimit -/

section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG.AlgebraColim

variable {k : Type} [CommRing k]
variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

private lemma tensor_eq {B : ι ⥤ ModuleCat.{0} R} {d : Cocone B}
    (h : IsColimit d) {i : ι} (x : B.obj i) (m n : M)
    (e : d.ι.app i x ⊗ₜ[R] m = d.ι.app i x ⊗ₜ[R] n) :
    ∃ (j : ι) (f : i ⟶ j), B.map f x ⊗ₜ[R] m = B.map f x ⊗ₜ[R] n := by
  let F := tensorRight (ModuleCat.of R M)
  have : PreservesColimitsOfShape ι F :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
  have ft {N N' : ModuleCat R} (f : N ⟶ N') (y : N) (m : M) :
      F.map f (y ⊗ₜ[R] m) = f y ⊗ₜ[R] m :=
    TensorProduct.map_tmul f.hom LinearMap.id y m
  have ee : F.map (d.ι.app i) (x ⊗ₜ[R] m) = F.map (d.ι.app i) (x ⊗ₜ[R] n) := by
    rw [ft, ft, e]
  obtain ⟨j, f, hj⟩ := ((isColimitOfPreserves F h).eq_iff' (i := i)
    (x ⊗ₜ[R] m) (x ⊗ₜ[R] n)).mp ee
  refine ⟨j, f, ?_⟩
  rw [← ft, ← ft]
  exact hj

private def lin {S T : CommAlgCat.{0} k} [Algebra R S] [Algebra R T] (f : S ⟶ T)
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R T r) :
    ModuleCat.of R S ⟶ ModuleCat.of R T :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f.hom
      map_smul' := fun r x => by
        change f (r • x) = r • f x
        rw [Algebra.smul_def, Algebra.smul_def, ← hf]
        exact map_mul f.hom .. }

lemma one_tensor_eq [∀ i, Algebra R (A.obj i)] [Algebra R c.pt]
    (hc : IsColimit c)
    (ha : ∀ {i j} (f : i ⟶ j) (r : R), A.map f (algebraMap R _ r) = algebraMap R _ r)
    (hb : ∀ i (r : R), c.ι.app i (algebraMap R _ r) = algebraMap R c.pt r)
    (m n : M)
    (e : (1 : c.pt) ⊗ₜ[R] m = (1 : c.pt) ⊗ₜ[R] n) :
    ∃ i, (1 : A.obj i) ⊗ₜ[R] m = (1 : A.obj i) ⊗ₜ[R] n := by
  let B : ι ⥤ ModuleCat R :=
    { obj := fun i => ModuleCat.of R (A.obj i)
      map := fun f => lin _ (ha f)
      map_id := fun i => ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (· x) (A.map_id i))
      map_comp := fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg (· x) (A.map_comp f g)) }
  let d : Cocone B := ⟨ModuleCat.of R c.pt, ⟨fun i => lin _ (hb i), fun _ _ f =>
    ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (· x) (c.w f))⟩⟩
  let hd : IsColimit d := isColimitOfReflects (forget _) (by
    exact isColimitOfPreserves (forget CommRingCat)
      (isColimitOfPreserves (Under.forget _) <| isColimitOfPreserves
        (commAlgCatEquivUnder (CommRingCat.of k)).functor hc))
  let i : ι := Classical.ofNonempty
  let φ : A.obj i ⟶ c.pt := c.ι.app i
  have ei : φ.hom 1 ⊗ₜ[R] m = φ.hom 1 ⊗ₜ[R] n := by rw [map_one, e]
  obtain ⟨j, f, hj⟩ := tensor_eq hd (i := i) (1 : A.obj i) m n ei
  change (A.map f).hom 1 ⊗ₜ[R] m = (A.map f).hom 1 ⊗ₜ[R] n at hj
  rw [map_one] at hj
  exact ⟨j, hj⟩

end OAI.NumberTheory.Langlands.AG.AlgebraColim

end

/-!
## Sections over affine limits of affines

The total space of any QC module satisfies relative affine approximation,
since its modules are obtained by tensoring and tensor product commutes
with filtered colimits.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG.InvSystem

variable {k : Type} [CommRing k]
variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}
variable {X : Space k} (M : QC X)

private lemma tensor_iff {R S U V : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup U] [AddCommGroup V] [Module R U] [Module S V]
    {f : U →ₛₗ[algebraMap R S] V} (hf : IsBC f) (m n : U) :
    (1 : S) ⊗ₜ[R] m = (1 : S) ⊗ₜ[R] n ↔ f m = f n := by
  rw [← hf.fromTensor.injective.eq_iff]
  simp

private lemma eq_stage (hc : IsColimit c) (i : ι) (hi : ∀ j, i ≤ j)
    (x : X (A.obj i)) (m n : M.obj x)
    (e : M.map (c.ι.app i) rfl m = M.map (c.ι.app i) rfl n) :
    ∃ j, M.map (A.map (homOfLE (hi j))) rfl m = M.map (A.map (homOfLE (hi j))) rfl n := by
  let f (j : ι) := A.map (homOfLE (hi j))
  let g : A.obj i ⟶ c.pt := c.ι.app i
  let (j : ι) : Algebra (A.obj i) (A.obj j) := (f j).hom.toRingHom.toAlgebra
  let : Algebra (A.obj i) c.pt := g.hom.toRingHom.toAlgebra
  obtain ⟨j, hj⟩ := AlgebraColim.one_tensor_eq (R := A.obj i) hc
    (fun {_ _} u r => congrArg (· r) (A.map_comp (homOfLE (hi _)) u).symm)
    (fun j r => congrArg (· r) (c.w (homOfLE (hi j)))) m n
    ((tensor_iff (S := c.pt) (M.isBC g rfl) m n).mpr e)
  exact ⟨j, (tensor_iff (S := A.obj j) (M.isBC (f j) rfl) m n).mp hj⟩

public lemma affineApprox_total : AffineApprox M.totalProj := by
  apply affineApprox_of_initial
  intro ι _ _ _ A c hc i hi
  constructor
  · rintro ⟨y, n⟩ x e
    let φ (j : ι) : A.obj j ⟶ c.pt := c.ι.app j
    change y = X.map (φ i) x at e
    have : n ∈ Submodule.span c.pt (M.map (φ i) e.symm '' Set.univ) := by
      induction n using (M.isBC (φ i) e.symm).inductionOn with
      | mem m => exact Submodule.subset_span ⟨m, Set.mem_univ _, rfl⟩
      | add _ _ h h' => exact add_mem h h'
      | smul a _ h => exact Submodule.smul_mem _ a h
    obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp this
    obtain ⟨j, _, b, hb⟩ := AlgebraColim.lift_family hc i a
    let g := A.map (homOfLE (hi j))
    have eg : g ≫ φ j = φ i := c.w _
    have ey : X.map (φ j) (X.map g x) = y := by rw [← X.map_comp, eg, ← e]
    refine ⟨j, ⟨X.map g x, ∑ u : t, b u • M.map g rfl u⟩, ?_, rfl⟩
    refine (M.total_map_mk (φ j) ey _).trans (congrArg (Sigma.mk y) ?_)
    rw [← QC.mapL_apply, map_sum, ← ha]
    apply Finset.sum_congr rfl
    intro u _
    have hu : (φ j) (b u) = a u := hb u
    simp only [QC.mapL_apply, QC.map_smul', QC.map_map, hu, eg]
  · rintro ⟨x, m⟩ ⟨x', n⟩ hx h
    change x = x' at hx
    subst x'
    obtain ⟨j, hj⟩ := eq_stage M hc i hi x m n (Sigma.mk.inj h).2.eq
    exact ⟨j, congrArg (Sigma.mk _) hj⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
