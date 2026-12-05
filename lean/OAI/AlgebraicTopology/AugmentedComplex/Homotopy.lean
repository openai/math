module

public import OAI.AlgebraicTopology.AugmentedComplex.Subcomplex

namespace OAI

@[expose] public section
/-!
Chain homotopies induce equal maps on homology. Homotopies preserving subcomplexes descend to
relative complexes.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open Function LinearMap _root_.OAI.AlgebraicTopology.AugmentedComplex.Subcomplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v} k} {B : AugmentedComplex.{u, w} k} {C : AugmentedComplex.{u, w'} k}
variable {n : ℕ} {f g h : Hom A B}

structure ChainHomotopy (f g : Hom A B) where
  l : ∀ {n}, A.M n →ₗ[k] B.M (n+1)
  homotopy_zero : ∀ x : A.M 0, f.f x-g.f x = B.d (l x)
  homotopy_succ : ∀ {n} (x : A.M (n+1)), f.f x-g.f x = B.d (l x)+l (A.d x)
namespace ChainHomotopy
variable (O : ChainHomotopy f g) (P : C.Hom A)
def trans (K : ChainHomotopy g h) : ChainHomotopy f h :=
  ⟨O.l+K.l, fun x => by rw [← sub_add_sub_cancel (f.f x) (g.f x), O.homotopy_zero, K.homotopy_zero, add_apply, map_add], fun x => by
   rw [← sub_add_sub_cancel (f.f x) (g.f x), O.homotopy_succ, K.homotopy_succ, add_apply, add_apply, map_add]; abel⟩
def pre : ChainHomotopy (P.compose f) (P.compose g) :=
  ⟨O.l ∘ₗ P.f, fun x => O.homotopy_zero (P.f x), fun x => (O.homotopy_succ (P.f x)).trans (congrArg₂ (·+·) rfl (congrArg (fun y => O.l y) (P.comm x)))⟩
include O in
theorem homologous : f.homologyMap n = g.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_class x
  rw [f.homologyMap_class, g.homologyMap_class, class_eq]; refine ⟨O.l x,?_⟩
  cases n with
  | zero => rw [O.homotopy_zero]
  | succ n => rw [O.homotopy_succ, (Cycle.iff_d_eq_zero _).mp hx, map_zero, add_zero]

abbrev PreservesSubcomplex (T : A.Subcomplex) (U : B.Subcomplex) := ∀ n, @T.S n ≤ U.S.comap O.l
-- δ descends whenever supports kept
variable {T : A.Subcomplex} {U : B.Subcomplex}
def restrictHomotopy (F : T.MapsInto U f) (G : T.MapsInto U g) (H : O.PreservesSubcomplex T U) :
    ChainHomotopy (subcomplexMap F) (subcomplexMap G) :=
  ⟨(O.l ∘ₗ T.S.subtype).codRestrict _ fun x => H _ x.2,
    fun x => Subtype.ext (O.homotopy_zero x.1), fun x => Subtype.ext (O.homotopy_succ x.1)⟩
def quotientHomotopy (F : T.MapsInto U f) (G : T.MapsInto U g) (H : O.PreservesSubcomplex T U) :
    ChainHomotopy (relativeMap F) (relativeMap G) := by
  let l (n) : T.quotientComplex.M n →ₗ[k] U.quotientComplex.M (n+1) := T.S.mapQ U.S O.l (H n)
  have u {n : ℕ} (x : A.M n) : l n (T.quotientMap.f x) = U.quotientMap.f (O.l x) := rfl
  refine ⟨l _, fun x => ?_, fun {_} x => ?_⟩
  · obtain ⟨x, rfl⟩ := T.exists_lift x; rw [u, U.quotientMap.comm, relativeMap_proj, relativeMap_proj, ← map_sub, O.homotopy_zero]
  obtain ⟨x, rfl⟩ := T.exists_lift x; rw [u, U.quotientMap.comm, T.quotientMap.comm, u, relativeMap_proj, relativeMap_proj, ← map_sub, O.homotopy_succ, map_add]
end ChainHomotopy
end AlgebraicTopology.AugmentedComplex

end

end

end OAI
