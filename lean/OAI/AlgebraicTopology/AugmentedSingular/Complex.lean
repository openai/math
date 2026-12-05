module

public import OAI.AlgebraicTopology.FaceSystem.Support
public import OAI.AlgebraicTopology.SimplexGeometry.Coordinates
public import Mathlib.Topology.ContinuousMap.Basic

/-! The augmented singular complex uses simplices with n vertices in degree n. -/

namespace OAI
open OAI.AlgebraicTopology.SimplexGeometry

@[expose] public section

/-!
# AugmentedSingular homology

All spaces, coefficients in any commutative ring, unnormalized singular chains (finite).
* Set of generators of `chain` in slot `n` is the set of continuous maps from `Δ n` -- **here a
  simplex with n vertices**, hence topological dimension `n-1` (augmented empty simplex allowed).
* `homology` is the ordinary singular homology using the nonnegative degree portion of the chain
  complex dropping augmentation. `reduced` is via the full augmented complex. These named groups
  use usual indexing, so `homology k X i` for `i:ℕ`.
* Internal names `chain`, `U`, `augmentedHomology` etc below always use the n-index (usual degree + 1).
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Set Function Topology TopologicalSpace AugmentedComplex Part FaceSystem
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m l : ℕ}
abbrev Δ (n) := ↥(simplexSet (Fin n))
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Δ n, X)
abbrev vertex : Fin n → Δ n := simplexSet.vertex

def lift (f : Fin n → Fin m) : Simplex (Δ m) n := ⟨simplexSet.map f, simplexSet.continuous_map _⟩
lemma lift_vertex (f : Fin n → Fin m) (i) : lift f (vertex i) = vertex (f i) :=
    simplexSet.map_vertex _ _
lemma lift_id : lift (_root_.id : Fin n → Fin n) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => simplexSet.map_id_apply x
lemma lift_comp (f : Fin n → Fin m) (g : Fin m → Fin l) : (lift g).comp (lift f) = lift
    (g ∘ f) := ContinuousMap.ext fun x => simplexSet.map_comp_apply _ _ x
abbrev faceInclusion (i : Fin (n+1)) := lift i.succAbove

@[implicit_reducible] def singular (X : Type v) [TopologicalSpace X] : FaceSystem.{v} where
  C := Simplex X
  face i x := x.comp (faceInclusion i)
  face_comm i j x := by
    change (x.comp (lift _)).comp (lift _) = (x.comp (lift _)).comp (lift _)
    rw [ContinuousMap.comp_assoc, lift_comp, ContinuousMap.comp_assoc, lift_comp]; congr 2; funext w; exact Fin.succAbove_succAbove_succAbove_predAbove ..

-- let degree inference work without explicit complex argument sometimes
abbrev chain (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] := (singular X).chain k
abbrev ChainGroup (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
    (chain k X).M n
abbrev augmentedHomology (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
    (chain k X).H n
abbrev basis (x : Simplex X n) : ChainGroup k X n := FaceSystem.basisVector x
abbrev coordinate (x : Δ n) (i : Fin n) := (x : simplexSet (Fin n)) i
abbrev boundary (x : ChainGroup k X (n+1)) : ChainGroup k X n := (chain k X).d x

lemma boundary_basis (x : Simplex X (n+1)) : (chain k X).d (basis x) = ∑ i : Fin (n+1),
    (-1 : k) ^ (i : ℕ) • basis (x.comp (faceInclusion i)) := d_basis _

variable {R : Type w} [AddCommGroup R] [Module k R]
abbrev linearExtension (f : Simplex X n → R) : ChainGroup k X n →ₗ[k] R :=
    FaceSystem.linearExtension f
lemma linearExtension_basis (f : Simplex X n → R) (x : Simplex X n) :
    (linearExtension f : ChainGroup k X n →ₗ[k] R) (basis x)=f x := free_on ..
lemma ext_on_simplices {f g : ChainGroup k X n →ₗ[k] R}
    (h : ∀ x : Simplex X n, f (basis x)=g (basis x)) : f=g := ext_chainMap h

variable (f : C(X, Y))
def mapChains : (chain k X).Hom (chain k Y) :=
  FaceSystem.map (fun _ _ (x : Simplex X _) => ContinuousMap.comp_assoc f x _) (f := fun _ x => f.comp x)
theorem map_basis (x : Simplex X n) : (mapChains (k := k) f).f (basis x) = basis
    (f.comp x) := by change linearExtension (fun y => (basis (f.comp y) : ChainGroup k Y n)) (basis x) = _; rw [linearExtension_basis]

lemma map_id : mapChains (k := k)
    (ContinuousMap.id X) = Hom.id _ := by apply Hom.ext; intro n; apply LinearMap.congr_fun (ext_on_simplices ?_); intro x; rw [map_basis]; rfl
lemma map_comp (g : C(Y, Z)) : (mapChains f (k := k)).compose (mapChains g) = mapChains
    (g.comp f) := by
  apply Hom.ext; intro n; apply LinearMap.congr_fun (ext_on_simplices ?_); intro x; change (mapChains g).f ((mapChains f).f _) = _; rw [map_basis, map_basis, map_basis, ContinuousMap.comp_assoc]

def ordinary (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] :
    AugmentedComplex.{u, max u v} k :=
  { M := fun n => ChainGroup k X (n+1), d := (chain k X).d, sq := (chain k X).sq }
abbrev homology (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] := (ordinary k X).H
abbrev reduced (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] (i : ℕ) :=
    augmentedHomology k X (i+1)

example : augmentedHomology k X (n+2) = homology k X (n+1) := rfl
example : (chain k X).M 0 = (C(Δ 0, X) →₀ k) := rfl

-- vertices suffice at 0,1. Slot-zero unique tile even X empty.
instance : Inhabited (Simplex X 0) := ⟨⟨isEmptyElim, (by fun_prop)⟩⟩
instance : Subsingleton (Simplex X 0) := ⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩
lemma delta_empty : (Nonempty (Δ n)) ↔ n ≠ 0 := by
  cases n with
  | zero => exact ⟨fun ⟨x⟩ => isEmptyElim x, fun h => False.elim (h rfl)⟩
  | succ n => exact ⟨fun _ => by omega, fun _ => inferInstance⟩
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
