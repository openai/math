module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-!
# Transport kits

A small interface for specifying a Cord with prescribed underlying spaces.
Graded version for cohomology DGs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord

open scoped TensorProduct

/-- Cord with prescribed vertex spaces. -/
structure Kit (G : Mesh) (A : G.V → Type) [∀ v, AddCommGroup (A v)] [∀ v, Module ℚ (A v)] where
  finite : ∀ v, Module.Finite ℚ (A v)
  fly : ∀ {v w}, G.E v w → (ℂ ⊗[ℚ] A v) ≃ₗ[ℂ] ℂ ⊗[ℚ] A w

variable {G : Mesh}

abbrev Kit.cord {A : G.V → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module ℚ (A v)] (k : Kit G A) : Cord G where
  fiber := A
  finite := k.finite
  fly := k.fly

@[instance_reducible] def kit (X : Cord G) : Kit G X where
  finite := X.finite
  fly := X.fly

theorem kit_cord (X : Cord G) : X.kit.cord = X := rfl

/-- Slice inclusion. -/
abbrev into (A : DG) [Module ℚ A] [A.Linear ℚ] (n) : A.slice n →ₗ[ℚ] A :=
  (A.sliceSubmodule ℚ n).subtype

/-- Graded Cord on DG spaces (typically cohomology); both total and per-degree
data with compatibility. -/
structure GKit (G : Mesh) (A : G.V → DG) [∀ v, Module ℚ (A v)] [∀ v, (A v).Linear ℚ] where
  all : Kit G (fun v => A v)
  degree : ∀ n, Kit G (fun v => (A v).slice n)
  incl (n) : (degree n).cord.Hom all.cord (fun v => into (A v) n)
  proj (n) : all.cord.Hom (degree n).cord (fun v => (A v).sliceProjLinear ℚ n)

variable {A : G.V → DG} [∀ v, Module ℚ (A v)] [∀ v, (A v).Linear ℚ]

theorem GKit.part (k : GKit G A) (n) :
    k.all.cord.Hom k.all.cord (fun v => (A v).partLinear ℚ n) :=
  (k.incl n).comp (k.proj n)

/-- Complete degree cords from the total cord if parts are morphisms. -/
theorem Kit.exists_graded (k : Kit G (fun v => A v))
    (h : ∀ n, k.cord.Hom k.cord (fun v => (A v).partLinear ℚ n)) :
    ∃ g : GKit G A, g.all = k := by
  have s n : k.cord.Stable (fun v => (A v).sliceSubmodule ℚ n) := by
    convert (h n).range using 1
    funext v
    refine Submodule.ext fun x => ⟨fun hx => ⟨x, DG.Deg.eq hx⟩, ?_⟩
    rintro ⟨y,rfl⟩
    exact DG.deg_part _ _ _
  refine ⟨⟨k, fun n => (k.cord.sub _ (s n)).kit, fun n => (s n).subtype, fun n => ?_⟩, rfl⟩
  exact (s n).subtype.of_injective (fun v => Submodule.subtype_injective _) (h n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
