module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Construction data for realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]

/-- Data for constructing a realization. -/
structure Raw (V : Type) [AddCommGroup V] [Module ℚ V] where
  D : Submodule alg (ℂ ⊗[ℚ] V)
  H : Hodge (ℂ ⊗[ℚ] V)
  ρ : GalAbs ℚ → Module.End ℚ_[2] (ℚ_[2] ⊗[ℚ] V)

structure Raw.Good (P : Raw V) : Prop where
  finite : Module.Finite ℚ V
  form : IsAlgForm P.D
  good : P.H.Good
  one : P.ρ 1 = 1
  mul : ∀ᶠ z : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1), P.ρ (z.1 * z.2) = P.ρ z.1 * P.ρ z.2
  cont (x) (e : Module.Dual ℚ_[2] (ℚ_[2] ⊗[ℚ] V)) : ContinuousAt (fun g => e (P.ρ g x)) 1

def Raw.make (P : Raw V) (h : P.Good) : Rzn V := { P, h with }

def tpi : ℂ := 2 * Real.pi * Complex.I

theorem tpi_ne_zero : tpi ≠ 0 := by simp [tpi, Real.pi_ne_zero]

namespace Raw

variable (X : Rzn V) (Y : Rzn W)

def unit : Raw ℚ where
  D := (1 : Submodule alg ℂ).comap ((aug ℂ).toLinearMap.restrictScalars alg)
  H := Hodge.tate _ 0
  ρ _ := 1

def twist (m : ℤ) : Raw V where
  D := X.D.comap
    ((tpi ^ m • LinearMap.id : Module.End ℂ _).restrictScalars alg)
  H := X.H.twist m
  ρ g := cycl₂ g ^ m • X.ρ g

def pull (f : W →ₗ[ℚ] V) : Raw W where
  D := X.D.comap ((f.baseChange ℂ).restrictScalars alg)
  H := X.H.comap (f.baseChange ℂ)
  ρ g := (f.baseChange ℚ_[2]).leftInverse ∘ₗ X.ρ g ∘ₗ f.baseChange ℚ_[2]

def sectionOf {k V W : Type} [Field k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) : W →ₗ[k] V :=
  Classical.epsilon fun g => RightInverse g f

def push (f : V →ₗ[ℚ] W) : Raw W where
  D := X.D.map ((f.baseChange ℂ).restrictScalars alg)
  H := X.H.map (f.baseChange ℂ)
  ρ g := f.baseChange ℚ_[2] ∘ₗ X.ρ g ∘ₗ sectionOf (f.baseChange ℚ_[2])

/-- Build a realization from three ingredients measured on other models of
the cohomology space. -/
def via {C P : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℚ_[2] P]
    (e : ℂ ⊗[ℚ] V ≃ₗ[ℂ] C)
    (j : ℚ_[2] ⊗[ℚ] V ≃ₗ[ℚ_[2]] P)
    (D : Submodule alg C)
    (H : Hodge C)
    (ρ : GalAbs ℚ → Module.End ℚ_[2] P) : Raw V where
  D := D.comap (e.toLinearMap.restrictScalars alg)
  H := H.comap e.toLinearMap
  ρ g := j.symm.conj (ρ g)

def prod : Raw (V × W) :=
  via (prodRight _ _ _ _ _) (prodRight _ _ _ _ _)
    (X.D.prod Y.D) (X.H.prod Y.H) (fun g => (X.ρ g).prodMap (Y.ρ g))

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

def pi [Finite ι] (A : ∀ i, Rzn (M i)) : Raw (∀ i, M i) :=
  via (BC.pi ..) (BC.pi ..)
    (Submodule.pi Set.univ fun i => (A i).D)
    (Hodge.pi fun i => (A i).H)
    (fun g => LinearMap.pi fun i => (A i).ρ g ∘ₗ LinearMap.proj i)

def tensorD {C P : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup P] [Module ℂ P]
    (D : Submodule alg C) (E : Submodule alg P) : Submodule alg (C ⊗[ℂ] P) :=
  Submodule.span alg {z | ∃ x ∈ D, ∃ y ∈ E, x ⊗ₜ y = z}

def tensor : Raw (V ⊗[ℚ] W) :=
  via (cross ..).symm (cross ..).symm
    (tensorD X.D Y.D) (X.H.tensor Y.H) (fun g => map (X.ρ g) (Y.ρ g))

end Raw
end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
