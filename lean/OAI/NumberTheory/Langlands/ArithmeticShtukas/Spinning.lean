module

public import OAI.NumberTheory.Langlands.Geometry
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Repetition square

At one station of the separated system (before passing to a singleton)
we will have actions even for nonconstant families of motions. We seek
a repetition taking one object to a family of new objects, with
row/limit compatibility as in `Spinning`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

omit [Evaluators K]

/-- Yearwise motion square. -/
def Spinning (g : Config F) (U : UFrame I) {X : Type*} (y : X → ℂ)
    (act : X → (g.d.High → TimeGroup K) → X) (acc : X → I → X) : Prop :=
  ∃ spin : X → (I → g.d.High → TimeGroup K) → X,
    (∀ x h, g.Fixes h → y (spin x (fun _ => h)) = y (act x h)) ∧
    ∀ x (a : I → I → g.d.High → TimeGroup K) (b : I → g.d.High → TimeGroup K) (h),
      (∀ i j, g.Fixes (a i j)) →
      (∀ i, Tendsto (a i) U.f (𝓝 (b i))) →
      Tendsto b U.f (𝓝 h) →
      Tendsto (fun i => y (spin (acc x i) (a i))) U.f (𝓝 (y (spin x b)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
