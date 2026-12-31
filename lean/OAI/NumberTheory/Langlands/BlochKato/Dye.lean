module

public import OAI.NumberTheory.Langlands.BlochKato.Kit
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Read
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spectral and exceptional fields of the stage engine

We use the trial-continuous extension on scores (`F.lift`) for
the free fields. For general thermal scripts, define the spectral
field by its coefficients: variation from the free field by an
explicit kernel formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Mark EN Lab _root_.Filter _root_.MeasureTheory TimeGroup
open scoped RealInnerProductSpace

section
variable {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E] {μ : Measure Z} {f : Z → E}

open scoped Classical in
/-- Wrap into square-integrable functions. -/
def wrap₂ (μ : Measure Z) (f : Z → E) : Lp E 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

theorem wrap₂_ae (h : MemLp f 2 μ) : wrap₂ μ f =ᵐ[μ] f := by
  rw [wrap₂, dite_eq_left h]
  exact h.coeFn_toLp

theorem wrap₂_eq {g : Lp E 2 μ} (h : f =ᵐ[μ] g) : wrap₂ μ f = g :=
  Lp.ext ((wrap₂_ae ((Lp.memLp g).ae_eq h.symm)).trans h)
end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-- Free dark cut readings, in the space with 2-norm. -/
def Radar.dusk (R : Radar F) (p r) (x) := wrap₂ (legMeasure G p) (R.dark p r x)

namespace Kit

open Analysis.Langlands

variable [Scene F] [Gates F] (K : Kit F) {A : Lab finiteKit}

/-- Spectral coefficient requirement at any placement.
Uses thermal readings of the relative gauges. -/
def Colors (s : Script B.D A) (x : State K.X A) (v : B.score.Space) : Prop :=
  ∀ (p : Place A) (f), B.score.Test f →
    ⟪v - F.lift F.free.spectral (K.draw p x), B.score.vec f⟫ =
      ∫ z, Age.rt z * ((K.radar.rel z).scope.J (K.draw p x)
            ((K.radar.rel z).scope.sun (K.draw p ((s.rel z).state K.X)))) *
          B.score.K f z ∂kappa G

/-- Stage spectral field. -/
def w (s : Script B.D A) (x : State K.X A) := Classical.epsilon (K.Colors s x)

/-- Free stage dark field as L² vector. -/
def dim (p r) (x : State K.X A) := Classical.epsilon fun v =>
  ∀ q : Place A, v = F.lift (K.radar.dusk p r) (K.draw q x)

/-- Free stage dark field as function on phase pairs. -/
def dark (p) (r : ℝ) (x : State K.X A) : PhasePair G p → ℝ := K.dim p r x

end Kit

end OAI.NumberTheory.Langlands.BlochKato
