module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Test density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- A pair of finite stencils along positive price axes (only finiteness used). -/
structure Meter where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  y : I → ℝ
  x : J → ℝ

attribute [instance] Meter.fi Meter.fj

/-- Polarization of the all-ones width. -/
def light (b : Spark g) := g.clock.polar (fun a : b.face => b.colors a) 1

/-- Test density: sum of leading numerical volumes on mixed widths. -/
def Meter.rho (m : Meter) (r : g.d.Leg → ℝ) (y x : Spark g) : ℝ :=
  ∑ i, ∑ j, g.clock.lenRR r (m.x j • light x + m.y i • light y)

/-- Amplitude at a lag. -/
def Pole.amp (q : Pole g K) (k : g.d.High → ℤ) (v : Vista g K) :=
  g.amp (v.r - q.lag k)

lemma Pole.amp_pos (q : Pole g K) (k : g.d.High → ℤ) (v : Vista g K) :
    0 < q.amp k v := g.amp_pos _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
