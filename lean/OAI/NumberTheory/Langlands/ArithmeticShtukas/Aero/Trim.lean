module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tour.Return
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Uniform eligibility on the returning wave
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {q p : Pole g K}

namespace Pilot

variable (a : Pilot q p)

/-- Moving measurement reads these colors in p's yellow campaign. -/
abbrev fold : g.clock.Color → g.clock.Color :=
  g.clock.fold p.d.p (g.d.highFold a.s.k)

/-- Scaling relating the payroll to the moving measurement. -/
abbrev gain : ℝ := a.v.factor p.d a.s.k

lemma gain_pos : 0 < a.gain := g.amp_pos _

/-- Additional conditions used for billing the yellow campaign. -/
structure Trim (b : Spark g) : Prop where
  gain : a.gain ≤ 2
  range : (a.box b).All fun t => g.d.Range g.clock p.d.P (a.fold t)

end Pilot

namespace Tour.Good
open Filter Topology

variable {I : Type} {U : UFrame I} {w : Tour q p I} {b : Spark g} (h : w.Good U b)

include h

lemma gain : Tendsto (fun i => (w.pilot i).gain) U.f (𝓝 1) :=
  g.amp_zero ▸ (g.continuous_amp.tendsto 0).comp (Tour.gap h.returns)

lemma fold (t : g.clock.Color) :
    Tendsto (fun i => (w.pilot i).fold (g.clock.shift (w.x.lag i) t)) U.f (𝓝 t) := by
  simp only [Pilot.fold, g.clock.fold_shift_eq_shift]
  have e := g.clock.continuous_shift.continuousAt.tendsto.comp
    ((Tour.gap h.returns).prodMk_nhds (tendsto_const_nhds (x := t)))
  simpa only [g.clock.shift_zero] using! e

theorem trim : ∀ᶠ i in U.f, (w.pilot i).Trim b := by
  have short := (h.valid U.nonempty.some).short
  have : ∀ᶠ i in U.f, ((w.pilot i).box b).All
      (fun t => g.d.Range g.clock p.d.P ((w.pilot i).fold t)) := by
    simp only [Pilot.box, Pole.atLag, Spark.atTurn_all]
    exact b.eventually_all fun j => (h.fold _).eventually
      ((short.short j).range.mono (Lists.half_le_log p.d.p.property.one_lt)).eventually
  exact (this.and (h.gain.eventually_le_const (by norm_num : (1:ℝ) < 2))).mono
    fun _ e => ⟨e.2,e.1⟩

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
