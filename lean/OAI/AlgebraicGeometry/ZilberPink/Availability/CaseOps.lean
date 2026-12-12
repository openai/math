module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Case
public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixBudget
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarExtension
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleComparison

/-! Costs and operations. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

namespace Case

def regauge (X : Case i) (D : GL i (★ℝ)) := { X with D }

lemma Costs.mono (h : X.Costs k m) (e : m ≤ n) : X.Costs k n :=
  ⟨h.active.mono e,h.dormant.mono e,h.gauge.relax (.cost (by exact_mod_cast e))⟩

lemma Costs.good (h : X.Costs k m) : X.Good k := ⟨_,h⟩

lemma Good.active (h : X.Good k) : X.F.Good :=
  let ⟨_,h⟩ := h
  good_of_fits h.active

lemma Good.dormant (h : X.Good k) : X.G.Good :=
  let ⟨_,h⟩ := h
  good_of_fits h.dormant

lemma Good.gauge (h : X.Good k) : Both (Poly k) X.D :=
  let ⟨_,h⟩ := h
  h.gauge.relax .costPoly

lemma Into.carries {f} (h : X.Into k β Y f) : X.Carries k Y f :=
  ⟨h.active.maps,h.dormant.maps,h.gauge.gaze⟩

lemma Onto.carries {f} (h : X.Onto k β Y f) : X.Carries k Y f :=
  ⟨h.active.maps,h.dormant.maps,h.gauge.gaze⟩

variable [Giant k]

lemma good (a : X.F.Good) (b : X.G.Good) (c : Both (Poly k) X.D) : X.Good k := by
  obtain ⟨m,a⟩ := fits_of_good a
  obtain ⟨n,b⟩ := fits_of_good b
  obtain ⟨d,c⟩ := c.cost
  refine ⟨max (max m n) d,a.mono (by omega),b.mono (by omega),
    c.relax (.cost (by exact_mod_cast le_max_right (max m n) d))⟩

lemma costs_marker : (marker i).Costs k m := by
  have j : Fits m (ModuleFlag.jump 0 : ModuleFlag (★ℂ) i) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (ModuleFlag.jump_good _).1
    · simp [ModuleFlag.jump]
    · simp [ModuleFlag.jump]
  exact ⟨j,j,Both.one⟩

lemma good_marker : (marker i).Good k :=
  (costs_marker (m := 0)).good

lemma Costs.sum (h : X.Costs k m) (g : Y.Costs k m) : (X.sum Y).Costs k m :=
  ⟨h.active.pair g.active,h.dormant.pair g.dormant,h.gauge.sum g.gauge⟩

lemma Good.sum (h : X.Good k) (g : Y.Good k) : (X.sum Y).Good k :=
  let ⟨_,h⟩ := h
  let ⟨_,g⟩ := g
  ⟨_,(h.mono (le_max_left ..)).sum (g.mono (le_max_right ..))⟩

lemma Costs.regauge (h : X.Costs k m) {D} (e : GaugeClose (Subpower k) X.D D) :
    (X.regauge D).Costs k m := by
  refine ⟨h.active,h.dormant,?_⟩
  simpa [Case.regauge] using h.gauge.mul e.both

lemma Costs.changeBy (h : X.Costs k m) {g : GL i (★ℝ)} (c : Both (Subpower k) g) :
    (X.changeBy g).Costs k m :=
  ⟨h.active.push (cxGL g).isUnit,h.dormant.push (cxGL g).isUnit,c.mul h.gauge⟩

lemma Costs.of_haze (h : X.Costs k m) {Y} (a : X.NearCases k β v Y) :
    Y.Costs k m := by
  obtain ⟨_,_,e⟩ := a.active
  obtain ⟨_,_,_,_,f⟩ := a.dormant
  exact ⟨by rw [← e]; exact h.active.push (Units.isUnit _),
    by rw [← f]; exact h.dormant.push (Units.isUnit _), (h.regauge a.gauge).gauge⟩

lemma Good.of_haze (h : X.Good k) {Y} (a : X.NearCases k β v Y) :
    Y.Good k :=
  let ⟨_,h⟩ := h
  ⟨_,h.of_haze a⟩

lemma Carries.mul {f g} (h : Y.Carries k Z g) (t : X.Carries k Y f) :
    X.Carries k Z (g*f) :=
  ⟨by rw [Matrix.map_mul]; exact h.active.mul t.active,
    by rw [Matrix.map_mul]; exact h.dormant.mul t.dormant, h.gauge.mul t.gauge⟩

variable [Giant (swell k β)]

lemma Into.mul {f g} (h : Y.Into k β Z g) (t : X.Into k β Y f) :
    X.Into k β Z (g*f) :=
  ⟨h.small.mul t.small,
    by rw [Matrix.map_mul]; exact h.active.mul t.active,
    by rw [Matrix.map_mul]; exact h.dormant.mul t.dormant, h.gauge.mul t.gauge⟩

lemma Onto.mul {f g} (h : Y.Onto k β Z g) (t : X.Onto k β Y f) :
    X.Onto k β Z (g*f) :=
  ⟨h.small.mul t.small,
    by rw [Matrix.map_mul]; exact h.active.mul t.active,
    by rw [Matrix.map_mul]; exact h.dormant.mul t.dormant, h.gauge.mul t.gauge⟩

end Case

end OAI.AlgebraicGeometry.ZilberPink.Availability
