module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Fast.Cache
public import OAI.Analysis.AsymptoticField.AnalyticBall.Constructions

/-! # Station purses and differentiating transactions

`Purses` gives the solver toolkit on these station spaces.
`Sales` handles their particular operations.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Analysis.AsymptoticField HarmonicTransfer Ports MovingDomain TwoRegionControl Repinning Set
open Filter
open scoped Topology FastCol Repinning.Fast

variable [Scale] [p : Params]

namespace Repinning

section

variable [Return.Baseline]

/-- Purse for supplements and refunds. -/
def cashPurse (d : Dial) : AnalyticGauge Bill where
  B := Cash d
  Plot := Bill.Plot

/-- Purse for a station payload. -/
def packPurse (d : Dial) (S P D : ℝ) : AnalyticGauge Pack where
  B x r := Fee d x (S * r) (P * r) (D * r)
  Plot := Pack.Plot

class Purses : Prop where
  totalCash {d : Dial} (hd : d.OK) : (cashPurse d).Firm
  totalPack {d : Dial} (hd : d.OK) {S P D} : 0 ≤ S → 0 ≤ P → 0 ≤ D → (packPurse d S P D).Firm

theorem Purses.cash [Purses] {d : Dial} (hd : d.OK) : (cashPurse d).Good :=
  (totalCash hd).toGood

theorem Purses.pack [Purses] {d : Dial} (hd : d.OK) {S P D}
    (hs : 0 ≤ S) (hp : 0 ≤ P) (hc : 0 ≤ D) : (packPurse d S P D).Good :=
  (totalPack hd hs hp hc).toGood

/-- Compatibility with plots, pointwise limits and tangents.
The tangents use the ambient product topology. -/
class Sales : Prop where
  -- Continuity
  request_continuous : Continuous request
  incident_continuous : Continuous Pack.incident
  emit_limit {b : ℕ → Wind} {b' : Wind}
      (vb : ∀ᶠ n in atTop, Visible (b n)) (vb' : Visible b')
      (gap : ∀ t ∈ hours, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ watch t, ‖b n t x - b' t x‖ ≤ ε) :
    Tendsto (fun n => emit (b n)) atTop (𝓝 (emit b'))

  -- Emit and request
  plot {b} : Peered b → Bill.Plot (fun z => emit (b z))
  reg_tangent {b : 𝓡 → Wind} {b' : Wind} (reg : ∀ t ∈ hours,
      RegularOn (fun p => b p.1 t p.2) (Metric.ball (0 : 𝓡) 1 ×ˢ univ))
      (tan : ∀ t ∈ hours, ∀ x ∈ watch t, HasDerivAt (fun z => b z t x) (b' t x) 0) :
    HasSlope (fun z => emit (b z)) (emit b')
  request_tangent {x : 𝓡 → Pack} {x' : Pack} : HasSlope x x' →
    HasSlope (fun z => request (x z)) (request x')

  -- Incidence
  incident_plot {x} : Pack.Plot x → ∀ t y, Disc (fun z => (x z).incident t y)
  ambient_tangent [Base] {x : 𝓡 → Pack} {x' : Pack} (tan : HasSlope x x') (t y) :
    HasDerivAt (fun z => (x z).ambient t y) (x'.incident t y) 0

end

/-! ## Plot calculus -/

namespace Tables

/-!
Use pointwise purses as a stepping stone. The full fee will be
a closed restriction; for plot operations now, pointwise is enough.
-/

open AnalyticGauge

section
omit [Params]

def wind : AnalyticGauge Wind := .pi fun _ => .pi fun _ => .std AsymptoticVector3
theorem firm_wind : wind.Firm := firm_pi fun _ => firm_pi fun _ => firm_std _

def clip : AnalyticGauge Clip := wind.prod (wind.prod wind)
theorem firm_clip : clip.Firm := firm_wind.prod (firm_wind.prod firm_wind)

end

def line : AnalyticGauge Line := .pi fun _ => .std _
theorem firm_line : line.Firm := firm_pi fun _ => firm_std _

def basisCore (P D : ℝ) : AnalyticGauge Bill :=
  (line.discount P).prod ((line.discount P).prod (clip.discount D))

def basis (P D : ℝ) : AnalyticGauge Bill :=
  { basisCore P D with Plot := Bill.Plot }

theorem basis_eq (P D : ℝ) : basis P D = basisCore P D :=
  eq_of_iff (fun _ _ => .rfl) fun _ =>
    ⟨fun ⟨h, j, s, p, c⟩ => ⟨h, j, s, p, c⟩, fun ⟨h, j, s, p, c⟩ => ⟨h, j, s, p, c⟩⟩

theorem firm_basis {P D} (hp : 0 ≤ P) (hc : 0 ≤ D) : (basis P D).Firm :=
  (basis_eq ..).symm ▸ (firm_line.discount hp).prod
    ((firm_line.discount hp).prod (firm_clip.discount hc))

end Tables

namespace Bill.Plot
variable {x y : 𝓡 → Bill}

private theorem useTable : (Tables.basis 1 1).Good :=
  (Tables.firm_basis zero_le_one zero_le_one).toGood

theorem const (v : Bill) : Plot (fun _ => v) :=
  useTable.plot_const v

theorem add (hx : Plot x) (hy : Plot y) : Plot (fun z => x z + y z) :=
  useTable.plot_add hx hy

theorem sub (hx : Plot x) (hy : Plot y) : Plot (fun z => x z - y z) :=
  useTable.plot_sub hx hy

theorem congr (hx : Plot x) (e : ∀ z, ‖z‖ < 1 → x z = y z) : Plot y :=
  useTable.plot_congr hx e

theorem sum {ι : Type*} (s : Finset ι) {f : ι → 𝓡 → Bill} (h : ∀ i ∈ s, Plot (f i)) :
    Plot (fun z => ∑ i ∈ s, f i z) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f Plot (fun _ _ => add) (.const _) h

end Bill.Plot

namespace Pack.Plot
variable {x y : 𝓡 → Pack}

theorem const (v : Pack) : Plot (fun _ => v) where
  r _ := .const _
  bill := .const _

theorem add (hx : Plot x) (hy : Plot y) : Plot (fun z => x z + y z) where
  r t := (hx.r t).add (hy.r t)
  bill := hx.bill.add hy.bill

end Pack.Plot

/-! ## Tangents -/

theorem hasSlope_line {f : 𝓡 → Line} {v} :
    HasSlope f v ↔ ∀ t, HasDerivAt (fun z => f z t) (v t) 0 :=
  hasSlope_pi.trans (forall_congr' fun _ => hasSlope_hasDerivAt)

omit [Params] in
theorem hasSlope_wind {f : 𝓡 → TwoRegionControl.Wind} {v} :
    HasSlope f v ↔ ∀ t y, HasDerivAt (fun z => f z t y) (v t y) 0 :=
  hasSlope_pi.trans (forall_congr' fun _ =>
    hasSlope_pi.trans (forall_congr' fun _ => hasSlope_hasDerivAt))

end Repinning

namespace Asymptotic.HasSlope

section
omit p
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module 𝓡 X] [Module 𝓡 Y]
    [TopologicalSpace X] [TopologicalSpace Y] {z : 𝓡 → X × Y} {v : X × Y}

private theorem fst (h : HasSlope z v) : HasSlope (fun s => (z s).1) v.1 :=
  (hasSlope_prod.mp h).1

private theorem snd (h : HasSlope z v) : HasSlope (fun s => (z s).2) v.2 :=
  (hasSlope_prod.mp h).2

end

section
variable {b : 𝓡 → Bill} {b' : Bill} (hb : HasSlope b b')
include hb

theorem h (t) : HasDerivAt (fun z => (b z).1 t) (b'.1 t) 0 :=
  hasSlope_line.mp (fst hb) t

theorem j (t) : HasDerivAt (fun z => (b z).2.1 t) (b'.2.1 t) 0 :=
  hasSlope_line.mp (fst (snd hb)) t

theorem side (t y) : HasDerivAt (fun z => (b z).2.2.1 t y) (b'.2.2.1 t y) 0 :=
  hasSlope_wind.mp (fst
    (snd (snd hb))) t y

theorem parent (t y) : HasDerivAt (fun z => (b z).2.2.2.1 t y) (b'.2.2.2.1 t y) 0 :=
  hasSlope_wind.mp (fst
    (snd (snd (snd hb)))) t y

theorem child (t y) : HasDerivAt (fun z => (b z).2.2.2.2 t y) (b'.2.2.2.2 t y) 0 :=
  hasSlope_wind.mp (snd
    (snd (snd (snd hb)))) t y

end

variable {x : 𝓡 → Pack} {v : Pack}

theorem r (hx : HasSlope x v) (t) :
    HasDerivAt (fun z => (x z).r t) (v.r t) 0 :=
  hasSlope_line.mp (fst hx) t

theorem bill (hx : HasSlope x v) :
    HasSlope (fun z => (x z).bill) v.bill :=
  snd hx

theorem r_exact {r : Line} (hx : HasSlope x v) (r₀ : Line)
    (h : ∀ᶠ z in 𝓝 0, (x z).r = r₀ + z • r) : v.r = r :=
  (fst hx).unique
    (by simpa using ((hasSlope_const r₀).add (hasSlope_smul r)).congr h)

theorem pin {d : Dial} (hx : HasSlope x v)
    (hp : ∀ᶠ z in 𝓝 0, Pin d (x z)) : Pin d v :=
  fun t ht => (h (bill hx) t).unique
    ((r hx t).congr_of_eventuallyEq (hp.mono fun _ h => h ht))

theorem redeems [Return.Baseline] [Sales] {d : Dial}
    {b : 𝓡 → Bill} {w : Bill}
    (hx : HasSlope x v) (hb : HasSlope b w)
    (h : ∀ᶠ z in 𝓝 0, Redeems d (x z) (b z)) : Redeems d v w := by
  refine ⟨pin hx (h.mono fun _ hz => hz.pin),
    (Sales.request_tangent hx).unique ?_⟩
  exact hb.congr (h.mono fun _ hz => hz.request_eq)

end Asymptotic.HasSlope
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
