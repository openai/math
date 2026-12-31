module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fee
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Rate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
# Prices and normalization at a year station

For the vertical comparison use the all-zero lag schedule at the year
seats. Thus the hub velocity, normalization (with reference zero)
and full-palette wide-width contact fee are entirely static, even as the
duration of the windows varies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)


/-- Same speed in either orientation. -/
abbrev speed : g.setup.clock.Panel → ℝ :=
  g.clock.speed (b.colors b.hub)

/-- Contact/core price before masking. -/
abbrev charge (a : ℚ) (q : PIT.Qty) : ℝ :=
  g.clock.fee (xy b ι).face b.colors (speed b) a (fun c => q c)

/-- Per-mask fee schedule. -/
abbrev fee (a : ℚ) (q : PIT.Qty) (m : Worth.Mask g.setup) : ℝ :=
  Worth.mass m m * charge b ι a q

/-- Normalization for measuring a contact operation. -/
abbrev rate (τ : Mountain.Task (Worth.Mask g.setup)) : ℝ :=
  τ.rate g.setup 0 (speed b)

lemma rate_pos {τ : Mountain.Task (Worth.Mask g.setup)}
    (hm : 0 < Worth.mass τ.mask τ.mask) (ha : 0 < τ.a) :
    0 < rate b τ :=
  τ.rate_pos g.setup 0 (speed b) hm (g.clock.speed_pos _) ha

open Filter _root_.Topology

lemma fee_lim {I : Type} {U : UFrame I} (a : ℚ) {qs : I → PIT.Qty} {q : PIT.Qty}
    (h : Approaches U (xy b ι).face qs q) (m : Worth.Mask g.setup) :
    Tendsto (fun i => fee b ι a (qs i) m) U.f (𝓝 (fee b ι a q m)) :=
  tendsto_const_nhds.mul <| g.clock.tendsto_fee
    (fun _ => (g.clock.speed_pos _ _).ne') (fun _ _ => tendsto_const_nhds)
    (fun a _ => (Rat.continuous_coe_real.tendsto _).comp (tendsto_pi_nhds.mp h.tendsto a))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
