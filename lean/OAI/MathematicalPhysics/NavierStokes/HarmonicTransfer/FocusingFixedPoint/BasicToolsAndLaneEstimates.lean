module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Driver
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets

/-! # Pre: basic tools and lane estimates

* `deltaCells`: actual − nominal; tiny corrections
* `Rectangle`: tightening by looking at values
* transport at `rest` speed and perturbations from it
* `boost_zero`: exact grating invisibility against nominal coefficients
* `Bond.dm` and friends: initial trial estimates
-/

open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

open Real (exp)

/-!
## Estimating vertical integrals

Actual (`effV`) and nominal (`AxisymmetricTransport.cells`) totals both use plain boxes
after the speed integrals. Their difference is priced starting from
the corresponding speed integrals of the difference: the
Euler-Maclaurin correction is tiny.

Similarly, partial through-stack integrals gain plain rates up to
the final cell; this last error is tiny and priced with just memory rates.
-/

section

/-- Apply a price estimate; leaves over the price comparison.
Avoids unfolding large operator definitions during instance comparison. -/
scoped macro &"budget " e:term : tactic =>
  `(tactic| with_reducible refine ($e).mono ?_)

/-- `budget` then discharge the comparison by `trop []`. -/
scoped macro &"pay " e:term : tactic => `(tactic| (budget $e; trop []))

omit [Scale] in
theorem delta_mul {R : Type} [Ring R] (x y x' y' : R) :
    x * y - x' * y' = x * (y - y') + (x - x') * y' := by
  rw [mul_sub, sub_mul, sub_add_sub_cancel]

theorem recover {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {b : Tile X} {k : Key X} {f g : Packet b} {a c : ℝ}
    (h : Pays k (f - g) a) (h' : Pays k g c) : Pays k f (max a c) := by
  simpa only [sub_add_cancel] using h.add h'

abbrev Belt := win.slab.Ypk
abbrev Grid := Block → Belt
abbrev tileY := win.slab.ySlab
abbrev tileQ := win.slab.qSlab

def deltaCells (f g : Bulk) : Grid := effV f - AxisymmetricTransport.cells g

def corrY (f : Bulk) : Grid := effV f - AxisymmetricTransport.cells f

def crumb (f : Bulk) (b : Block) (i : Strip) := eta • startQ i (f b)

theorem deltaCells_apply (f g : Bulk) (b : Block) :
    deltaCells f g b =
      corrY f b + ∑ i, (intQ (f b i) - intQ (g b i)) := by
  simp only [Finset.sum_sub_distrib, ← totalQ_apply, deltaCells, corrY, Pi.sub_apply,
    AxisymmetricTransport.cells_apply]
  abel

section
variable [Challenge] [WideOnly]

theorem delta_total (f g : Bulk) :
    totalV f - AxisymmetricTransport.total g = totalY (deltaCells f g) := by
  simp only [totalV_apply, AxisymmetricTransport.total_wide WideOnly.eq,
    deltaCells, ContinuousLinearMap.map_sub]

theorem delta_start (f g : Bulk) (b : Block) (i : Strip) :
    mount f b i - AxisymmetricTransport.column g b i =
      liftQ (startY b (deltaCells f g)) + crumb f b i := by
  simp only [mount_apply, AxisymmetricTransport.column_wide WideOnly.eq,
    AxisymmetricTransport.continuum_apply,
    deltaCells, crumb, ContinuousLinearMap.map_sub]
  abel

end

/-! ### Prefix, suffix and total estimates -/

variable {a : ℝ} {x : TZ}

theorem len_le (b : Block) : ‖b.len‖ ≤ 1 :=
  yBand.norm_le b.len_mem

/-- Uniform bounds on all effective packets. -/
def Covers (x : TZ) (f : Grid) (a : ℝ) : Prop :=
  ∀ (b) {y}, y ∈ yBand.dom → Pays (chart.boxY (x, y)) (f b) a

namespace Covers

variable {f : Grid}

theorem nonneg (h : Covers x f a) : 0 ≤ a :=
  (h .core zero_mem_yBand).nonneg

theorem mem (h : Covers x f a) : x ∈ win.slab.dom :=
  (h .core zero_mem_yBand).mem.1

theorem int_sum (h : Covers x f a) (s : Finset Block) :
    Pays (chart.box x) (∑ b ∈ s, intY b (f b)) a :=
  Pays.sum h.mem h.nonneg _ fun b _ =>
    (Pays.intY (fun _ hy => h b hy) b).mono
      (mul_le_of_le_one_left h.nonneg (len_le b))

theorem total (h : Covers x f a) :
    Pays (chart.box x) (totalY f) a := by
  rw [totalY_apply]
  exact h.int_sum _

theorem start (h : Covers x f a) (b : Block) {y} (hy : y ∈ yBand.dom) :
    Pays (chart.boxY (x, y)) (startY b f) a := by
  rw [startY_apply]
  exact ((h.int_sum _).liftY hy).add_same <|
    (Pays.lowY (fun _ hy => h b hy) b hy).mono (mul_le_of_le_one_left h.nonneg (len_le b))

theorem tail (h : Covers x f a) (b : Block) {y} (hy : y ∈ yBand.dom) :
    Pays (chart.boxY (x, y)) (tailY b f) a := by
  rw [tailY_apply]
  exact ((h.int_sum _).liftY hy).add_same <|
    (Pays.uppY (fun _ hy => h b hy) b hy).mono (mul_le_of_le_one_left h.nonneg (len_le b))

theorem outer_tail (h : Covers x f a) (b : Block) {y} (hy : y ∈ yBand.dom)
    {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ c, b < c → ∀ y ∈ yBand.dom, Pays (chart.boxY (x, y)) (f c) r)
    {u : ℝ} (hu : Pays (chart.boxY (x, y)) (uppY b (f b)) u) :
    Pays (chart.boxY (x, y)) (tailY b f) (max r u) := by
  rw [tailY_apply]
  refine Pays.add (Pays.liftY (Pays.sum h.mem hr _ fun c hc => ?_) hy) hu
  exact (Pays.intY (hf c (Finset.mem_filter.mp hc).2) c).mono
    (mul_le_of_le_one_left hr (len_le c))

end Covers

theorem totalV_bound (hx : x ∈ win.slab.dom) (ha : 0 ≤ a) {f : Bulk}
    (hf : ∀ b i y, y ∈ yBand.dom → Pays (chart.boxY (x, y)) (intQ (f b i)) a) :
    Pays (chart.box x) (totalV f) a := by
  rw [totalV_apply]
  refine Covers.total fun b _ hy => ?_
  rw [effV_apply, effY_apply, totalQ_apply]
  refine Pays.emY (fun y hy => ?_) hy
  have h : (x, y) ∈ tileY.dom := ⟨hx, hy⟩
  exact Pays.sum h ha _ fun i _ => hf b i y hy

/-! ### Tiny corrections -/

variable [Layout] [LayoutBounds]

abbrev crumbFee := scalePowerNorm (-10000)

/-- Very rough bound on actual packets. -/
def Crude (f : Bulk) : Prop :=
  ∀ (b i) {v}, v ∈ tileQ.dom → Pays (memBox b i v) (f b i) (scalePowerNorm 1)

namespace Crude

variable [Theory] {f : Bulk}

theorem int_sum (h : Crude f) (b : Block) {v} (hv : v ∈ tileY.dom) (s : Finset Strip) :
    Pays (chart.boxY v) (∑ i ∈ s, intQ (f b i)) (scalePowerNorm 1) :=
  Pays.sum hv (by positivity) _ fun i _ =>
    Pays.intQ (good hv.1.1) (fun q hq => h b i ⟨hv, hq⟩)

theorem corr (h : Crude f) (b : Block) {v} (hv : v ∈ tileY.dom) :
    Pays (chart.boxY v) (corrY f b) crumbFee := by
  simp only [corrY, Pi.sub_apply, effV_apply, effY_apply,
    AxisymmetricTransport.cells_apply, totalQ_apply]
  refine (Pays.emY_sub (fun y hy => h.int_sum b (v := (v.1, y)) ⟨hv.1, hy⟩ _) hv.2).mono ?_
  change ‖eta‖ / Real.exp (-1e26) * _ ≤ _
  trop []

theorem crumbs (h : Crude f) (b i) {v} (hv : v ∈ tileQ.dom) :
    Pays (memBox b i v) (crumb f b i) crumbFee := by
  have hi : Pays (memBox b i v) (startQ i (f b)) (scalePowerNorm 1) := by
    rw [startQ_apply]
    refine (((h.int_sum b hv.1 _).liftQ hv.2).to_mem _).add_same ?_
    exact Pays.priQ (good hv.1.1.1) (fun _ hq => h b i ⟨hv.1, hq⟩) i hv.2
  unfold crumb
  pay hi.smul_real eta

end Crude

end

/-!
## Horizontal rectangles in Pre
-/

namespace Rectangle

theorem wallOK : win.slab.SquareOK (fun x => chart.τ x.1) chart.ζ :=
  chart.squareOK win chart_S_le

theorem yOK : win.slab.ySlab.SquareOK (fun x => chart.τ x.1.1) (fun x => chart.ζ x.1) :=
  wallOK.prod _

private theorem yDirs (x : TZY) :
    win.slab.ySlab.square (fun x => chart.τ x.1.1) (fun x => chart.ζ x.1) x = chart.dirY x :=
  chart.squareY win.slab yBand.tile rfl x

/-- Improve a uniform plain bound by looking at values on the
horizontal rectangle. -/
theorem promoteY {f : win.slab.Ypk} (hr : star f = f)
    {a : ℝ} (h : ∀ x ∈ win.slab.ySlab.dom, Pays (chart.boxY x) f a)
    {x} (hx : x ∈ win.slab.ySlab.dom)
    {w : ℝ}
    (hh : ∀ y ∈ win.slab.ySlab.dom, ‖y.1.1 - x.1.1‖ < (chart.τ x.1.1)⁻¹ →
      ‖y.1.2 - x.1.2‖ < (chart.ζ x.1)⁻¹ → ‖ev y f‖ ≤ w) :
    Pays (chart.boxY x) f w := by
  rw [Chart.boxY, ← yDirs]
  refine (Horizontal.of_pays (a := a) yOK hr ?_).promote yOK hx hh
  simp only [yDirs]
  exact h

theorem ζ (x) : chart.ζ x = ‖B‖ / chart.Z x := rfl

theorem near_time {t s}
    (ht : ‖s - t‖ < (chart.τ t)⁻¹) : duration s = duration t :=
  chart.S_stable (ht.trans (chart.inv_τ_lt _))

theorem near_norm {t s} (ht : t ∈ win.tile.dom) (hs : s ∈ win.tile.dom)
    (h : ‖s - t‖ < (chart.τ t)⁻¹) : ‖s‖ = ‖t‖ := by
  rw [← chart_S ht, ← chart_S hs]
  exact near_time h

theorem focus {x y} (hx : x ∈ win.slab.dom) (hy : y ∈ win.slab.dom) (hf : Focus x)
    (ht : ‖y.1 - x.1‖ < (chart.τ x.1)⁻¹)
    (hz : ‖y.2 - x.2‖ < (chart.ζ x)⁻¹) : Focus y := by
  refine ⟨(near_norm hx.1 hy.1 ht).trans_le hf.1, ?_⟩
  have h := hz.trans (chart.inv_ζ_lt _)
  rw [chart_Z, ← duration] at h
  rw [← sub_add_cancel y.2 x.2]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ hf.2)
  trop [h, hf.1, hf.2, duration_bounds hx.1]

end Rectangle

/-!
## Design speeds are the exact velocities for free transport
-/

section

variable [Layout] [LayoutBounds]

theorem sole_rest (b i) : Sole (rest b i) := .single_zero _

theorem rest_apply (b i) {x} (hx : x ∈ tileQ.dom) :
    rest b i 0 x = design b i x.2 := by
  rw [rest, Atlas.proto, Pack.single_apply, ite_eq_left rfl]
  exact (atlas b i).protoFld_apply hx

theorem dt_rest (b i) : dt (rest b i) = 0 := (atlas b i).dt_proto
theorem dz_rest (b i) : dz (rest b i) = 0 := (atlas b i).dz_proto
theorem da_rest (b i) : da (rest b i) = 0 := (atlas b i).da_proto

theorem atlas_speed (b i) {q} (hq : q ∈ qBand.dom) :
    max 1 ‖(atlas b i).v q‖ ≤ spanSpeed b i := by
  refine max_le (spanSpeed_rule b i).1 ?_
  by_cases h : AxisymmetricTransport.banked b i
  · rw [atlas, Itin.cyl_v, LayoutBounds.design_banked h, span_banked h]
    exact qBand.norm_le hq
  · rw [span_high h]
    exact (atlas b i).speed q hq

theorem paid_rest (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (rest b i) (spanSpeed b i) := by
  budget Pays.proto _ _ hx
  exact atlas_speed _ _ hx.2

-- Standard data for using the nominal laws on trials
variable [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

omit [NomFacts] [Theory] in
theorem v0_eq (b i) : nominal.v0 b i = rest b i := by
  apply (NominalLaw.law.single_v0 b i).sole.ext (sole_rest b i)
  refine TrigonometricField.ext fun x hx => ?_
  rw [NominalLaw.spec.v0_apply b i hx, rest_apply _ _ hx,
    AxisymmetricTransport.rest, ite_eq_left WideOnly.eq]

abbrev wiggle (t : 𝓡) := Real.exp (-11) / duration t

section

omit [Theory]

theorem paid_u0_sub (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (nominal.u b i - rest b i) (wiggle x.1.1.1) := by
  rw [← v0_eq, wiggle, duration, chart_S hx.1.1.1]
  exact (NomFacts.baseline.fluid b i hx).u

theorem paid_u0 (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (nominal.u b i) (spanSpeed b i) := by
  pay recover (paid_u0_sub b i hx) (paid_rest b i hx)

theorem paid_dz_u0 (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (chart.boxQ x) (dz (nominal.u b i)) (wiggle x.1.1.1 * chart.τ x.1.1.1) := by
  have h := (paid_u0_sub b i hx).dz_boxQ
  simp only [ContinuousLinearMap.map_sub, dz_rest, sub_zero] at h
  pay h

end

end

/-!
## Elementary lane estimates for any trial
-/

variable [Layout] [LayoutBounds]

section
variable [LanePrimitive]

/-- Allocate a speed budget to pay for a lane integral. -/
theorem spend (b i) {x} (hx : x ∈ tileY.dom) {m : 𝓡 → ℝ} {n : ℝ}
    (hb : SpeedBudget m n) (hn : 0 < n)
    {f : Lanelet} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ q ∈ qBand.dom, Pays (memBox b i (x, q)) f (m q * (a / n))) :
    Pays (chart.boxY x) (intQ f) a := by
  have budget : SpeedBudget (fun q => m q * (a / n)) a := by
    simpa only [mul_div_cancel₀ a hn.ne'] using hb.mul_const (div_nonneg ha hn.le)
  exact Pays.intQ_budget (good hx.1.1) hf budget

theorem on_stripe (b i) {x} (hx : x ∈ tileY.dom) {f : Lanelet} {a : ℝ}
    (ha : 0 ≤ a)
    (hf : ∀ q ∈ qBand.dom,
      Pays (memBox b i (x, q)) f (stripe b i x.1 q * (a / load b i x.1.1))) :
    Pays (chart.boxY x) (intQ f) a :=
  spend b i hx (stripe_budget b i hx.1) (by trop []) ha hf

end

variable [Nominal]

variable {w : Wind}

/-- Grating mass is wholly invisible even after multiplication by
an unperturbed coefficient. -/
theorem boost_zero [LanePrimitive] (hw : w.Good) (b i)
    {g : Lanelet} (sg : Sole g)
    (hg : ∀ {x}, x ∈ tileQ.dom → Pays (memBox b i x) g (scalePowerNorm 1)) :
    intQ (w.boost b i * g) = 0 := by
  have h {x} (hx : x ∈ tileY.dom) :
      Pays (chart.boxY x) (intQ (w.boost b i * g)) (scalePowerNorm 1) := by
    refine Pays.intQ (a := atlas b i) (good hx.1.1) (fun q hq => ?_)
    have hy : (x, q) ∈ tileQ.dom := ⟨hx, hq⟩
    pay (hw.fee b i hy).boost.mul (hg hy)
  refine Pack.ext fun j => ?_
  by_cases hj : Label.low j
  · rw [mul_comm, intQ_coeff, sg.mul_apply, hw.boost_low b i j hj, mul_zero,
      ContinuousLinearMap.map_zero]
    rfl
  refine TrigonometricField.ext fun x hx => ?_
  change _ = 0
  have hz := ((h hx).cjet (chart.dirY_zero _) j).norm
  rw [ite_eq_right hj, norm_le_zero_iff] at hz
  exact hz

variable {p : ProfileData}

namespace Bond

theorem fund_rule (z : Bond w p) (t) :
    Trop.Trigger (z.fund t) (scalePowerNorm (-0.00024) ≤ z.fund t ∧ z.fund t ≤ μ t) :=
  z.room t

end Bond

attribute [scoped trop_rule] Bond.fund_rule

-- Standard data for using the nominal laws on trials
variable [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

namespace Bond

variable (z : Bond w p)
include z

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] [Theory] in
theorem ground (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (w.ground b i) (baseWeight b i x.1.1 x.2) :=
  (NomFacts.baseline.mass b i hx).add_same (z.good.fee b i hx).boost

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] in
/-- Pointwise density change: divergence costs a full K,
unlike a complete integral estimate. -/
theorem dm (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.m b i - w.ground b i)
      (trackUnit b i x.1.1.1 * exp 0.160 * stripe b i x.1.1 x.2) := by
  rw [z.mass, add_sub_cancel_left]
  pay ((z.paid_start b i hx).sub (z.paid_fluxZ b i hx).dz_mem).sub (z.paid_fluxA b i hx).da

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem m (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.m b i) (stripe b i x.1.1 x.2) := by
  pay recover (z.dm b i hx) (z.ground b i hx)

omit [Challenge] [WideOnly] [KPop] [DPop] [Vacuum] [NominalLaw] in
theorem crude_m : Crude p.m := by
  intro b i _ hx
  pay z.m b i hx

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] in
theorem du_due (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.u b i - nominal.u b i) (velDue b i x.1.1.1) := by
  pay z.du b i hx

theorem ferry (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.u b i - rest b i) (wiggle x.1.1.1) := by
  rw [← sub_add_sub_cancel (p.u b i) (nominal.u b i) (rest b i)]
  pay (z.du_due b i hx).add ((paid_u0_sub b i hx).to_mem _)

theorem u (b i) {x} (hx : x ∈ tileQ.dom) :
    Pays (memBox b i x) (p.u b i) (spanSpeed b i) := by
  pay recover (z.ferry b i hx) ((paid_rest b i hx).to_mem _)

section

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]

theorem X {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) p.X (μ x.1) := by
  rw [μ, duration, chart_S hx.1]
  exact (z.wall hx).value

theorem dtX {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (dt p.X) (μ x.1 / duration x.1) := by
  rw [μ, duration, chart_S hx.1]
  exact (z.wall hx).vel

theorem accX {x} (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (dt (dt p.X)) (μ x.1 / duration x.1 ^ 2) := by
  rw [μ, duration, chart_S hx.1]
  exact (z.wall hx).acc

end

end Bond

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
