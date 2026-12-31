module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Leg.Middle
public import OAI.MathematicalPhysics.NewtonianGravity.One.JoinSetup
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Stamp
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Reset

/-!
# Matching the site predictions

We use the regularity of the core straight leg to invert the site component
of the straight mismatch. This gives a tame recovery of the two split
velocities and opposite gauge coordinates from winding, energy, given gauge
coordinates and site mismatch. In particular we get stability/good conditioning
for this piece of the joining argument, as well as an explicit straight
solution to compare against.

Here we transport through the changes of chart, which are tame (using
the special shape chart estimates at nearly collinear configurations).
-/

noncomputable section

/-!
## The core straight match

We apply the Basis single-leg results at group-transformed references.

* `Core`: given data, in common units (one end specified).
* Solution data `Leg.Triple`; site mismatch `gap`, with regular
  derivative against this block; straight solve `answer`.
* At references we can work by compactness for this model (even
  though chart changes later may involve nearly collinear rows).
  We have regularity also at all design-wise limits.
* We get a decoder (`extract`) for the solution block, given the data
  and a mismatch. It's tame; at zero mismatch, it's locally `answer`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

set_option maxSynthPendingDepth 3

variable {P : Problem}

open scoped Topology
open Three (Dim)
open NC

/-- ((Separated-site masses, Kepler parameter), (energy, winding), duration guess,
sticking rows). -/
abbrev Core (D : Dim) :=
  (Mass (SplitIx D.p) × ℝ) × (ℝ × ℝ) × ℝ × Y D.Ext D.d
abbrev Out (D : Dim) := Leg.Triple D.p D.d
abbrev Delta (D : Dim) := Y (Option D.Ext) D.d

section

variable {D : Dim} (L : Leg D.p) (s : Side)

def Good (z : Core D × Out D) : Prop :=
  let c := z.1
  L.MiddleRef c.1.1 s c.1.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2 z.2

def gap (z : Core D × Out D) : Delta D :=
  let c := z.1
  L.middle c.1.1 s c.1.2 c.2.1.1 c.2.1.2 c.2.2.2 z.2

def answer (c : Core D) : Out D :=
  L.solve c.1.1 s c.1.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2

namespace Good

variable {L s} {z : Core D × Out D} (hz : Good L s z)
include hz

lemma zero : gap L s z = 0 := Leg.MiddleRef.middle_zero hz

lemma solve : answer L s z.1 = z.2 := Leg.MiddleRef.solve_eq hz

-- Here and below keep the large maps abstract for defeq tests once possible.
attribute [local irreducible] Leg.middle Leg.solve

lemma regular : Function.Bijective (fderiv ℝ (fun u => gap L s (z.1, u)) z.2) := by
  unfold gap; exact Leg.MiddleRef.middle_bijective hz

lemma gap_nc : NCAt (gap L s) z := by
  unfold gap
  refine Leg.MiddleRef.nc_middle ?_ ?_ ?_ ?_ ?_ ?_ hz <;> nc

lemma answer_nc : NCAt (answer L s) z.1 := Leg.MiddleRef.solve_joint hz

lemma solves : ∀ᶠ c in 𝓝 z.1, gap L s (c, answer L s c) = 0 := by
  have h : Tendsto id (𝓝 z.1) (𝓝 z.1) := tendsto_id
  filter_upwards [Leg.MiddleRef.eventually_solve hz h.fst_nhds.fst_nhds h.fst_nhds.snd_nhds
    h.snd_nhds.fst_nhds.fst_nhds h.snd_nhds.fst_nhds.snd_nhds
    h.snd_nhds.snd_nhds.fst_nhds h.snd_nhds.snd_nhds.snd_nhds] with c hc
  exact hc.middle_zero

end Good

section

/-- Vary just the winding. -/
def sweep (L : Leg D.p) (s : Side) (p : ℝ × Core D) (ω : ℝ) : V D.d :=
  p.1 • (answer L s (p.2.1, (p.2.2.1.1, ω), p.2.2.2)).1

def slope (L : Leg D.p) (s : Side) (p : ℝ × Core D) :=
  ⟪axis _ 0, fderiv ℝ (sweep L s p) p.2.2.1.2 1⟫

variable {L s} {z : Core D × Out D}

lemma Good.nonzero (hz : Good L s z) {r : ℝ} (hr : r ≠ 0)
    (hv : ⟪axis _ 0, z.2.2.2⟫ ≠ 0) :
    slope L s (r, z.1) ≠ 0 := by
  obtain ⟨c, hc, d⟩ := Leg.MiddleRef.exists_hasDerivAt_solve hz
  have d' : HasDerivAt (sweep L s (r, z.1)) (r • (c • z.2.2.2)) z.1.2.1.2 :=
    d.const_smul r
  simp only [slope, fderiv_apply_one_eq_deriv, d'.deriv, real_inner_smul_right]
  exact mul_ne_zero hr (mul_ne_zero hc hv)

lemma Good.slope_cont (hz : Good L s z) (r : ℝ) :
    ContinuousAt (slope L s) (r, z.1) := by
  have ha : ContDiffAt ℝ (0 + 1) (answer L s) z.1 := hz.answer_nc.analyticAt.contDiffAt
  have hd : ContDiffAt ℝ (0 + 1) (Function.uncurry (sweep L s)) ((r, z.1), z.1.2.1.2) :=
    contDiffAt_fst.fst.smul ((ha.comp ((r, z.1), z.1.2.1.2)
      (f := fun p => (p.1.2.1, (p.1.2.2.1.1, p.2), p.1.2.2.2)) (contDiffAt_fst.snd.fst.prodMk
      ((contDiffAt_fst.snd.snd.fst.fst.prodMk contDiffAt_snd).prodMk
        contDiffAt_fst.snd.snd.snd))).fst)
  have hc := (hd.fderiv_succ contDiffAt_snd.snd.fst.snd).continuousAt
  exact continuousAt_const.inner (hc.clm_apply continuousAt_const)

end

/-! ## Producing a reference from a leg -/

private abbrev Input (D : Dim) :=
  (Mass (SplitIx D.p) × ℝ) × ℝ × Y D.Ext D.d

private def assemble (d : Input D) : Core D × Out D :=
  let m := d.1.1
  let k := d.1.2
  let t := d.2.1
  let y := d.2.2
  let w := L.winding m k 0 t y
  let v := L.splitV m t y
  let y' := L.transfer m t y
  let v' := L.endV t y
  match s with
  | .future => (((m, k), (0, w), t, y), v, y', v')
  | .past => (((m, k), (0, w), t, y'), v', y, v)

private lemma assemble_good {d : Input D} (hm : d.1.1.Pos) (hk : 0 < d.1.2)
    (hr : L.Regular d.1.1 0 d.2.1 d.2.2) :
    Good L s (assemble L s d) := by
  cases s <;> simp only [Good, assemble, Leg.MiddleRef] <;> exact ⟨hm, hk, hr, rfl, rfl, rfl, rfl⟩

private lemma assemble_nc {d : Input D} (hm : d.1.1.Pos) (hk : 0 < d.1.2)
    (hr : L.Regular d.1.1 0 d.2.1 d.2.2) :
    NCAt (assemble L s) d := by
  cases s <;> unfold assemble <;> dsimp only <;> nc [hr.time_pos, hr.energy]

end

section

variable (b : P.Bridge) (s : Side) (g : Gr P.D.d)

def rows0 : Y P.D.Ext P.D.d :=
  Y.scale (b.gain s).1 (b.gain s).2 (g.act (b.q s).y)

def pushV (v : V P.D.d) : V P.D.d :=
  ((b.gain s).2 * g.sigma) • g.Q v

def core0 : Core P.D :=
  ((P.sep, P.κ), (0, b.wind g), b.guess g, b.rows0 s g)

def out0 : Out P.D :=
  (b.pushV s g (b.ticket s).1,
    b.rows0 s.flip g, b.pushV s.flip g (b.ticket s.flip).1)

private lemma assemble0 (he : b.d.Exact) (hg : g.Positive) :
    assemble b.d.leg s ((P.sep, P.κ), b.guess g, g.act b.d.y) =
      (b.core0 s g, b.out0 s g) := by
  have vel (j : Side) : (b.ticket j).1 = (b.q j).vel j := rfl
  cases s <;>
    simp only [assemble, core0, out0, pushV, rows0, guess, wind,
      b.d.winding_gr hg, b.d.splitV_gr hg, he.transfer_gr hg, he.endV_gr hg,
      vel, Side.flip, gain_future, gain_past, q, one_mul, Y.scale_same, one_smul]

end

variable {α : Type} {l : Filter α} {b : α → P.Bridge} {g : α → Gr P.D.d}

local notation "A" => fun i => Query.a (d (b i))

/-- The unknowns as a function of data and site mismatch. -/
def extract (b : P.Bridge) (s : Side) (g : Gr P.D.d) (p : Core P.D × Delta P.D) : Out P.D :=
  (inverseNear (fun z => (z.1, gap b.d.leg s z)) (b.core0 s g, b.out0 s g) p).2

attribute [local irreducible] gap answer core0 out0

namespace Scene

variable (h : Scene l b g)
include h

lemma grBox : ∀ᶠ i in l, g i ∈ Gr.box P.D.d :=
  h.mem.mono fun _ hi => Half.subset_box _ hi

variable (H : Env P) (s : Side)
include H

local notation "C" => fun i => core0 (b i) s (g i)
local notation "R" => fun i => out0 (b i) s (g i)
local notation "Z" => fun i => ((C) i, (R) i)
local notation "O" => fun i => Query.o (d (b i))

lemma good : ∀ᶠ i in l, Good (b i).d.leg s ((Z) i) := by
  filter_upwards [h.mem, h.grBox, h.query.eventually H.layouts.exact,
    h.query.eventually H.layouts.regular_pointwise] with i hm hb he hr
  rw [← assemble0 _ _ _ he (Half.positive hm)]
  exact assemble_good _ _ P.sepMass_pos (P.t.k_pos P.m_pos) (hr _ hb)

/-- Regularity at design-wise limits, in common outer units for both ends. -/
lemma goodLim :
    ∀ᶠ p in fibers l O, ∃ (L : Leg P.D.p) (z : Core P.D × Out P.D),
      (∀ᶠ i in p.2, (b i).d.leg = L) ∧ Tendsto Z p.2 (𝓝 z) ∧ Good L s z := by
  filter_upwards [H.layouts.regular_limit h.query h.grBox,
    fibers_eventually O h.mem, fibers_eventually O (h.query.eventually H.layouts.exact)]
    with p lim hm he
  obtain ⟨L, t, y, hL, ht, hy, hr⟩ := lim
  let u : Input P.D := ((P.sep, P.κ), t, y)
  have mass : u.1.1.Pos := P.sepMass_pos
  have k : 0 < u.1.2 := P.t.k_pos P.m_pos
  refine ⟨L, assemble L s u, hL, ?_, assemble_good _ _ mass k hr⟩
  have hc := (assemble_nc L s mass k hr).analyticAt.continuousAt
  refine (hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds hy))).congr' ?_
  filter_upwards [hm, he, hL] with i hmi hei hLi
  rw [Function.comp_apply, ← hLi]
  exact assemble0 _ _ _ hei (Half.positive hmi)

lemma refs : Moderate l A Z := by
  refine OuterBound.moderate (OuterBound.of_lim ?_) h.above
  filter_upwards [h.goodLim H s] with _ ⟨_, z, _, hz, _⟩ using ⟨z, hz⟩

lemma answer_tracks : Tracks 3 l A C (fun i => answer (b i).d.leg s) R := by
  constructor
  · refine Tame.of_lim h.above ?_
    filter_upwards [h.goodLim H s] with _ ⟨L, z, hL, hz, good⟩
    exact ⟨z.1, answer L s, hz.fst_nhds, good.answer_nc.analyticAt.contDiffAt,
      hL.mono fun _ e => by rw [e]⟩
  · exact Adjacent.of_eventuallyEq ((h.good H s).mono fun _ hz => hz.solve)

lemma answer_solves {c : α → Core P.D} (dc : Adjacent l A c C) :
    ∀ᶠ i in l, gap (b i).d.leg s (c i, answer (b i).d.leg s (c i)) = 0 := by
  refine (transfer O).mp ?_
  filter_upwards [h.goodLim H s, dc.sub.fibers h.above] with p ⟨L, z, hL, hz, good⟩ d
  have hc : Tendsto c p.2 (𝓝 z.1) := tendsto_of_sub_tendsto d hz.fst_nhds
  filter_upwards [hc.eventually good.solves, hL] with i e hLi
  rwa [hLi]

omit h H in
private lemma family_limit {E F G Ω : Type} [FastBox E] [FastBox F] [FastBox G]
    {a : α → ℝ} {o : α → Ω} {x : α → E × F} {f : α → E × F → G}
    (ha : Above l o a) (hx : Moderate l a x)
    (hl : ∀ᶠ p in fibers l o, ∃ z g, Tendsto x p.2 (𝓝 z) ∧ AnalyticAt ℝ g z ∧
      Function.Bijective (fderiv ℝ (fun u => g (z.1, u)) z.2) ∧ (∀ᶠ i in p.2, f i = g)) :
    TameFamily 3 l a x f := by
  refine ⟨by decide, hx, Tame.of_lim ha ?_, ModIso.of_lim ha ?_⟩
  · exact hl.mono fun _ ⟨z, g, d, c, _, e⟩ => ⟨z, g, d, c.contDiffAt, e⟩
  filter_upwards [hl] with p ⟨z, g, d, c, r, e⟩
  have cd : ContDiffAt ℝ (0 + 1) (fun y : (E × F) × F => g (y.1.1, y.2)) (z, z.2) :=
    c.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have t := (ContDiffAt.fderiv_succ (f := fun y u => g (y.1, u)) cd
    contDiffAt_snd).continuousAt.tendsto.comp d
  refine ⟨_, t.congr' ?_, ⟨(LinearEquiv.ofBijective _ r).toContinuousLinearEquiv, rfl⟩⟩
  exact e.mono fun i hi => by simp only [hi, Function.comp_apply]

lemma gap_family : TameFamily 3 l A Z (fun i => gap (b i).d.leg s) := by
  refine family_limit h.above (h.refs H s) ?_
  filter_upwards [h.goodLim H s] with _ ⟨L, z, hL, hz, good⟩
  exact ⟨z, gap L s, hz, good.gap_nc.analyticAt, good.regular,
    hL.mono fun _ e => by rw [e]⟩

lemma recover {z} (dz : Adjacent l A z Z) :
    ∀ᶠ i in l, (b i).extract s (g i) ((z i).1, gap (b i).d.leg s (z i)) = (z i).2 := by
  have t : Tendsto (fun i => (i, z i)) l (micro l A Z) := tendsto_micro.mpr ⟨tendsto_id, dz.sub⟩
  exact (t.eventually (h.gap_family H s).augment.left).mono fun _ e => congrArg Prod.snd e

lemma extracted {c} (dc : Adjacent l A c C) :
    ∀ᶠ i in l, (b i).extract s (g i) (c i, 0) = answer (b i).d.leg s (c i) := by
  have d := dc.prod ((h.answer_tracks H s).adj dc)
  filter_upwards [h.recover H s d, h.answer_solves H s dc] with i e e'
  rwa [← e']

lemma extract_tracks :
    Tracks 3 l A (fun i => ((C) i, 0)) (fun i => (b i).extract s (g i)) R := by
  have e : Adjacent l A (fun i => ((C) i, 0))
      (fun i => ((C) i, gap (b i).d.leg s ((Z) i))) :=
    .prod .refl (.of_eventuallyEq ((h.good H s).mono fun _ hz => hz.zero.symm))
  constructor
  · exact ((h.gap_family H s).augment.inverse.tame.move e.sub).snd
  · refine Adjacent.of_eventuallyEq ?_
    filter_upwards [h.extracted H s .refl, h.good H s] with i e good
    exact e.trans good.solve

lemma slope_unit {c} (dc : Adjacent l A c C)
    (vel : OuterUnit l O (fun i => ⟪axis _ 0, ((R) i).2.2⟫)) :
    ModUnit l A (fun i => slope (b i).d.leg s (((b i).gain s).2⁻¹, c i)) := by
  refine OuterUnit.modUnit (OuterUnit.of_lim ?_) h.above
  filter_upwards [h.goodLim H s, vel.fibers, (h.gainCompact s).fibers, dc.sub.fibers h.above]
    with p ⟨L, z, hL, hz, good⟩ ⟨v, hv, dv⟩ ⟨r, hr, dr⟩ d
  have hv' : ⟪axis _ 0, z.2.2.2⟫ ≠ 0 := by
    rwa [← tendsto_nhds_unique dv (tendsto_const_nhds.inner hz.snd_nhds.snd_nhds.snd_nhds)]
  have lim := (good.slope_cont r.2⁻¹).tendsto.comp
    ((dr.snd_nhds.inv₀ hr.2.ne').prodMk_nhds (tendsto_of_sub_tendsto d hz.fst_nhds))
  exact ⟨_, good.nonzero (inv_ne_zero hr.2.ne') hv',
    lim.congr' (hL.mono fun i e => by simp only [Function.comp_apply, e])⟩

end Scene

/-! ## Transport to the gauge chart -/

open OAI.MathematicalPhysics.NewtonianGravity.One.Gauge (GaugeCoord)

/-- Winding, energy (common units), given gauge coordinates (angular level,
group and shape). -/
abbrev Pin (D : Dim) := ℝ × ℝ × GaugeCoord D.p D.d

/-- Velocity label, opposite gauge coordinates and velocity label. -/
abbrev Reply (D : Dim) := V D.d × GaugeCoord D.p D.d × V D.d

section
variable {D : Dim}

/-- Extract gauge coordinates (omit spinor block). -/
def coords (a : Base D) : GaugeCoord D.p D.d := (a.1, a.2.1)

def reply (x : Vars D) : Reply D := (x.1.1, coords x.2.1, x.2.2.1)

end

section
variable (b : P.Bridge) (s : Side)

def pin0 (g : Gr P.D.d) : Pin P.D :=
  (b.wind g, 0, Gauge.center _ g)

def reply0 (g : Gr P.D.d) : Reply P.D :=
  reply (b.start s g)

def pushY := Y.scale (κ := P.D.Ext) (d := P.D.d) (b.gain s).1 (b.gain s).2
def pullY := Y.scale (κ := P.D.Ext) (d := P.D.d) (b.gain s).1⁻¹ (b.gain s).2⁻¹

def rows (c : GaugeCoord P.D.p P.D.d) :=
  b.pushY s (Gauge.encode (b.q s).y c)

def readRows (y : Y P.D.Ext P.D.d) :=
  Gauge.decode (b.q s).y (b.pullY s y)

def readV (g : Gr P.D.d) (v : V P.D.d) :=
  ((b.gain s).2 * g.sigma)⁻¹ • g.R v

lemma pull_push (y) : b.pullY s (b.pushY s y) = y := by
  rw [pullY, pushY, Y.scale_scale, inv_mul_cancel₀ (b.gain_pos s).1.ne',
    inv_mul_cancel₀ (b.gain_pos s).2.ne', Y.scale_same, one_smul]

lemma read_push {g : Gr P.D.d} (hg : g.Positive) (v) :
    b.readV s g (b.pushV s g v) = v := by
  rw [readV, pushV, map_smul, inv_smul_smul₀ (mul_pos (b.gain_pos s).2 hg.sigma).ne',
    ← mul_apply_eq_comp, g.R_mul_Q P.D.hd]
  rfl

/-- Data in gauge coordinates → data for the core. -/
def pack (p : Pin P.D) : Core P.D :=
  ((P.sep, P.κ), (p.2.1, p.1), b.guess p.2.2.2.1, b.rows s p.2.2)

/-- Reply in gauge coordinates → solution data for the core. -/
def send (p : Pin P.D) (r : Reply P.D) : Out P.D :=
  (b.pushV s p.2.2.2.1 r.1, b.rows s.flip r.2.1, b.pushV s.flip r.2.1.2.1 r.2.2)

/-- Inverse reply coordinate change near a reference. -/
def receive (z : Pin P.D × Out P.D) : Reply P.D :=
  let c := b.readRows s.flip z.2.2.1
  (b.readV s z.1.2.2.2.1 z.2.1, c, b.readV s.flip c.2.1 z.2.2.2)

/-- The explicit straight reply. -/
def direct (p : Pin P.D) :=
  b.receive s (p, answer b.d.leg s (b.pack s p))

/-- Decoder for replies, taking a site mismatch (departure minus arrival
site readings). -/
def restore (g : Gr P.D.d) (p : Pin P.D × Delta P.D) :=
  b.receive s (p.1, b.extract s g (b.pack s p.1, p.2))

/-- Straight site mismatch with a given reply. -/
def mismatch (p : Pin P.D) (r : Reply P.D) :=
  gap b.d.leg s (b.pack s p, b.send s p r)

end

attribute [local irreducible] Y.scale Gr.act Gauge.encode Gauge.decode Moderate

private lemma scale_cont {D : Dim} :
    Continuous (fun k : Gain => Y.scale (κ := D.Ext) (d := D.d) k.1 k.2) := by
  exact continuous_clm_apply.mpr fun _ => continuous_iff_continuousAt.mpr fun _ =>
    (Y.cd_scale (n := 0) contDiffAt_fst contDiffAt_snd contDiffAt_const).continuousAt

namespace Batch

variable (h : Batch l b)
include h

lemma pushY (s) : Moderate l A (fun i => (b i).pushY s) := by
  refine OuterBound.moderate (OuterBound.of_lim ?_) h.above
  filter_upwards [(h.gainCompact s).fibers] with p ⟨k, _, d⟩
  exact ⟨_, (scale_cont (D := P.D)).continuousAt.tendsto.comp d⟩

lemma pullY (s) : Moderate l A (fun i => (b i).pullY s) := by
  refine OuterBound.moderate (OuterBound.of_lim ?_) h.above
  filter_upwards [(h.gainCompact s).fibers] with p ⟨k, hk, d⟩
  exact ⟨_, (scale_cont (D := P.D)).continuousAt.tendsto.comp
    ((d.fst_nhds.inv₀ hk.1.ne').prodMk_nhds (d.snd_nhds.inv₀ hk.2.ne'))⟩

end Batch

namespace Scene

variable (h : Scene l b g) (H : Env P)
include h H

local notation "G" => fun i => Gauge.center P.D.p (g i)

lemma patch (s) : Gauge.Patch l A (fun i => ((b i).q s).y) g :=
  ((H.layouts.fit.reindex (h.tendsto s)).scale (h.subscale s)).patch h.grBox

lemma rows_center (s) : ∀ᶠ i in l, (b i).rows s ((G) i) = (b i).rows0 s (g i) :=
  (h.patch H s).encode_center.mono fun i e => congrArg ((b i).pushY s) e

lemma rows_tracks (s) :
    Tracks 3 l A G (fun i => (b i).rows s) (fun i => (b i).rows0 s (g i)) :=
  ⟨(Tame.const (h.pushY s)).clm_apply ((h.patch H s).tame_encode 3),
    .of_eventuallyEq (h.rows_center H s)⟩

lemma read_rows (s) {u} (d : Adjacent l A u G) :
    ∀ᶠ i in l, (b i).readRows s ((b i).rows s (u i)) = u i := by
  simp only [readRows, rows, pull_push]
  exact (h.patch H s).decode_encode d.sub

lemma read_tracks (s) :
    Tracks 3 l A (fun i => (b i).rows0 s (g i)) (fun i => (b i).readRows s) G := by
  have row := h.rows_tracks H s
  have target := row.target.symm.moderate row.tame.moderate
  have pull : Tracks 3 l A (fun i => (b i).rows0 s (g i))
      (fun i y => (b i).pullY s y) (fun i => (g i).act ((b i).q s).y) :=
    ⟨(Tame.const (h.pullY s)).clm_apply (Tame.id target),
      .of_eventuallyEq (.of_forall fun i => (b i).pull_push s _)⟩
  exact pull.trans ⟨(h.patch H s).tame_decode 3, .of_eventuallyEq (h.patch H s).decode_center⟩

omit H

lemma sigma : ModUnit l A (fun i => (g i).2.1) :=
  (Gauge.room_box h.grBox).sigmaU

lemma tame_Q : Tame 3 l A g (fun _ => Gr.Q) := by
  refine .of_compact (s := Half.box _) (isCompact_closedBall ..) h.mem fun z _ => ?_
  exact ((analyticAt_cayleyRot z.1).fun_comp analyticAt_fst).contDiffAt

lemma tame_R : Tame 3 l A g (fun _ => Gr.R) :=
  .of_compact (s := Half.box _) (isCompact_closedBall ..) h.mem
    fun z _ => z.analyticAt_R.contDiffAt

include H

lemma tame_guess : Tame 3 l A g (fun i => (b i).guess) := by
  have t := (Tame.id (k := 3) h.moderate).snd
  have m : Moderate l A (fun i => (b i).d.time) :=
    ((H.layouts.time_unit.comp_tendsto h.query).modUnit h.above).moderate
  exact (t.snd.div (t.fst.pow 3) (by growth [h.sigma])).mul (.const m)

lemma velocity (s : Side) :
    Tracks 3 l A (fun i => (g i, ((b i).ticket s).1))
      (fun i p => (b i).pushV s p.1 p.2)
      (fun i => (b i).pushV s (g i) (((b i).ticket s).1)) := by
  have t := Tame.id (k := 3) (h.moderate.prod (h.ticket H s).fst)
  constructor
  · exact ((Tame.const (h.gainUnit s).moderate).mul t.fst.snd.fst).smul
      ((t.fst.trans h.tame_Q).clm_apply t.snd)
  · exact .refl

lemma read_velocity (s : Side) :
    Tracks 3 l A (fun i => (g i, (b i).pushV s (g i) (((b i).ticket s).1)))
      (fun i p => (b i).readV s p.1 p.2) (fun i => ((b i).ticket s).1) := by
  have t := Tame.id (k := 3) (h.moderate.prod (h.velocity H s).tame.moderate)
  constructor
  · exact (((Tame.const (h.gainUnit s).moderate).mul t.fst.snd.fst).inv
      (by growth [h.gainUnit s, h.sigma])).smul ((t.fst.trans h.tame_R).clm_apply t.snd)
  · exact .of_eventuallyEq (h.mem.mono fun i hi => read_push _ _ (Half.positive hi) _)

local notation "p₀" => fun i => pin0 (b i) (g i)
variable (s : Side)
local notation "r₀" => fun i => reply0 (b i) s (g i)
local notation "c₀" => fun i => core0 (b i) s (g i)
local notation "o₀" => fun i => out0 (b i) s (g i)

omit H in
lemma gauge_moderate : Moderate l A G :=
  (Moderate.const 0).prod (h.moderate.prod (.const 0))

lemma pin_moderate : Moderate l A p₀ :=
  (h.wind H).prod ((Moderate.const 0).prod h.gauge_moderate)

lemma reply_moderate : Moderate l A r₀ :=
  (h.ticket H s).fst.prod (h.gauge_moderate.prod (h.ticket H s.flip).fst)

attribute [local irreducible] rows readRows pushV readV guess ticket rows0

lemma pack_exact :
    ∀ᶠ i in l, (b i).pack s ((p₀) i) = (c₀) i := by
  filter_upwards [h.rows_center H s] with i e
  simp only [pack, pin0, core0, e]
  rfl

lemma pack_tracks : Tracks 3 l A p₀ (fun i => (b i).pack s) c₀ := by
  have x := Tracks.id (k := 3) (h.pin_moderate H)
  unfold core0
  exact (Tracks.const (.const (P.sep, P.κ))).prod ((x.snd.fst.prod x.fst).prod
    ((x.snd.snd.snd.fst.trans (h.tame_guess H).track).prod
      (x.snd.snd.trans (h.rows_tracks H s))))

lemma send_exact :
    ∀ᶠ i in l, (b i).send s ((p₀) i) ((r₀) i) = (o₀) i :=
  (h.rows_center H s.flip).mono fun _ e => by
    unfold out0
    exact Prod.ext rfl (Prod.ext e rfl)

lemma send_tracks : Tracks 3 l A (fun i => ((p₀) i, (r₀) i))
    (fun i z => (b i).send s z.1 z.2) o₀ := by
  have x := Tracks.id (k := 3) ((h.pin_moderate H).prod (h.reply_moderate H s))
  unfold out0
  exact ((x.fst.snd.snd.snd.fst.prod x.snd.fst).trans (h.velocity H s)).prod
    ((x.snd.snd.fst.trans (h.rows_tracks H s.flip)).prod
      ((x.snd.snd.fst.snd.fst.prod x.snd.snd.snd).trans (h.velocity H s.flip)))

lemma receive_tracks : Tracks 3 l A (fun i => ((p₀) i, (o₀) i))
    (fun i => (b i).receive s) r₀ := by
  have x := Tracks.id (k := 3) ((h.pin_moderate H).prod (h.refs H s).snd)
  unfold out0 at x ⊢
  have y := x.snd.snd.fst.trans (h.read_tracks H s.flip)
  exact ((x.fst.snd.snd.snd.fst.prod x.snd.fst).trans (h.read_velocity H s)).prod
    (y.prod ((y.snd.fst.prod x.snd.snd.snd).trans (h.read_velocity H s.flip)))

lemma receive_send {p r} (dp : Adjacent l A p p₀) (dr : Adjacent l A r r₀) :
    ∀ᶠ i in l, (b i).receive s (p i, (b i).send s (p i) (r i)) = r i := by
  have d₁ := dp.snd.snd
  have d₂ := dr.snd.fst
  filter_upwards [(h.patch H s).ready d₁.sub, (h.patch H s.flip).ready d₂.sub,
    h.read_rows H s.flip d₂] with i hc hc' eq
  simp only [receive, send, eq, read_push _ _ hc.2, read_push _ _ hc'.2]

lemma restore_tracks : Tracks 3 l A (fun i => ((p₀) i, 0))
    (fun i => (b i).restore s (g i)) r₀ := by
  have x := Tracks.id (k := 3) ((h.pin_moderate H).prod (.const (0 : Delta P.D)))
  exact (x.fst.prod (((x.fst.trans (h.pack_tracks H s)).prod x.snd).trans
    (h.extract_tracks H s))).trans (h.receive_tracks H s)

lemma restore_zero {p} (dp : Adjacent l A p p₀) :
    ∀ᶠ i in l, (b i).restore s (g i) (p i, 0) = (b i).direct s (p i) := by
  filter_upwards [h.extracted H s ((h.pack_tracks H s).adj dp)] with i e
  simp only [restore, direct, e]

lemma restore_mismatch {p r} (dp : Adjacent l A p p₀) (dr : Adjacent l A r r₀) :
    ∀ᶠ i in l, (b i).restore s (g i) (p i, (b i).mismatch s (p i) (r i)) = r i := by
  have dc := (h.pack_tracks H s).adj dp
  have do' := (h.send_tracks H s).adj (dp.prod dr)
  filter_upwards [h.recover H s (dc.prod do'), h.receive_send H s dp dr] with i e e'
  simp only [restore, mismatch, e, e']

lemma mismatch_zero :
    ∀ᶠ i in l, (b i).mismatch s ((p₀) i) ((r₀) i) = 0 := by
  filter_upwards [h.pack_exact H s, h.send_exact H s, h.good H s] with i ec eo hz
  rw [mismatch, ec, eo]
  exact hz.zero

lemma restore_exact :
    ∀ᶠ i in l, (b i).restore s (g i) ((p₀) i, 0) = (r₀) i := by
  filter_upwards [h.restore_mismatch H s .refl .refl, h.mismatch_zero H s] with i e e'
  rwa [e'] at e

lemma reply_bound {v} (hv : Tiny l A v) {p r} (dp : Within l A v p p₀)
    (dr : Adjacent l A r r₀)
    (de : ModLe l A (fun i => (b i).mismatch s (p i) (r i)) v) :
    Within l A v r r₀ :=
  (Within.of_eventuallyEq (h.restore_mismatch H s (dp.adj hv) dr)).symm.trans
    (((h.restore_tracks H s).tame.within (dp.prod (.zero de)) hv).trans
      (.of_eventuallyEq (h.restore_exact H s)))

end Scene

/-! ## Connecting with the half-flight predictions -/

section

variable (s : Side) {D : Dim} (e : Side → ℝ)

/-- Regroup the data for site prediction. -/
def given (ω : ℝ) (a : Base D) : Pin D := (ω, e .future, coords a)

/-- Half arguments on the given side. -/
def on (a : Base D) (x : Vars D) : Half.Args D := (e s, a, x.1)

/-- Half arguments on the opposite side. -/
def off (x : Vars D) : Half.Args D := (e s.flip, x.2)

/-- Difference, in departure-minus-arrival order. -/
def diff {E : Type} [Sub E] (x y : E) :=
  match s with
  | .future => x - y
  | .past => y - x

variable {b : P.Bridge}
attribute [local irreducible] Y.atCount Y.split

private lemma straight_fst (he : b.Consistent e) (u) (a : Base P.D) (t : Ticket P.D.d) :
    ((b.half s).straight u (e s, a, t)).1 =
    Y.atCount P.sep P.κ (e .future) (s.time u)
      (Y.split P.sep (b.q s).site (b.rows s (coords a)) 0
        (b.pushV s (coords a).2.1 t.1)) := by
  rw [← he s]
  unfold rows Gauge.encode
  rfl

lemma mismatch_eq (h : b.d.Exact) (he : b.Consistent e) (ω a x) :
    b.mismatch s (given e ω a) (reply x) =
    diff s ((b.half s).straight (ω / 2) (on s e a x)).1
      ((b.half s.flip).straight (ω / 2) (off s e x)).1 := by
  unfold on off
  rw [straight_fst _ _ he, show x.2 = (x.2.1, x.2.2) from rfl, straight_fst _ _ he]
  cases s <;>
    simp only [mismatch, gap, pack, send, given, Leg.middle, Leg.mismatch,
      h.src, h.dst, show ω / 2 - ω = -(ω / 2) by ring] <;> rfl

end

attribute [local irreducible] Half.straight

lemma Scene.agree_straight (h : Scene l b g) (H : Env P) (s) :
    ∀ᶠ i in l,
      ((b i).half s).straight (((b i).half s).refCount (g i)) (((b i).half s).ref (g i)) =
      ((b i).half s.flip).straight (((b i).half s.flip).refCount (g i))
        (((b i).half s.flip).ref (g i)) := by
  filter_upwards [h.mismatch_zero H s, h.agree H, h.query.eventually H.layouts.exact]
    with i hm he hd
  simp only [half_refCount]
  apply Prod.ext
  · have hz : (b i).Consistent (fun _ => 0) := fun _ => mul_zero _
    have e := (mismatch_eq s _ hd hz ((b i).wind (g i)) (Bridge.base P (g i))
      ((b i).start s (g i))).symm.trans hm
    cases s
    · exact sub_eq_zero.mp e
    · exact (sub_eq_zero.mp e).symm
  · unfold Half.straight
    cases s
    · exact he
    · exact he.symm

/-- Comparison in families: if we have a site mismatch on scale `v` in
tame order two, the reply is close (also in tame order two) to the direct one.
We allow also a perturbation of the given data `p` at this error scale. -/
lemma Scene.compare_direct (h : Scene l b g) (H : Env P) (s)
    {E : Type} [FastBox E] {x : α → E} {v}
    {p p' : α → E → Pin P.D} {r : α → E → Reply P.D}
    (hv : Tiny l A v)
    (hp : Tracks 2 l A x p (fun i => (b i).pin0 (g i)))
    (hp' : Tracks 2 l A x p' (fun i => (b i).pin0 (g i)))
    (hr : Tracks 2 l A x r (fun i => (b i).reply0 s (g i)))
    (dp : Shadows 2 l A x v p p')
    (de : Tame 2 l A x (fun i z => (b i).mismatch s (p i z) (r i z)) v) :
    Shadows 2 l A x v r (fun i z => (b i).direct s (p' i z)) := by
  have cmp := (dp.prod (Shadows.zero de)).map hv (hp'.prod (.const (.const 0)))
    (h.restore_tracks H s).tame
  have h' := h.reindex (micro_fst (x := x) (a := A))
  refine Shadows.trans ?_ (cmp.trans ?_)
  · exact (Shadows.of_eq (h'.restore_mismatch H s hp.adj_micro hr.adj_micro)).symm
  · exact Shadows.of_eq (h'.restore_zero H s hp'.adj_micro)

lemma Scene.direct_tracks (h : Scene l b g) (H : Env P) (s) :
    Tracks 3 l A (fun i => (b i).pin0 (g i)) (fun i => (b i).direct s)
      (fun i => (b i).reply0 s (g i)) := by
  unfold direct
  exact ((Tracks.id (h.pin_moderate H)).prod
    ((h.pack_tracks H s).trans (h.answer_tracks H s))).trans (h.receive_tracks H s)

lemma Scene.direct_exact (h : Scene l b g) (H : Env P) (s) :
    ∀ᶠ i in l, (b i).direct s ((b i).pin0 (g i)) = (b i).reply0 s (g i) := by
  filter_upwards [h.restore_zero H s .refl, h.restore_exact H s] with i he hm
  exact he.symm.trans hm

/-! ## Two readings of the direct reply -/

section
variable (b : P.Bridge) (s : Side) (c : Seat P.D.p P.D.d)

def repPin (ω : ℝ) : Pin P.D :=
  given (b.repEnergy c) ω (b.repBase s c)

attribute [local irreducible] Leg.duration Leg.splitV makeY readGr readXi Leg.transfer

lemma star_eq (ω) :
    b.star s c ω = (b.gain s).2⁻¹ • (answer b.d.leg s (b.pack s (b.repPin s c ω))).1 := by
  cases s <;> unfold answer pack rows Gauge.encode <;> rfl

lemma rep_Q : c.rep.gr.Q = 1 := cayleyRot_zero

lemma rep_R : c.rep.gr.R = 1 := by
  simp [Gr.R_eq, show c.rep.gr.rot = 0 from rfl]

lemma direct_star (ω) :
    (b.direct s (b.repPin s c ω)).1 = b.star s c ω := by
  have hr (v) : b.readV s c.rep.gr v = (b.gain s).2⁻¹ • v := by
    rw [readV, rep_R, show c.rep.gr.sigma = 1 from rfl, mul_one]
    rfl
  rw [star_eq, direct]
  exact hr _

lemma star_slope (ω) :
    ⟪axis _ 0, fderiv ℝ (b.star s c) ω 1⟫ =
      slope b.d.leg s ((b.gain s).2⁻¹, b.pack s (b.repPin s c ω)) := by
  have he : b.star s c = sweep b.d.leg s ((b.gain s).2⁻¹, b.pack s (b.repPin s c ω)) :=
    funext (b.star_eq s c)
  rw [he]; rfl

lemma direct_cross (x : Gr P.D.d × Shape P.D.p P.D.d) (ω : ℝ) :
    (b.direct .future (ω, 0, 0, x)).2.1.2 = b.d.cross (x, ω) := by
  have he : b.rows .future (0, x) = makeY b.d.y x.2 x.1 0 := by
    rw [rows, pushY, gain_future, Y.scale_same, one_smul, Gauge.encode]
    rfl
  simp only [direct, receive, pack, he, readRows, pullY, Side.flip, gain_past, Query.cross,
    Leg.step_apply]
  unfold Gauge.decode answer
  rfl

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge
