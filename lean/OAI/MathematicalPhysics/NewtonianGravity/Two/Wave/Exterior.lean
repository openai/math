module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.WaveSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.PeelNormal
import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.DollardGauge
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
open Osc ReturnMap
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastCoord FastExterior

set_option maxSynthPendingDepth 3

-- Treat several substantial formulas through their API; avoid unfolding
-- them when comparing by definitional equality during elaboration.
attribute [local irreducible] Osc.rays Kepler.osc Kepler.Point.dilate RegSys.join
attribute [local irreducible] Radial.solve Core.K rootNear
attribute [local irreducible] lift cycle

/-! ### Embedding label data -/

lemma shuffle {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
    (ω : Bil E) (σ : Bil F) (τ : Bil G) (x : E × F × G) :
    Canon (prodForm ω (prodForm σ τ)) (prodForm τ (prodForm ω σ))
      (fun y => (y.2.2, y.1, y.2.1)) x := by
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := h.snd.snd.prodMk (h.fst.prodMk h.snd.fst)
  refine ⟨hd.differentiableAt, ?_⟩
  change HasFDerivAt (fun y => (y.2.2, y.1, y.2.1)) _ x at hd
  rw [hd.fderiv]
  intro u v
  exact (add_comm _ _).trans (add_assoc ..)

namespace Input

/-- Use label as limiting state, with zero limiting clock variable. -/
def embed (d : Input) : State :=
  (d.m, ((d.L, d.β), d.z), 0, -d.h)

lemma nc_embed {d} : NCAt embed d := by
  have hi := NCAt.id (x := d)
  have hp := hi.oscSnd.oscSnd
  have he := hp.oscSnd.oscSnd.oscPair (hp.oscFst.oscPair hp.oscSnd.oscFst)
  exact hi.oscFst.oscPair (he.oscPair (NCAt.zero.oscPair hi.oscSnd.oscFst.neg))

lemma fiber (s : Split) (d : Input) :
    Canon fullPortForm (cycle s).form (fun a => (embed (d.m, d.h, a)).2) d.2.2 := by
  simp only [cycle, Peel.extForm, Peel.stateForm, Osc.form, fullPortForm, portForm]
  have h := shuffle (centerForm 3) (centerForm 3) (canon ℝ) d.2.2
  exact h.post (Canon.append_const (ω := canon ℝ) _ (0, -d.h) _)

lemma fiber_limit (d : Input) :
    Tendsto (fun a => embed (d.m, d.h, a)) (𝓝 d.2.2) (𝓝 d.embed) :=
  have h : Tendsto (fun a => (d.m, d.h, a)) (𝓝 d.2.2) (𝓝 d) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  nc_embed.continuousAt.tendsto.comp h

lemma energy (d : Input) : -d.embed.b = d.h := neg_neg _

lemma speed_eq (s) (d : Input) : speed s d.m d.h d.L = d.embed.w s := by
  change √((s.k d.m / d.L) ^ 2 + 2 * d.h) =
    √(-2 * (-(s.k d.m) ^ 2 / (2 * d.L ^ 2) + -d.h))
  congr 1
  rw [div_pow]
  est

end Input

/-! ### Endpoint calculations -/

namespace Solver

variable {s : Split} (S : Solver s)

/-- Ordinary apocenter reading at cycle n. -/
def endpoint (n : ℕ) (x : State) := (S.mark n x).state s x.m
def clock (n : ℕ) (x : State) := (S.mark n x).clock s x.m

/-- A usable cycle cut for x: can run the raw cycle, and have the needed
regularity, form preservation and transversality. -/
structure Cut (n : ℕ) (x : State) : Prop where
  nearby : ∀ᶠ y in 𝓝 x, S.Valid n y ∧ S.start n y = S.B n y
  nc : NCAt (S.B n) x
  canon : Canon (cycle s).form (cycle s).form (fiber (S.B n) x.m) x.2
  phase : 0 < deriv (fun b => radius s n 0 (S.B n (x.setβ b))) x.β

/-- Cut plus symmetry laws; a is the yaw argument to check. -/
structure Symmetric (n : ℕ) (a : ℝ) (x : State) : Prop where
  cut : S.Cut n x
  mer : S.endpoint n (x.mapZ meridian) = mapPt (flipAxis 3 1) (S.endpoint n x)
  eqr : S.endpoint n (x.mapZ equator) = mapPt (flipAxis 3 2) (S.endpoint n x)
  yaw_eq : S.endpoint n (x.mapZ (yaw a)) = mapPt (azimuth 3 a) (S.endpoint n x)

variable {S} {n : ℕ} {x : State}

namespace Valid

variable (h : S.Valid n x)
include h

lemma good : Raw.Good s x.m (S.mark n x) := h.shell.good

lemma ordinary : 0 < ((S.mark n x).binary s x.m).radius :=
  h.good.radius_pos_apse S.cos_mark

lemma ord : s.ord x.m (S.endpoint n x) = (S.mark n x).decode s x.m :=
  h.good.ord_state h.ordinary

lemma apo : s.IsApo x.m (S.endpoint n x) :=
  h.good.apo h.shell.constraint S.cos_mark

lemma shell_energy : s.H x.m (S.endpoint n x) = -x.b :=
  ((h.good.energy_iff h.ordinary).mpr h.shell.constraint).trans h.shell.energy

lemma outer_radius : ‖(S.endpoint n x).1.1‖ = radius s n 0 (S.start n x) := by
  have he : ‖(S.endpoint n x).1.1‖ = (S.mark n x).r :=
    congrArg Prod.fst (h.good.apse_outer S.cos_mark)
  rw [he, mark, lift]

end Valid

namespace Cut

variable (h : S.Cut n x)
include h

lemma valid : S.Valid n x := h.nearby.self_of_nhds.1

lemma nc_mark : NCAt (S.mark n) x :=
  (NCAt.zero.oscPair (State.nc_m.oscPair h.nc.oscSnd)).oscPost h.valid.here.nc_lift

lemma nc_endpoint : NCAt (S.endpoint n) x :=
  (State.nc_m.oscPair h.nc_mark).oscPost (h.valid.good.nc_state h.valid.ordinary)

lemma nc_clock : NCAt (S.clock n) x :=
  (State.nc_m.oscPair h.nc_mark).oscPost h.valid.good.nc_clock

lemma transverse : 0 < deriv (fun b => ‖(S.endpoint n (x.setβ b)).1.1‖) x.β := by
  have he : (fun b => ‖(S.endpoint n (x.setβ b)).1.1‖) =ᶠ[𝓝 x.β]
      (fun b => radius s n 0 (S.B n (x.setβ b))) :=
    (x.setβ_deriv.continuousAt.eventually h.nearby).mono fun _ hb =>
      hb.1.outer_radius.trans (congrArg _ hb.2)
  rw [he.deriv_eq]
  exact h.phase

lemma canon_mark :
    Canon (cycle s).form Raw.form (fun y => S.mark n (x.m, y)) x.2 :=
  h.canon.post h.valid.here.gauge.canon

end Cut

/-- Section form at fixed masses and energy, via extended-phase
canonicity. No need to hold physical time constant. -/
lemma Cut.section_canon {d : Input} (h : S.Cut n d.embed) :
    Canon fullPortForm (Triple.form 3)
      (fun a => S.endpoint n (Input.embed (d.m, d.h, a))) d.2.2 := by
  have he := ((d.fiber s).post h.canon_mark).post (h.valid.good.state_canon h.valid.ordinary)
  refine he.discard (b := -d.h) ?_
  exact (d.fiber_limit.eventually h.nearby).mono fun _ ha =>
    without_expected_type neg_injective ha.1.shell.energy

lemma endpoint_map {R : V 3 →L[ℝ] V 3} {f : Z → Z} (hf : ∀ z, Acts R f z)
    (he : S.B n (x.mapZ f) = State.mapZ f (S.B n x)) :
    S.endpoint n (x.mapZ f) = mapPt R (S.endpoint n x) := by
  have hs : S.start n (x.mapZ f) = State.mapZ f (S.start n x) :=
    Prod.ext rfl (without_expected_type congrArg Prod.snd he)
  rw [endpoint, mark, hs, lift_map _ _ _ _ (hf _)]
  exact (S.mark n x).state_map s x.m (hf _)

variable (S)

lemma cut_late (hx : x.Valid s) : ∀ᶠ p in late x, S.Cut p.1 p.2 := by
  filter_upwards [late_around ((hx.live S).and (hx.late_start_eq S)),
    (hx.laws S).laws, hx.B_canon S,
    (hx.phase_derivative S).eventually (lt_mem_nhds (div_pos hx.speed hx.freq))]
    with p hn hl hc hp
  exact ⟨hn, hl.nc_B, hc, hp⟩

lemma symmetric_late (hx : x.Valid s) (hz : x.z = 0) :
    ∀ᶠ p in late ((0 : ℝ), x), S.Symmetric p.1 p.2.1 p.2.2 := by
  have ht := late_map (late_nhds ((0 : ℝ), x)).snd_nhds
  filter_upwards [ht.eventually (S.cut_late hx), ht.eventually (hx.B_reflect S hz),
    hx.B_yaw S] with p hc hr hy
  exact ⟨hc, endpoint_map acts_meridian hr.2.1, endpoint_map acts_equator hr.1,
    endpoint_map (fun z => acts_yaw z _) hy⟩

end Solver

/-! ### Common start cycle -/

/-- Start index, with yaw buffer. -/
structure Start where
  index : ℕ
  buffer : ℝ
  pos : 0 < buffer

namespace Start
variable {s : Split} (D : Start) (S : Solver s)

def grid : Grid where
  cut n d := S.endpoint (D.index + n) d.embed
  elapsed n d := S.clock (D.index + n) d.embed - S.clock D.index d.embed
  buffer := D.buffer
  buffer_pos := D.pos

structure Good (x : State) : Prop where
  valid : x.Valid s
  symm (n : ℕ) (a : ℝ) (ha : |a| < D.buffer) : S.Symmetric (D.index + n) a x

variable {D S}

/-- Common choice about any compact family of axial (z=0) limiting states. -/
lemma on_compact (S : Solver s) {K : Set State} (hk : IsCompact K)
    (hv : ∀ x ∈ K, State.Valid s x ∧ x.z = 0) :
    ∃ D : Start, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, D.Good S y := by
  have h : ∀ᶠ p in late (0 : ℝ) ×ˢ 𝓝ˢ K, S.Symmetric p.1.1 p.1.2 p.2 := by
    refine hk.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have ht : Tendsto (fun p => (p.1.1, p.1.2, p.2)) (late (0 : ℝ) ×ˢ 𝓝 x) (late (0, x)) :=
      tendsto_fst.fst.prodMk (tendsto_fst.snd.prodMk_nhds tendsto_snd)
    exact ht.eventually (S.symmetric_late (hv x hx).1 (hv x hx).2)
  obtain ⟨_, hl, _, hn, he⟩ := eventually_prod_iff.mp h
  obtain ⟨N, hN⟩ := eventually_late.mp hl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hN
  refine ⟨⟨N, ε, hε⟩, fun x hx => ?_⟩
  filter_upwards [(hv x hx).1.eventually, hn.filter_mono (nhds_le_nhdsSet hx)] with y hv hy
  refine ⟨hv, fun n a ha => ?_⟩
  have ha' : dist a 0 < ε := by rwa [Real.dist_eq, sub_zero]
  exact he (hb ha' (N + n) (Nat.le_add_right ..)) hy

namespace Good
section
variable {x : State} (h : D.Good S x)
include h

lemma symm_zero (n) : S.Symmetric (D.index + n) 0 x :=
  h.symm n 0 (by rw [abs_zero]; exact D.pos)

lemma cut (n) : S.Cut (D.index + n) x := (h.symm_zero n).cut

lemma chain : Raw.Chain s (x.shape s) period (fun n => S.arc (D.index + n) x) :=
  h.valid.chain S D.index (fun n => (h.cut n).valid)

end

variable {d : Input} (h : D.Good S d.embed)
include h

lemma pt (n) : (D.grid S).pt s n d = (S.arc (D.index + n) d.embed 0).decode s d.m := by
  rw [S.arc_zero]
  exact (h.cut n).valid.ord

lemma elapsed (n) : (D.grid S).elapsed n d = h.chain.time n 0 := by
  rw [Raw.Chain.time, S.arc_zero, S.arc_zero]
  rfl

lemma laws (n) : (D.grid S).Laws s n d where
  nc := Input.nc_embed.oscPost (h.cut n).nc_endpoint
  apo := (h.cut n).valid.apo
  energy := (h.cut n).valid.shell_energy.trans d.energy
  angular := by
    have he := h.chain.angular n
    rw [S.arc_zero] at he
    exact he
  preserves := (h.cut n).section_canon.preserves
  meridian := (h.symm_zero n).mer
  equator := (h.symm_zero n).eqr
  yaw _ ha := (h.symm n _ ha).yaw_eq
  transverse := (h.cut n).transverse
  nc_elapsed := Input.nc_embed.oscPost ((h.cut n).nc_clock.sub (h.cut 0).nc_clock)
  nonneg := by rw [h.elapsed]; exact h.chain.time_nonneg n
  pass := by
    rw [h.pt, h.pt, h.elapsed, ← d.energy]
    exact h.chain.pass n

/-- These cuts give a chain, the section sequence and all the grid laws. -/
lemma grid_good : (D.grid S).Good s d where
  mass := h.valid.mass
  action_pos := h.valid.j
  speed_pos := by rw [d.speed_eq]; exact h.valid.speed
  laws := h.laws
  elapsed := by simp only [h.elapsed]; exact h.chain.late_time
  escape := by
    rw [d.speed_eq, h.pt, ← d.energy]
    exact h.chain.escape
  remote := by
    rw [h.pt, ← d.energy]
    exact fun _ ht _ hp => h.chain.remote ht hp

lemma hit {n : ℕ} (hn : D.index < n) :
    ∃ t > 0, Pass d.m d.h ((D.grid S).pt s 0 d) ((S.mark n d.embed).decode s d.m) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  refine ⟨_, h.chain.time_pos (n := k) (by omega), ?_⟩
  rw [h.pt, ← S.arc_zero, ← d.energy]
  exact h.chain.pass k

end Good
end Start

/-! ### From cycle data to labels

We want to hit states obtained by lifting to the start of a cycle, given
the cycle state y there rather than the limiting state. Here with
axial data and looking for labels with axial ray data too. For y
on a sufficiently late cycle and close enough to the reference limiting
state, hit from the section by using limiting-data map A for the label;
adjust clock by translation. -/

lemma lift_shift (s) (n) (x : State) (t : ℝ) :
    lift s n 0 (x.setT (x.T + t)) = (lift s n 0 x).shift 0 t := by
  rw [Raw.shift, Int.cast_zero, mul_zero, add_zero]
  unfold lift Raw.t
  dsimp only
  rw [add_right_comm x.T _ t]
  rfl

section Reach

variable {s : Split} {x : State} {S : Solver s} {D : Start}

/-- Coverage requirement here, with a prescribed action window. -/
def Reached (D : Start) (S : Solver s) (l : Set ℝ) (n : ℕ) (y : State) : Prop :=
  y.z = 0 → ∃ L ∈ l, ∃ a : ℝ, |a| ≤ period ∧ ∃ t > 0,
    Pass y.m (-y.b) ((D.grid S).pt s 0 (label y.m (-y.b) 0 L a))
      ((lift s n 0 y).decode s y.m) t

lemma reach (hz : x.z = 0) (hT : x.T = 0) (hβ : |x.β| < period)
    (h : ∀ᶠ y in 𝓝 x, D.Good S y) {l : Set ℝ} (hl : l ∈ 𝓝 x.j) :
    ∀ᶠ p in late x, Reached D S l p.1 p.2 := by
  have hx := h.self_of_nhds.valid
  -- By local inversion it suffices to hit data B n z given limiting state z.
  suffices ∀ᶠ p in late x, Reached D S l p.1 (S.B p.1 p.2) by
    filter_upwards [(late_map (hx.laws S).limit_A).eventually this, (hx.laws S).laws]
      with p hp he
    exact he.BA ▸ hp
  have h0 : Tendsto (fun z => -(State.T z)) (𝓝 x) (𝓝 0) := by
    have ht := (State.nc_T (x := x)).continuousAt.tendsto.neg
    rwa [hT, neg_zero] at ht
  have ht₀ : Tendsto (State.setT 0) (𝓝 x) (𝓝 x) := by
    rw [← hT]
    exact (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_const.prodMk continuous_snd.snd.snd))).tendsto _
  have ht := late_nhds x
  filter_upwards [(late_top x).eventually (eventually_gt_atTop D.index),
    hx.B_m S, hx.B_b S, hx.B_reflect S hz,
    (late_map ((h0.comp ht).prodMk_nhds ht)).eventually (hx.B_shift S),
    (ht₀.comp ht).eventually h, (State.nc_j.continuousAt.tendsto.comp ht) hl,
    (State.nc_β.continuousAt.tendsto.comp ht).abs.eventually (gt_mem_nhds hβ)]
  rintro ⟨n, z⟩ hn hm hb hr hs hg hj ha hy
  refine ⟨z.j, hj, z.β, ha.le, ?_⟩
  let y : State := S.B n z
  -- Label from z, resetting its clock.
  let d := label y.m (-y.b) 0 z.j z.β
  have hd : d.embed = z.setT 0 :=
    Prod.ext hm (Prod.ext (Prod.ext rfl (hr.2.2 hy).symm)
      (Prod.ext rfl ((neg_neg _).trans hb)))
  have hdg : D.Good S d.embed := hd.symm ▸ hg
  change S.B n (z.setT (z.T + -z.T)) = y.setT (y.T + -z.T) at hs
  rw [add_neg_cancel, ← hd] at hs
  have hst : S.start n d.embed = y.setT (y.T + -z.T) :=
    Prod.ext rfl (without_expected_type congrArg Prod.snd hs)
  have hh := hdg.hit hn
  rw [Solver.mark, hst, lift_shift, Raw.decode_shift] at hh
  exact hh

end Reach

/-! ## Lifting probes

To apply the preceding, tune speed to get an exact match of radial
momentum. Then read phase-plus-β at the probe radius; rounding to
the closest multiple of 2π gives the cycle index and a bounded β offset.
We check equalities in the regime of a converging offset: use the probe
lift in physical decoding and local uniqueness of the action solve.
Finally, compactness in the offset yields coverage. -/

lemma by_compact {X Y : Type} [TopologicalSpace Y] {F : Filter X} {P : X → Prop}
    {K : Set Y} (hk : IsCompact K) (f : X → Y) (hf : ∀ᶠ x in F, f x ∈ K)
    (h : ∀ y ∈ K, ∀ l ≤ F, Tendsto f l (𝓝 y) → ∀ᶠ x in l, P x) :
    ∀ᶠ x in F, P x :=
  mem_iff_ultrafilter.mpr fun g hg =>
    let ⟨y, hy, ht⟩ := hk.ultrafilter_le_nhds' (g.map f) (hg hf)
    h y hy g hg ht

lemma Q_infty {X : Type} {l : Filter X} {r k : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hr : Tendsto r l atTop) (hk : Tendsto k l (𝓝 a)) :
    Tendsto (fun x => Q (k x) (r x)) l atTop := by
  let f x := r x / k x
  have hf : Tendsto f l atTop := by
    simp only [f, div_eq_mul_inv]
    exact hr.atTop_mul_pos (inv_pos.mpr ha) (hk.inv₀ ha.ne')
  have ht : Tendsto (fun x => 1 - Real.log (f x) / f x) l (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf)
    rwa [sub_zero] at h
  refine (hr.atTop_mul_pos zero_lt_one ht).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with x hx
  dsimp only [f, Q]
  rw [div_div_eq_mul_div]
  est [hx]

/-- Parameters for locating probes. -/
structure Target (s : Split) where
  m : M
  b : ℝ
  w : ℝ
  mass : m.Pos
  speed : 0 < w
  bound : 0 < w ^ 2 + 2 * b

namespace Target

variable {s : Split} (e : Target s)

def filter := Probe.filter 3 s e.m (-e.b) e.w
def κ := s.kappa e.m

def action (w : ℝ) := (pole s).action e.m e.b w

/-- Axial Dollard states (speed parametrization). -/
def axial (w β : ℝ) : State := (e.m, ((e.action w, β), 0), 0, e.b)

def center (β : ℝ) := e.axial e.w β

lemma speed_axial {w : ℝ} (hw : 0 < w) (hb : 0 < w ^ 2 + 2 * e.b) (β) :
    (e.axial w β).w s = w := by
  have h := (Shape.axial_limit s e.mass hb).energy
  change (e.axial w β).e s = -e.b - w ^ 2 / 2 at h
  rw [State.w, h]
  convert Real.sqrt_sq hw.le using 2
  change -2 * (-e.b - w ^ 2 / 2 + e.b) = _
  est

lemma valid (β) : (e.center β).Valid s := by
  have hw := e.speed_axial e.speed e.bound β
  refine ⟨?_, hw.symm ▸ e.speed⟩
  rw [center, State.shape, hw]
  exact (Shape.axial_limit s e.mass e.bound).toValid

lemma continuous_center : Continuous e.center :=
  continuous_const.prodMk (((continuous_const.prodMk continuous_id).prodMk
    continuous_const).prodMk continuous_const)

-- Tune speed to match radial momentum at the probe.
def discr (v : Probe) := v.2.1 ^ 2 - (4 * e.κ) * v.1⁻¹
def tuned (v : Probe) := (v.2.1 + √(e.discr v)) / 2

def seed (v : Probe) := e.axial (e.tuned v) 0

/-- Phase-plus-β read at probe radius. -/
def read (v : Probe) :=
  Q ((e.seed v).ℓ s) v.1 * ((e.seed v).freq s / (e.seed v).w s)

def turns (v : Probe) := e.read v / period + 1 / 2
def index (v : Probe) := ⌊e.turns v⌋₊

def offset (v : Probe) := e.read v - phase (e.index v) 0

/-- Cycle data we want to realize. -/
def point (v : Probe) := e.axial (e.tuned v) (e.offset v)

lemma discr_limit : Tendsto e.discr e.filter (𝓝 (e.w ^ 2)) := by
  have hp : Tendsto (·.2.1) e.filter (𝓝 e.w) := Probing.tendsto_p
  have ht := (hp.pow 2).sub (Probing.tendsto_σ.const_mul (4 * e.κ))
  rwa [mul_zero, sub_zero] at ht

lemma tuned_limit : Tendsto e.tuned e.filter (𝓝 e.w) := by
  have h := (Probing.tendsto_p.add e.discr_limit.sqrt).div_const 2
  rwa [Real.sqrt_sq e.speed.le, add_self_div_two] at h

lemma axial_limit {l : Filter Probe} (hl : l ≤ e.filter) {β} {f}
    (hf : Tendsto f l (𝓝 β)) :
    Tendsto (fun v => e.axial (e.tuned v) (f v)) l (𝓝 (e.center β)) := by
  have ha : Tendsto (fun v => e.action (e.tuned v)) l (𝓝 (e.action e.w)) :=
    tendsto_const_nhds.div ((((e.tuned_limit.mono_left hl).pow 2).add_const _).sqrt)
      (Real.sqrt_pos.mpr e.bound).ne'
  exact tendsto_const_nhds.prodMk_nhds (((ha.prodMk_nhds hf).prodMk_nhds tendsto_const_nhds)
    |>.prodMk_nhds tendsto_const_nhds)

lemma seed_limit : Tendsto e.seed e.filter (𝓝 (e.center 0)) :=
  e.axial_limit le_rfl tendsto_const_nhds

lemma turns_limit : Tendsto e.turns e.filter atTop := by
  have h := e.valid 0
  have hq := Q_infty h.ℓ Probing.tendsto_r (h.nc_ℓ.continuousAt.tendsto.comp e.seed_limit)
  have hc := (h.nc_freq.div h.nc_w h.speed.ne').continuousAt.tendsto.comp e.seed_limit
  have hr : Tendsto e.read e.filter atTop :=
    hq.atTop_mul_pos (div_pos h.freq h.speed) hc
  unfold turns
  simp only [div_eq_mul_inv]
  exact (hr.atTop_mul_pos (inv_pos.mpr period_pos) tendsto_const_nhds).atTop_add tendsto_const_nhds

lemma index_limit : Tendsto e.index e.filter atTop :=
  tendsto_nat_floor_atTop.comp e.turns_limit

lemma offset_mem : ∀ᶠ v in e.filter, e.offset v ∈ Icc (-π) π := by
  filter_upwards [e.turns_limit.eventually (eventually_ge_atTop 0)] with v hv
  have ha : (e.index v : ℝ) ≤ e.read v / (2 * π) + 1 / 2 := Nat.floor_le hv
  have hb : e.read v / (2 * π) + 1 / 2 - 1 < (e.index v : ℝ) := Nat.sub_one_lt_floor _
  rw [offset, phase, period]
  constructor <;> est [Real.pi_pos, ha, hb]

lemma radial_fit (v) (h : (e.point v).Valid s) :
    Q ((e.point v).ℓ s) v.1 =
      (e.point v).w s * delay s (e.index v) 0 (e.point v) := by
  let x := e.point v
  have he : phase (e.index v) 0 + x.β =
      Q (x.ℓ s) v.1 * (x.freq s / x.w s) := add_sub_cancel ..
  rw [delay, he]
  est [h.freq, h.speed]

lemma large : ∀ᶠ v in e.filter, (e.point v).ℓ s < v.1 := by
  let c := (e.center 0).ℓ s + 1
  have h := (e.valid 0).nc_ℓ.continuousAt.tendsto.comp e.seed_limit
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one _)),
    Probing.tendsto_r.eventually (eventually_ge_atTop c)]
  exact fun _ => lt_of_lt_of_le

lemma velocity_fit : ∀ᶠ v in e.filter,
    (e.point v).w s + v.1⁻¹ * (e.κ / (e.point v).w s) = v.2.1 := by
  filter_upwards [e.tuned_limit.eventually (lt_mem_nhds e.speed),
    ((e.tuned_limit.pow 2).add_const _).eventually (lt_mem_nhds e.bound),
    e.discr_limit.eventually (lt_mem_nhds (pow_pos e.speed 2))]
    with v hw hb hd
  rw [point, e.speed_axial hw hb]
  have he : (e.tuned v) ^ 2 - v.2.1 * e.tuned v + v.1⁻¹ * e.κ = 0 := by
    unfold tuned
    have h := Real.sq_sqrt hd.le
    unfold discr at *
    est [h]
  est [hw, he]

variable {l : Filter Probe} (hl : l ≤ e.filter) {β : ℝ} (ht : Tendsto e.offset l (𝓝 β))
include hl ht

lemma approach :
    Tendsto (fun v => (e.index v, e.point v)) l (late (e.center β)) :=
  (e.index_limit.mono_left hl).prodMk (e.axial_limit hl ht)

/-- Exact decoding, on any approach with converging offset. -/
lemma decode :
    ∀ᶠ v in l, (lift s (e.index v) 0 (e.point v)).decode s e.m =
      s.ord e.m (Probe.pt 3 v) := by
  have hi := e.index_limit.mono_left hl
  have hp : Tendsto e.point l (𝓝 (e.center β)) := e.axial_limit hl ht
  have hv : Tendsto (fun v => visit (e.index v) 0 (e.point v))
      l (𝓝 (edge 0 (e.center β))) :=
    ((tendsto_small.comp hi).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds hp.fst_nhds)).prodMk_nhds hp.snd_nhds
  have hL : Tendsto (probeL s e.m e.b) l (𝓝 (e.center β).j) :=
    (Probing.tendsto_L e.bound).mono_left hl
  have hx := e.valid β
  filter_upwards [hi.eventually (eventually_gt_atTop 0), hv.eventually (hx.good 0).eventually,
    (hL.prodMk_nhds hv).eventually (hx.solves 0).unique, e.large.filter_mono hl,
    e.velocity_fit.filter_mono hl, (Probing.hits e.mass e.bound).filter_mono hl]
    with v hn hg hu hl hv hp
  let x := e.point v
  let n := e.index v
  let t := x.T + delay s n 0 x
  let y := probe s e.m e.b v (phase n 0) t
  have h : Here s n 0 x := ⟨hn, hg⟩
  have hr : radius s n 0 x = v.1 :=
    (Q_mono h.valid.ℓ).injOn h.large hl
      (h.relation.trans (e.radial_fit v h.valid).symm)
  have hm : (visit n 0 x).p s = v.2.1 := by
    rw [momentum, hr]
    exact hv
  have hc : Real.cos (phase n 0) = 1 :=
    (Real.cos_add_nat_mul_two_pi ..).trans Real.cos_zero
  obtain ⟨-, hk, hd⟩ := hp.2 (phase n 0) t hc
  have he : (visit n 0 x).L s = probeL s e.m e.b v := by
    apply hu
    change (Chart.temp s (_, visit n 0 x)).K s = 0
    rw [temp_eq, hr, hm]
    exact hk
  have he' : lift s n 0 x = y := by
    simp only [lift, hr, hm, he]
    rfl
  rw [he']
  exact hd

omit hl ht

variable {S : Solver s} {D : Start}

lemma cover
    (h : ∀ β, |β| ≤ 4 * π → ∀ᶠ x in 𝓝 (e.center β), D.Good S x)
    (l : Set ℝ) (hl : l ∈ 𝓝 (e.action e.w)) :
    ∀ᶠ v in e.filter,
      ∃ L ∈ l, ∃ a : ℝ, |a| ≤ 2 * π ∧ ∃ t > 0,
        Pass e.m (-e.b) ((D.grid S).pt s 0 (label e.m (-e.b) 0 L a))
          (s.ord e.m (Probe.pt 3 v)) t := by
  refine by_compact isCompact_Icc e.offset e.offset_mem fun β hβ l' hl' ht => ?_
  have hb : |β| < 2 * π := (abs_le.mpr hβ).trans_lt (by est [Real.pi_pos])
  have hr := reach (x := e.center β) rfl rfl hb (h β (by est [hb, Real.pi_pos])) hl
  filter_upwards [(e.approach hl' ht).eventually hr, e.decode hl' ht] with v hv hd
  rw [← hd]
  exact hv rfl

/-! ## Assembly -/

lemma sections (S : Solver s) :
    ∃ G : Grid, G.Valid s e.m (-e.b) e.w := by
  let K := e.center '' Icc (-(4 * π)) (4 * π)
  have hk : IsCompact K := isCompact_Icc.image e.continuous_center
  obtain ⟨D, h⟩ := Start.on_compact S hk
    (by rintro _ ⟨β, -, rfl⟩; exact ⟨e.valid β, rfl⟩)
  have hd := fun β hβ => h (e.center β) ⟨β, abs_le.mp hβ, rfl⟩
  refine ⟨D.grid S, ?_, ?_⟩
  · intro β hβ
    rw [mul_neg, sub_neg_eq_add]
    let d := label e.m (-e.b) 0 (e.action e.w) β
    have he : d.embed = e.center β :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (neg_neg _)))
    have ht : Tendsto Input.embed (𝓝 d) (𝓝 (e.center β)) :=
      he ▸ Input.nc_embed.continuousAt
    exact (ht.eventually (hd β hβ)).mono fun _ hx => hx.grid_good
  · rw [mul_neg, sub_neg_eq_add]
    exact e.cover hd

end Target

/-- Hyperbolic wave sections, including parallel evaluation. -/
public theorem spec : Spec := by
  intro s m h w hm hw he
  have hb : 0 < w ^ 2 + 2 * -h := by rwa [mul_neg]
  obtain ⟨S⟩ := exists_solution (cycle s).coeff
  have hg : ∃ G : Grid, G.Valid s m (- -h) w :=
    Target.sections ⟨m, -h, w, hm, hw, hb⟩ S
  rwa [neg_neg] at hg

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
