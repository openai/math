module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCabinCabin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.StabRegRelay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiQuotient
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiListen
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Cabin

open scoped Names

open_stabilization_methods

/-!
# Recognizing and loading in the linearized problem

This file contains the identification and verification arguments
for the use of the testing map (see `Cabin.Cabin`).

* Moving secants of configurations fit `Capture`; additional regularity
  of the displaced remainder and identification of the forcing yield
  genuine linear solutions (`Heard.eqn`, `Heard.wave`). Special
  case at bounded brightness: `Glint.song`.
* Readback of directional derivatives: `Ray`, `Recording`;
  estimate `Receipt` and window compactness control. From cube estimates,
  `Edges.receipt`.
* Comparison with a known solution: `Shot`, `Ray.produces`. This will
  give the converse, constructing directions that hit assets in the linearized
  target.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

/-!
# Recognizing a linear song

In the implicit solving problems (see Hc for verification of the
matching criterion; Hm for use in correction), recognize genuine linear
solutions from a differencing process. We can do this both for derivatives
and, as needed for persistence and locked settings, for moving secants
as the settings move to limit settings.

The recognition involves several calculations:
* Passing to the linearized slot and field equations.
* Passing to the linearized cusp subtraction.
* Keeping remainder regularity by closedness.

Thus, for example, a high-level remainder estimate on differences
can yield a periodic play at the limit, even though the *field* can
be rougher than this remainder.

-/

section
open scoped SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Branching.Stab.MR SmoothBranching.Stab.MR SmoothBranching.Stab.Codec
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

open Filter
open scoped Topology

abbrev Detail (θ : Turf) := ℝ → Cusp.Slots θ
abbrev grain (θ : Turf) (k : ℕ) : Gauge (Detail θ) := Gauge.ofNorm.cube k univ

def Ad (p : Page) : Prop := ∃ R, 0 < R ∧ Page.In R p
def InkTiny (θ : Turf) (p : Hy Page) : Prop :=
  ∃ R : ℝ, 0 < R ∧ p ≺₀g[Page.ink (θ.S ^ 4) R] 1

variable {θ : Turf}

/-- Approach of a single endpoint, including tape. -/
structure Approaching [Cusp.Engine] (t : Take θ) (x : Hy (Take θ)) : Prop where
  neighbor : Neighbor t x
  setup : Ha.Setup.Approx (2 * θ.S) t.setup x.setup
  freq : x.k⁻¹ - t.k⁻¹ ≺₀ 1
  tape : InkTiny θ (x.tape - t.tape)

structure Capture [Cusp.Engine] (t : Take θ) (x y : Hy (Take θ)) (d : Hy ℝ)
    (p : Page) (s : Song θ) : Prop where
  ref : t.Basic
  left : Approaching t x
  right : Approaching t y
  fixed : Ev (y.setup = x.setup ∧ y.k = x.k)
  pos : Ev (0 < d)
  low : (low θ).mem s.u
  canon : Canon s.u
  du : d⁻¹ • (y.u - x.u) - s.u ≺₀g[Cabin.low θ] 1
  detail : (grain θ 3).mem s.slots
  ds : d⁻¹ • (y.slots - x.slots) - s.slots ≺₀g[grain θ 2] 1
  dr : ‖d⁻¹ • (y.rates - x.rates) - s.rates‖ ≺₀ 1
  ad : Ad p
  tape : s.tape = fun _ => p
  dp : InkTiny θ (d⁻¹ • (y.tape - x.tape) - p)

/-- Body position and periodicity are specified through "Capture".
The last checks are for force and remainder.

Allow a displacement u in the remainder to handle reading off a stream
differential. For recognizing a Loop, u should be zero. -/
structure Heard [Cusp.Engine] (t : Take θ) (x y : Hy (Take θ)) (d : Hy ℝ)
    (p : Page) (s : Song θ) (u : Film) : Prop extends Capture t x y d p s where
  force (a : ℝ) {z : V 3} (hz : z ∈ Ha.ki) :
    Near (𝓝 (s.force a z)) (d⁻¹ • (y.F a z - x.F a z))
  shift : u.Class 1 univ
  rem : ∃ v : Hy Film, Near (𝓝 u) v ∧
    d⁻¹ • (y.rem - x.rem) - v ≲g[Ground.Wave θ.crown univ] 1

/-! ## Convergence helpers -/

theorem near_small {E : Type*} [SeminormedAddCommGroup E] {x : E} {y : Hy E} :
    Near (𝓝 x) y ↔ ‖y - x‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_eq_norm_sub]
  exact ⟨fun h => h.little, fun h => h.strict (.of_forall one_ne_zero)⟩

theorem near_nano {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {y : Hy E} :
    Near (𝓝 x) y ↔ y - x ≺₀g[Gauge.ofNorm] 1 :=
  near_small.trans (gbound_ofNorm_iff.trans Budget.little_base).symm

theorem near_iso {u : Hy Film} {v : Film} {k : ℕ}
    (h : u - v ≺₀g[Iso k univ] 1) : Near (𝓝 v) u := by
  refine near_pi.mpr fun t => near_pi.mpr fun x => near_nano.mpr (h.map ?_)
  exact .of_forall fun _ g => by
    simpa using Gauge.cube_apply g (x := tx t x) trivial

theorem near_low [RegAPI] {u : Hy Film} {v : Film}
    (valid : θ.Valid) (h : u - v ≺₀g[low θ] 1) : Near (𝓝 v) u :=
  near_iso (k := 0) (h.fit_iso (by turf_pay valid))

theorem near_grain {u : Hy (Detail θ)} {v : Detail θ} {k : ℕ}
    (h : u - v ≺₀g[grain θ k] 1) : Near (𝓝 v) u :=
  near_pi.mpr fun t => near_nano.mpr (h.cube_apply (x := t) (.of_forall trivial))

theorem Ad.wide {p : Page} (h : Ad p) : ∀ᶠ R in atTop, Page.In R p :=
  let ⟨_,pos,g⟩ := h
  eventually_atTop.mpr ⟨_, fun _ => g.mono pos⟩

theorem InkTiny.wide {p : Hy Page} (h : InkTiny θ p) :
    ∀ᶠ R in atTop, p ≺₀g[Page.ink (θ.S ^ 4) R] 1 :=
  let ⟨_,pos,g⟩ := h
  eventually_atTop.mpr ⟨_, fun _ le =>
    g.map (.of_forall fun _ hg => ⟨hg.1.mono pos le,hg.2⟩)⟩

theorem InkTiny.tape {p : Hy Page} (h : InkTiny θ p) (P : ℝ) :
    ∀ᶠ R in atTop, (fun _ : ℤ => p) ≺₀g[Cusp.tape θ P 0 R] 1 :=
  h.wide.mono fun _ g => g.map (.of_forall fun _ h =>
    (Cusp.tape_valid ..).mono (Cusp.tape_const h.1 le_rfl) h.2)

/-- Extend slope recognition at infinitesimal steps to positive steps,
when the input difference is infinitesimal. -/
private theorem vary_step
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Gauge E} {y : Hy E} {a : E} {d : Hy ℝ} {z : Hy F} {b : F}
    (v : p.Valid) (pos : Ev (0 < d)) (hy : y ≺₀g[p] 1)
    (h : d⁻¹ • y - a ≺₀g[p] 1)
    (det : ∀ (x : Hy E) {u}, x - u ≺₀g[p] 1 → Near (𝓝 u) x)
    (test : ∀ t : Hy ℝ, Ev (0 < t) → t ≺₀ 1 → t⁻¹ • y - a ≺₀g[p] 1 →
      Near (𝓝 b) (t⁻¹ • z)) :
    Near (𝓝 b) (d⁻¹ • z) := by
  by_cases sm : d ≺₀ 1
  · exact test d pos sm h
  have zero := v.evValid.smul
    (show d⁻¹ ≲[Budget.base] 1 by ugrow [sm]) hy
  simp only [one_mul] at zero
  obtain rfl := (det _ h).unique (det _ (u := 0) (by simpa using zero))
  obtain ⟨r,g,k⟩ := hy
  obtain ⟨m,km,mp,mr⟩ := k.out
  let e : Hy ℝ := Real.sqrt m
  let f : Hy ℝ := Real.sqrt e
  have ep : Ev (0 < e) := mp.mono Real.sqrt_pos.mpr
  have get (t : Hy ℝ) (ht : Ev (0 < t)) (l : m ≺₀ t) (u : t ≺₀ 1) :
      Near (𝓝 b) (t⁻¹ • z) := by
    apply test t ht u
    simp only [sub_zero]
    exact (v.evValid.smul (a := t⁻¹) .rfl
      (GBound.of_ball (b := Budget.base) g)).trans_rel (by ugrow [mr,l])
  have ne := get e ep (by unfold e; ugrow [km,mp]) (by unfold e; ugrow [km])
  have nf := get f (ep.mono Real.sqrt_pos.mpr) (by unfold f e; ugrow [km,mp])
    (by unfold f e; ugrow [km])
  have slow (t : Hy ℝ) (l : e ≺₀ t) : Near (𝓝 0) (t⁻¹ • z) := by
    have r : Near (𝓝 0) (t⁻¹ * e) :=
      near_small.mpr (by simp only [Real.norm_eq_abs]; ugrow [l])
    have s := r.tendsto.smul ne.tendsto
    rw [zero_smul] at s
    exact s.congr' (ep.mono fun g => by rw [mul_smul, smul_inv_smul₀ g.ne'])
  rw [nf.unique (slow f (by unfold f e; ugrow [mp,km]))]
  exact slow d (by unfold e; ugrow [km,sm])

/-! ## Motion of the cusp -/

section

open Branching.Cusp SmoothBranching.Cusp

variable [Engine] {t : Take θ} {x y : Hy (Take θ)} {d : Hy ℝ} {p : Page} {s : Song θ}

theorem raw (h : t.Basic) : Raw univ t.tip :=
  ⟨h.reg.base,h.slots.of_le (by turf_pay h.valid)⟩

namespace Approaching

variable (a : Approaching t x)
include a

theorem basic : Ev x.Basic := a.neighbor.basic

theorem law : Ev (x.tip.Law univ) := a.basic.mono fun g => g.law

theorem raw : Ev (Raw univ x.tip) := a.basic.mono fun g => Cabin.raw g

theorem period : Ev (x.P = t.P) := a.neighbor.fixed.mono fun g => g.1

theorem periodic : Ev (Function.Periodic x.u t.P) :=
  filter_all _i => (¡(a.period)) ▸ (¡(a.basic)).period

theorem periodic_slots : Ev (Function.Periodic x.slots t.P) :=
  filter_all _i => (¡(a.period)) ▸ (¡(a.basic)).period_slots

theorem hush [RegAPI] (h : θ.Valid) : Hush univ (x.tip - t.tip) where
  r := a.neighbor.rates
  s := (a.setup.of_le (by unfold buffer N; turf_pay h)).localS
  u := a.neighbor.low.fit_iso (by unfold buffer N; turf_pay h)
  q := a.neighbor.slots

end Approaching

namespace Capture

variable (c : Capture t x y d p s)
include c

theorem valid : θ.Valid := c.ref.valid

theorem slots : s.tip.QClass 2 univ :=
  let ⟨_,g⟩ := c.detail
  have cd := (Gauge.cube_ofNorm_iff.mp g).2.contDiffOn zero_lt_one zero_lt_one
    (Or.inl isOpen_univ) (by decide : 2 < 3)
  fun _ _ => (contDiffOn_univ.mp cd).contDiffAt

theorem spool : t.Spool s.tape := by
  obtain ⟨R,pos,h⟩ := c.ad
  refine ⟨R,pos,?_⟩
  rw [c.tape]
  exact ⟨_, tape_const h (by unfold Turf.gain; positivity)⟩

theorem tapeChord : ∃ R, 0 < R ∧
    TapeChord θ t.P 0 R (fun _ => t.tape) s.tape
      (fun _ => x.tape) (fun _ => y.tape) d := by
  rw [c.tape]
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop 0, Ad.wide c.ref.tape, c.ad.wide,
    c.left.tape.tape t.P, c.right.tape.tape t.P, c.dp.tape t.P] with R pos g h a b e
  exact ⟨pos, ⟨_,tape_const g le_rfl⟩, ⟨_,tape_const h le_rfl⟩,a,b,e⟩

variable [RegAPI]

theorem chord : Chord univ t.tip s.tip x.tip y.tip d where
  raw := raw c.ref
  vraw := ⟨⟨.zero,ws_class c.low (by unfold buffer N; turf_pay c.valid)⟩,c.slots⟩
  xraw := c.left.raw
  yraw := c.right.raw
  hush_x := c.left.hush c.valid
  hush_y := c.right.hush c.valid
  pos := c.pos
  hush := by
    refine ⟨c.dr, Iso_evValid.zero.congr ?_,
      c.du.fit_iso (by unfold buffer N; turf_pay c.valid), c.ds⟩
    filter_upwards [c.fixed] with _ g
    change 0 = d⁻¹ • (y.setup.localS - x.setup.localS) - 0
    rw [g.1, sub_self, smul_zero, sub_self]

theorem near_body : Near (𝓝 s.u) (d⁻¹ • (y.u - x.u)) :=
  near_low c.valid c.du

theorem shift (hf : Function.Periodic s.force t.P) :
    Song.shift t.P 1 s = s := by
  have u := relay_period c.near_body (P := t.P)
    (filter_all _i => fun _ =>
      congrArg (d⁻¹ • ·) ((¡(c.right.periodic)).sub (¡(c.left.periodic)) _))
  have q := relay_period (near_grain c.ds) (P := t.P)
    (filter_all _i => fun _ =>
      congrArg (d⁻¹ • ·) ((¡(c.right.periodic_slots)).sub (¡(c.left.periodic_slots)) _))
  apply Song.ext
  · rw [Song.drive_shift]
    apply Drive.ext
    · simpa only [Drive.force_shift,Int.cast_one,one_mul] using (funext hf)
    · rw [Drive.tape_shift, show s.drive.tape = _ from c.tape]
    · rfl
  rw [Song.body_shift]
  apply Body.ext
  · simpa only [Body.u_shift,Int.cast_one,one_mul] using (funext u)
  · simpa only [Body.slots_shift,Int.cast_one,one_mul] using (funext q)

theorem law [SecantAPI] : t.tip.DLaw s.tip univ :=
  SecantAPI.dlaw c.valid .univ c.ref.reg.toFine c.chord c.left.law c.right.law

theorem cusp [SecantAPI] :
    Near (𝓝 (t.dcusp s)) (d⁻¹ • (y.cusp - x.cusp)) := by
  obtain ⟨_,pos,h⟩ := c.tapeChord
  have g {a} := SecantAPI.play (t := a) c.valid .univ c.ref.pos pos (by norm_num)
    c.ref.reg.toWell c.chord h
  refine near_pi.mpr fun a => near_pi.mpr fun z =>
    Near.congr (near_small.mpr (g (mem_univ a) z).1) ?_
  filter_upwards [c.left.neighbor.fixed, c.right.neighbor.fixed] with _ hx hy
  rw [Take.cusp, Take.cusp, hx.1,hx.2.1,hy.1,hy.2.1]
  rfl

theorem near_rem [SecantAPI] : Near (𝓝 (t.drem s)) (d⁻¹ • (y.rem - x.rem)) :=
  (show Near (𝓝 (t.drem s)) (d⁻¹ • (y.u - x.u) - d⁻¹ • (y.cusp - x.cusp)) from
    c.near_body.tendsto.sub c.cusp.tendsto).congr
      (.of_forall (by intro; rw [← smul_sub, sub_sub_sub_comm]; rfl))

/-! ## Field equation -/

theorem linear [QuotientAPI] (a : ℝ) {z : V 3} (hz : z ∈ Ha.ki) :
    Near (𝓝 (t.dF s.u a z)) (d⁻¹ • (y.F a z - x.F a z)) := by
  refine vary_step WS_valid c.pos ?_ c.du (fun _ {_} g => near_low c.valid g) ?_
  · simpa only [sub_sub_sub_cancel_right] using
      WS_evValid.sub c.right.neighbor.low c.left.neighbor.low
  intro _ pos tiny du
  have sc : Ev (y.scene = x.scene ∧ y.damp = x.damp ∧ y.k = x.k) :=
    filter_all _i =>
      ⟨(¡(c.right.basic)).shrink.trans
          ((congrArg _ (¡(c.fixed)).1).trans (¡(c.left.basic)).shrink.symm),
        (¡(c.right.neighbor.fixed)).2.2.trans (¡(c.left.neighbor.fixed)).2.2.symm,
        (¡(c.fixed)).2⟩
  have gap : (100 : ℝ) + 2 ≤ θ.xlo ∧ 100 ≤ θ.xt := by turf_pay c.valid
  rw [← Nat.cast_ofNat] at gap
  exact near_small.mpr (QuotientAPI.secant_F (c.ref.toLive.of_le le_top)
    (filter_all _i => ((¡(c.left.basic)).toLive.of_le le_top).studio)
    (filter_all _i => (¡(c.left.basic)).shrink)
    (c.left.setup.of_le (by turf_pay c.valid))
    (filter_all _i => (¡(c.left.neighbor.fixed)).2.2) c.left.freq sc
    (filter_all _i => ⟨(¡(c.left.basic)).per,(¡(c.right.basic)).per⟩)
    pos tiny c.canon.1 (ws_iso c.low gap)
    (c.left.neighbor.low.fit_iso gap) (c.right.neighbor.low.fit_iso gap)
    (fun _ _ _ => (du.fit_iso gap).iso_mono (.of_forall <| by intro; exact subset_univ _)) a hz)

theorem calibration [IsoAPI] {r : Rack} (h : Licensed r t.u) :
    Near (𝓝 (t.dtune r s.u)) (d⁻¹ • (y.tune r - x.tune r)) := by
  have gap : ((102 : ℕ) : ℝ) + 2 ≤ θ.xlo ∧ 102 ≤ θ.xt := by turf_pay c.valid
  have cost : 100 + 2 ≤ 102 := le_rfl
  exact h.secant
    (IsoAPI.small_approach cost h.clean (c.left.neighbor.low.fit_iso gap))
    (IsoAPI.small_approach cost h.clean (c.right.neighbor.low.fit_iso gap))
    (IsoAPI.small_approach cost
      ((IsoAPI.clean cost (ws_iso c.low gap)).mono (subset_univ _)) (c.du.fit_iso gap))

end Capture
end

/-! ## Readback: remainder regularity -/

theorem mid_limit [RegAPI] {u : Film} {v : Hy Film} (ok : θ.Valid)
    (hu : u.Class 1 univ) (h : Near (𝓝 u) v) (g : v ≲g[Ground.Wave θ.crown univ] 1) :
    (Ground.Wave θ.mid univ).mem u := by
  obtain ⟨C,_,bound⟩ := waveOK.bound_one.mp g
  have a := WS_closed (E := Ten ℝ) (s := θ.mid) (by unfold Turf.mid; turf_pay ok) 1 univ C
  refine ⟨C, ws_wave (a.mem_of_tendsto h ?_) hu .univ ⟨le_rfl,le_rfl⟩⟩
  filter_upwards [bound] with _ g
  obtain ⟨cls,field,vel⟩ := Wave_iff.mp g
  exact (RegAPI.WS_dt_iff cls .univ).mpr
    ⟨WS_of_le field (by unfold Turf.mid; turf_pay ok) le_rfl,
      WS_of_le vel (by unfold Turf.mid; turf_pay ok) le_rfl⟩

namespace Heard

variable [Cusp.Engine] [QuotientAPI] [Cusp.SecantAPI] [RegAPI]
    {t : Take θ} {x y : Hy (Take θ)} {d : Hy ℝ} {p : Page} {s : Song θ} {u : Film}

theorem eqn (h : Heard t x y d p s u) : t.TuneOn true univ s :=
  ⟨ws_class h.low (by turf_pay h.valid), h.canon.1, h.canon.2, h.toCapture.slots,
    h.toCapture.law, fun a _ _ hz =>
      tendsto_nhds_unique (h.linear a hz) (h.force a hz)⟩

variable [Tracks] [LawAPI]

theorem wave (h : Heard t x y d p s u) :
    (Ground.Wave θ.mid univ).mem (t.drem s - u) :=
  let ⟨_,g,r⟩ := h.rem
  mid_limit h.valid ((LawAPI.drem_class h.ref h.eqn h.spool).sub h.shift)
    (h.near_rem.tendsto.sub g.tendsto) r

theorem loop (h : Heard t x y d p s 0) (hf : s.force = 0) (hr : s.rates = 0) :
    t.Loop p s := by
  have g := h.wave
  rw [sub_zero] at g
  obtain ⟨_,g⟩ := g
  exact ⟨Drive.ext hf h.tape hr, h.toCapture.shift (by rw [hf]; exact fun _ => rfl),
    h.eqn.flow h.ref .univ,
    (h.eqn.slice_mem h.ref h.spool .univ trivial).mpr ⟨_,g.pair 0 trivial⟩⟩

end Heard

/-! ## Some applications -/

namespace Capture

def marking (θ : Turf) : Cusp.Slots θ →L[ℝ] Frame.Rates :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => s.frame.norms
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable [Cusp.Engine] {t : Take θ} {x y : Hy (Take θ)} {d : Hy ℝ} {p : Page} {s : Song θ}

theorem registration (c : Capture t x y d p s) :
    Near (𝓝 (s.tip.frame 0).norms) (d⁻¹ • (y.norms - x.norms)) :=
  let g := (marking θ).continuous.tendsto _ |>.comp (near_pi.mp (near_grain c.ds) 0)
  g.congr' (.of_forall (by
    intro
    change marking θ (d⁻¹ • (y.slots 0 - x.slots 0)) = _
    rw [map_smul, map_sub]; rfl))

theorem heard_on (c : Capture t x y d p s) (hf : s.force = 0)
    (left : Ev x.On) (right : Ev y.On)
    (rem : d⁻¹ • (y.rem - x.rem) ≲g[Ground.Wave θ.crown univ] 1) :
    Heard t x y d p s 0 where
  toCapture := c
  force a _ hz := by
    rw [hf]
    refine (Near.const 0).congr ?_
    filter_upwards [left,right] with _ h g
    rw [h.zero a hz,g.zero a hz,sub_self,smul_zero]
  shift := .zero
  rem := ⟨0,Near.const 0, by simpa only [sub_zero]⟩

end Capture

theorem Approaching.self [Cusp.Engine] {t : Take θ} (h : t.Basic) :
    Approaching t t where
  neighbor := .self h
  setup := .refl
  freq := Budget.little_base.mp (.inl (.of_forall (sub_self _)))
  tape := by
    simp only [sub_self]
    exact ⟨1, zero_lt_one, inkOK.zero⟩

theorem Approaching.simple [Cusp.Engine] {t : Take θ} {x : Hy (Take θ)}
    (b : Ev x.Basic)
    (fixed : Ev (x.P = t.P ∧ x.cut = t.cut ∧ x.damp = t.damp))
    (setup : Ev (x.setup = t.setup)) (freq : Ev (x.k = t.k))
    (u : x.u - t.u ≺₀g[low θ] 1)
    (sq : x.slots - t.slots ≺₀g[grain θ 2] 1)
    (r : ‖x.rates - t.rates‖ ≺₀ 1)
    (tp : InkTiny θ (x.tape - t.tape)) :
    Approaching t x := by
  have a0 : Ha.Setup.Approx (2 * θ.S) t.setup t.setup := .refl
  have a : Ha.Setup.Approx (2 * θ.S) t.setup x.setup := by
    refine ⟨?_, a0.wires.congr ?_, fun e he => ?_⟩
    · filter_upwards [a0.keys, setup] with _ h g
      rwa [g]
    · filter_upwards [setup] with _ g
      rw [g]
    · filter_upwards [a0.upper _ he, setup] with _ h g
      rwa [g]
  exact ⟨⟨b,fixed,a.keys,a.wires,u,sq,r⟩,a,
    Budget.little_base.mp (.inl (freq.mono fun h => sub_eq_zero.mpr (congrArg Inv.inv h))),tp⟩

/-- Closedness at high, periodic, regularity also gives canonicity;
chase this through the codec to avoid a separate stencil argument. -/
theorem canonical_limit [Radio] [FocusAPI] [RegAPI] {P : ℝ} {v : Hy Film} {u : Film}
    (valid : θ.Valid) (pos : 0 < P)
    (high : v ≲g[rich θ] 1) (canon : Ev (Canon v))
    (per : Ev (Function.Periodic v P)) (near : Near (𝓝 u) v) :
    Canon u ∧ (low θ).mem u ∧ v - u ≺₀g[low θ] 1 := by
  let a : Focus θ := ⟨θ.xlo,P⟩
  have h : a.Facts := FocusAPI.facts ⟨valid,.inl rfl,pos⟩
  obtain ⟨C,_,b⟩ := WS_evValid.bound_one.mp high
  have w : Ev (a.window (a.write v) C) :=
    filter_all _i => h.window_write (¡per) (¡b) (¡canon)
  obtain ⟨x,_,small⟩ := near_of_isCompact (h.compact C) w
  obtain ⟨M,g⟩ := h.bounds
  have lim : v - a.read x ≺₀g[low θ] 1 := by
    apply (near_nano.mp small).map_constant M
    filter_upwards [per,b,canon] with _ h₁ h₂ h₃ r hr
    have fee := WS_valid.mono (g.read (a.write v - x))
      (mul_le_mul_of_nonneg_left hr g.pos.le)
    rwa [map_sub,h.read_write h₁ ⟨_,h₂⟩ h₃] at fee
  have e := tendsto_nhds_unique near (near_low valid lim)
  rw [e]
  exact ⟨h.canon x,⟨_,g.read x⟩,lim⟩

/-! ## Extracting a song at bounded brightness -/

variable [Cusp.Engine] [RegAPI] {t : Take θ} {x y : Hy (Take θ)}

omit [Cusp.Engine] [RegAPI] in
theorem short_ink {p : Hy Page} {R : ℝ}
    (ok : θ.Valid) (pos : 0 < R) (h : p ≺₀g[Page.ink (Page.cost θ) R] 1) :
    InkTiny θ p :=
  ⟨R,pos,h.map (.of_forall fun _ g => ⟨g.1,
    (Weyl.size_mono (show θ.S ^ 4 ≤ Page.cost θ by unfold Page.cost; turf_pay ok) p).trans g.2⟩)⟩

theorem approach_near (h : t.Basic) (g : Ev x.On) (n : t.Near x) :
    Approaching t x where
  neighbor := {
    basic := g.mono fun g => g.toBasic
    fixed := n.period.and (n.cut.and n.damp)
    keys := n.setup.keys
    wires := n.setup.wires
    low :=
      have l : x.u - t.u ≺₀g[Iso (θ.S - 100) univ] 1 :=
        n.image.map (.of_forall fun _ g => g.1)
      l.fit_ws (g.mono fun g t a => (g.per t a).sub (h.per t a)) (by turf_pay h.valid)
    slots := n.image.map (.of_forall fun _ g => Gauge.cube_of_le g.2.1 (by turf_pay h.valid))
    rates := n.rates }
  setup := n.setup
  freq := n.freq
  tape := let ⟨_,pos,h₁⟩ := n.tape; short_ink h.valid pos h₁

/-- Secant of solutions at fixed settings and rate between each pair. -/
structure Glint (t : Take θ) (x y : Hy (Take θ)) (d : Hy ℝ) (p : Page) : Prop where
  basic : t.Basic
  left : Ev x.On
  right : Ev y.On
  a : Approaching t x
  b : Approaching t y
  fixed : Ev (y.setup = x.setup ∧ y.k = x.k)
  rates : Ev (y.rates = x.rates)
  pos : Ev (0 < d)
  ad : Ad p
  tape : InkTiny θ (d⁻¹ • (y.tape - x.tape) - p)
  bright : d⁻¹ • (y.image - x.image) ≲g[Take.brightness θ] 1

variable [Tracks] [LawAPI] [QuotientAPI] [Cusp.SecantAPI] [Radio] [FocusAPI]

theorem Glint.song {d : Hy ℝ} {p : Page} (g : Glint t x y d p) :
    ∃ s, Capture t x y d p s ∧ t.Loop p s ∧
      d⁻¹ • (y.u - x.u) - s.u ≺₀g[Iso θ.sound univ] 1 := by
  have ok := g.basic.valid
  let v : Hy Film := d⁻¹ • (y.u - x.u)
  let r : Hy (Detail θ) := d⁻¹ • (y.slots - x.slots)
  have iso : v ≲g[Iso (θ.S - 100) univ] 1 :=
    g.bright.map (.of_forall fun _ g => g.1)
  have slot : r ≲g[grain θ 3] 1 :=
    g.bright.map (.of_forall fun _ g => Gauge.cube_of_le g.2.1 (by turf_pay ok))
  have time : Ev (Function.Periodic v t.P) :=
    filter_all _i => fun _ => congrArg (d⁻¹ • ·) ((¡(g.b.periodic)).sub (¡(g.a.periodic)) _)
  have turns : Ev (Function.Periodic r t.P) :=
    filter_all _i => fun _ =>
      congrArg (d⁻¹ • ·) ((¡(g.b.periodic_slots)).sub (¡(g.a.periodic_slots)) _)
  have ca : Ev (Canon v) := by
    filter_upwards [g.left,g.right] with _ a b
    have k : (1 : ℕ) ≤ θ.xt / 10 := by turf_pay ok
    have a' := a.smooth.of_le k
    have b' := b.smooth.of_le k
    exact (b.canon.sub_class a.canon b' a').smul_class (b'.sub a') _
  have per := ca.mono fun c => c.1
  obtain ⟨u,n,_⟩ := iso.relay_field
  obtain ⟨slots,h,m⟩ := slot.relay_limit
  obtain ⟨c,l,a⟩ := canonical_limit ok g.basic.pos
    (iso.fit_ws per (by turf_pay ok)) ca time n
  let s := Song.mk (.mk 0 (fun _ => p) 0) (.mk u slots)
  have capture : Capture t x y d p s :=
    ⟨g.basic,g.a,g.b,g.fixed,g.pos,l,c,a,m,
      slot.relay_periodic h (by decide) g.basic.pos turns,
      by
        change ‖d⁻¹ • (y.rates - x.rates) - 0‖ ≺₀ 1
        exact Budget.little_base.mp (.inl (g.rates.mono fun h => by simp [h])),
      g.ad,rfl,g.tape⟩
  have heard := capture.heard_on rfl g.left g.right
    (g.bright.map (.of_forall fun _ g => g.2.2))
  exact ⟨s,capture,heard.loop rfl rfl,iso.relay_spacetime n (by turf_pay ok) per g.basic.pos time⟩

end

/-!
# Reading off the chart differential

We specialize linear recognition to paths in the chart.
The field-code stream itself can be read as a forcing. Its derivative,
although taken in the ambient Hilbert space, likewise gives the forcing
for a genuine linear solution with high-order remainder control after
a displacement.

In applications, cube estimates from the matching problem provide the needed
Lipschitz estimates here. In particular, these need not hold on individual
summands: we use the joint estimate on the fitted field minus the cusp.

We also retain compactness of the echo differential. This matters both
for ordinary inversion and for correction at high frequency.
-/

section
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Branching.Stab.MR SmoothBranching.Stab.MR SmoothBranching.Stab.Codec
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

open Filter
open scoped Topology

/-! ## Ray derivatives

Variables:
* A setup `K`, assumed sound;
* A ray, the curve of trials;
* An infinitesimal direction `v`. This includes the directional outputs
  `stream`, `y`, `rates`.
-/

variable {θ : Turf} {r : Rack} {K : Setup θ r} [Radio]

structure Direction (r : Rack) where
  x : X
  norm : Frame.Rates
  page : Page
  stream : X
  y : Dial r
  rates : Frame.Rates

namespace Setup

variable (K)

def vector (v : Direction r) : Film :=
  K.key.read v.x + K.rod v.y

end Setup

variable [Cusp.Engine]

/-- Rays issue from successful trials and keep the settings fixed.
The derivatives in the testing map's target are assumed to exist. -/
structure Ray (p : Props) (z : ℝ → Ticket K) (v : Direction r) : Prop where
  start : Good p (z 0)
  silence : (z 0).stream p = 0
  source s : (z s).source = (z 0).source
  setup s : (z s).play.setup = (z 0).play.setup
  freq s : (z s).play.k = (z 0).play.k
  cut s : (z s).play.cut = (z 0).play.cut
  damp s : (z s).play.damp = (z 0).play.damp
  goal s : (z s).goal = (z 0).goal
  ad : Ad v.page
  tape s : (z s).play.tape - (z 0).play.tape = s • v.page
  dx : HasDerivAt (fun s => (z s).x) v.x 0
  dn : HasDerivAt (fun s => (z s).norm) v.norm 0
  stream : HasDerivAt (fun s => (z s).stream p) v.stream 0
  dy : HasDerivAt (fun s => (z s).y) v.y 0
  dr : HasDerivAt (fun s => (z s).play.rates) v.rates 0

/-- Readback, still including a witnessing secant for extensions. -/
structure Recording (p : Props) (z : ℝ → Ticket K) (v : Direction r)
    (δ : Hy ℝ) (s : Song θ) : Prop
    extends Heard (z 0).play (z 0).play (z δ).play δ v.page s (K.key.read v.stream) where
  field : s.u = K.vector v
  traffic : s.rates = v.rates
  equation : s.force = (z 0).play.push p (K.key.read v.stream)
  dial : (z 0).play.dtune r s.u = 0
  reg : (s.tip.frame 0).norms = v.norm

/-! ## Lipschitz estimates for readback -/

section

variable (p : Props) (z : ℝ → Ticket K)

def backing (ticket : Ticket K) : Film :=
  ticket.fit p - ticket.play.cusp

def speed (δ : ℝ) : X :=
  δ⁻¹ • ((z δ).stream p - (z 0).stream p)

/-- Slope payload. Includes the change in push as tested against exactly
the varying speed, for simple transfer. -/
def slip (δ : ℝ) : X × Detail θ × Film × Film :=
  δ⁻¹ • ((z δ).echo p - (z 0).echo p,
    (z δ).play.slots - (z 0).play.slots,
    backing p (z δ) - backing p (z 0),
    (z δ).play.push p (K.key.read (speed p z δ)) -
      (z 0).play.push p (K.key.read (speed p z δ)))

def price (K : Setup θ r) : Gauge (X × Detail θ × Film × Film) :=
  K.key.window.prod <| (grain θ 3).prod <|
    (Ground.Wave θ.crown univ).prod (Iso (θ.xt / 100) univ)

/-- Ray estimates. -/
def Receipt (C : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), Good p (z δ) ∧ price K (slip p z δ) C

end

variable {p : Props} {z : ℝ → Ticket K} {v : Direction r}

/-! ## Window estimate -/

theorem Ray.window (h : Sound K) (ray : Ray p z v)
    {C : ℝ} (bill : Receipt p z C) :
    K.key.window (v.stream - v.x) C := by
  have d : HasDerivAt (fun s => (z s).echo p) (v.stream - v.x) 0 :=
    (ray.stream.sub ray.dx).congr_of_eventuallyEq
      (.of_forall fun _ => (add_sub_cancel_left ..).symm)
  refine (h.key.compact C).isClosed.mem_of_tendsto d.tendsto_slope_zero_right ?_
  filter_upwards [bill] with s g
  rw [zero_add]
  exact g.2.1

/-! ## Infinitesimal forward step -/

section

omit [Radio] [Cusp.Engine]

theorem right_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {g : F} {δ : Hy ℝ} (near : Near (𝓝[>] 0) δ)
    (h : HasDerivAt f g 0) :
    Near (𝓝 g) (δ⁻¹ • (f δ - f 0)) := by
  have l := h.tendsto_slope_zero_right
  simp only [zero_add] at l
  exact l.comp near

theorem cut_step {F : Type*} [AddCommGroup F] [Module ℝ F]
    {q : Gauge F} {u : Hy F} {δ : Hy ℝ}
    (pos : Ev (0 < δ)) (sm : δ ≺₀ 1)
    (v : q.Valid) (h : δ⁻¹ • u ≲g[q] 1) :
    u ≺₀g[q] 1 := by
  have i := v.evValid.smul_left (Budget.little_base.mpr sm) h
  simp only [one_mul] at i
  exact i.congr (pos.mono fun g => smul_inv_smul₀ g.ne' _)

end

structure Step (p : Props) (z : ℝ → Ticket K) (v : Direction r) (δ : Hy ℝ) : Prop
    extends Ray p z v where
  sound : Sound K
  near : Near (𝓝[>] 0) δ
  good : Ev (Good p (z δ))
  slip_bd : slip p z δ ≲g[price K] 1

namespace Step

variable {δ : Hy ℝ} (a : Step p z v δ)

include a

theorem pos : Ev (0 < δ) := a.near.mem self_mem_nhdsWithin

theorem small : δ ≺₀ 1 := by
  have n := near_nhds_iff.mp a.near.of_within
  simp at n
  exact (abs_same δ).2.trans_little n.little

theorem vector_low : (low θ).mem (K.vector v) :=
  WS_valid.add_mem (a.sound.read_low _) (a.sound.rod_low _)

theorem du :
    δ⁻¹ • ((z δ).play.u - (z 0).play.u) - K.vector v ≺₀g[low θ] 1 := by
  have x := a.sound.read (near_nano.mp (right_near a.near a.dx))
  have y := (near_nano.mp (right_near a.near a.dy)).from_small WS_valid K.rod a.sound.rod_low
  apply (WS_evValid.add x y).congr
  exact .of_forall (by
    intro
    rw [map_sub,map_sub K.rod,map_smul,map_smul,map_sub,map_sub,
      sub_add_sub_comm,← smul_add,sub_add_sub_comm]
    rfl)

theorem slots :
    δ⁻¹ • ((z δ).play.slots - (z 0).play.slots) ≲g[grain θ 3] 1 :=
  a.slip_bd.map (.of_forall fun _ g => g.2.1)

theorem tape_tiny : InkTiny θ ((z δ).play.tape - (z 0).play.tape) := by
  obtain ⟨R,hR,g⟩ := a.ad
  have v : (Page.ink (θ.S ^ 4) R).Valid := Page.ink_valid ..
  refine ⟨R,hR,?_⟩
  have i := v.evValid.smul_left (Budget.little_base.mpr a.small)
    (v.bound_const (Page.ink_mem.mpr g))
  simp only [a.tape]
  simpa only [one_mul] using i

theorem dp :
    InkTiny θ (δ⁻¹ • ((z δ).play.tape - (z 0).play.tape) - v.page) :=
  ⟨1, zero_lt_one, inkOK.zero.congr (a.pos.mono fun g => by
    rw [a.tape, inv_smul_smul₀ g.ne', sub_self])⟩

theorem approach : Approaching (z 0).play (z δ).play := by
  refine Approaching.simple (a.good.mono fun g => g.admits.basic)
    (a.good.mono fun g => ⟨g.period.trans a.start.period.symm,a.cut δ,a.damp δ⟩)
    (.of_forall (a.setup δ)) (.of_forall (a.freq δ))
    (cut_step a.pos a.small WS_valid ?_)
    (cut_step a.pos a.small (Gauge.ofNorm_valid.cube _ _)
      (a.slots.map (.of_forall fun _ g => Gauge.cube_of_le g (by decide))))
    (near_small.mp ?_) a.tape_tiny
  · simpa only [sub_add_cancel] using WS_evValid.add a.du.bound
      (WS_valid.bound_const a.vector_low)
  · exact a.dr.continuousAt.tendsto.comp a.near.of_within

theorem speed_small :
    K.key.read (speed p z δ) - K.key.read v.stream ≺₀g[low θ] 1 := by
  simp only [← map_sub]
  exact a.sound.read (near_nano.mp (right_near a.near a.stream))

theorem speed_limit [RegAPI] :
    Near (𝓝 (K.key.read v.stream)) (K.key.read (speed p z δ)) :=
  near_low a.sound.valid a.speed_small

theorem pushed [StackAPI] [MessageAPI] :
    Near (𝓝 ((z 0).play.push p (K.key.read v.stream)))
      ((z δ).play.push p (K.key.read (speed p z δ))) := by
  let g : Hy Film := K.key.read (speed p z δ)
  let g0 := K.key.read v.stream
  have diff :
      (z δ).play.push p g - (z 0).play.push p g ≺₀g[Iso (θ.xt / 100) univ] 1 :=
    cut_step a.pos a.small Iso_valid (a.slip_bd.map (.of_forall fun _ h => h.2.2.2))
  have base :
      (z 0).play.push p (g - g0) ≺₀g[Iso (θ.xt / 100) univ] 1 :=
    let ⟨_,b,h⟩ := a.speed_small
    (MessageAPI.push_low a.start.admits.stack.toPulseBoard
      ((GBound.of_ball b).const_box WS_evValid _)).of_const_box.trans_rel h
  exact near_iso (k := θ.xt / 100) <| (Iso_evValid.add diff base).congr
    (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]))

theorem rem [PhiAPI] :
    δ⁻¹ • ((z δ).play.rem - (z 0).play.rem) - K.key.read (speed p z δ)
      ≲g[Ground.Wave θ.crown univ] 1 := by
  have h : δ⁻¹ • (backing p (z δ) - backing p (z 0)) ≲g[Ground.Wave θ.crown univ] 1 :=
    a.slip_bd.map (.of_forall fun _ h => h.2.2.1)
  apply h.congr
  filter_upwards [a.good] with _ g
  rw [speed, map_smul, map_sub, g.read_stream a.sound, a.start.read_stream a.sound,
    ← smul_sub, sub_sub_sub_comm ((z δ).play.rem)]
  simp only [Take.rem, sub_sub_sub_cancel_left]
  rfl

theorem force [StackAPI] [MessageAPI] [PhiAPI] (t : ℝ) {x : V 3} (hx : x ∈ Ha.ki) :
    Near (𝓝 ((z 0).play.push p (K.key.read v.stream) t x))
      (δ⁻¹ • ((z δ).play.F t x - (z 0).play.F t x)) := by
  apply (near_pi.mp (near_pi.mp a.pushed t) x).congr
  have h := a.start.stream_eqn a.sound t hx
  rw [a.silence, map_zero, map_zero] at h
  have e : (z 0).play.F t x = (z 0).source t x := sub_eq_zero.mp h.symm
  filter_upwards [a.good] with _ g
  rw [speed,a.silence,sub_zero,map_smul,map_smul,e, ← a.source δ]
  exact congrArg (δ⁻¹ • ·) (g.stream_eqn a.sound t hx)

theorem record [RegAPI] [StackAPI] [MessageAPI] [PhiAPI] [IsoAPI] :
    ∃ s, Recording p z v δ s := by
  obtain ⟨d,n,m⟩ := a.slots.relay_limit
  let b := a.start.admits.basic
  let s := Song.mk
    (.mk ((z 0).play.push p (K.key.read v.stream)) (fun _ => v.page) v.rates)
    (.mk (K.vector v) d)
  have dr : ‖δ⁻¹ • ((z δ).play.rates - (z 0).play.rates) - v.rates‖ ≺₀ 1 := by
    have n := right_near a.near a.dr
    exact near_small.mp n
  have canon := (a.sound.key.canon v.x).add_class (a.sound.rod_canon v.y)
    (a.sound.low_class_neat (a.sound.read_low _)) (a.sound.low_class_neat (a.sound.rod_low _))
  have c : Capture (z 0).play (z 0).play (z δ).play δ v.page s :=
    ⟨b,.self b,a.approach,.of_forall ⟨a.setup _,a.freq _⟩,a.pos,a.vector_low,canon,
      a.du,m,a.slots.relay_periodic n (by decide) b.pos
        (a.approach.periodic_slots.mono fun h t =>
          congrArg (δ⁻¹ • ·) ((h.sub b.period_slots) t)),
      dr,a.ad,rfl,a.dp⟩
  refine ⟨s, ⟨c, fun t _ => a.force t,a.sound.low_class_neat (a.sound.read_low _),
    _,a.speed_limit,a.rem⟩, rfl,rfl,rfl,?_,?_⟩
  · apply (c.calibration a.start.reaches.licensed).eq_of_const
    filter_upwards [a.good] with _ g
    rw [show (z δ).play.tune r = _ from g.reaches.tune, a.goal,
      show (z 0).play.tune r = _ from a.start.reaches.tune, sub_self,smul_zero]
  · exact c.registration.eq_of_eq (right_near a.near a.dn)
      (a.good.mono fun g => by rw [g.norms,a.start.norms])

end Step

theorem Ray.record [RegAPI] [StackAPI] [MessageAPI] [PhiAPI] [IsoAPI]
    (h : Sound K) (ray : Ray p z v)
    {C : ℝ} (bill : Receipt p z C) :
    ∃ δ : Hy ℝ, Near (𝓝[>] 0) δ ∧ ∃ s, Recording p z v δ s := by
  obtain ⟨δ,n⟩ := exists_near (𝓝[>] (0 : ℝ))
  have b := n.ev bill
  have a : Step p z v δ := ⟨ray,h,n,b.mono fun g => g.1, C,b.mono fun g => g.2,
    Budget.base.of_bound (.const _)⟩
  exact ⟨δ,n,a.record⟩

/-! ## Getting the receipt from cube estimates -/

def step (B : Box) : Cu ℝ := daisy 0 (B.len 0)

structure Edges (b : Budget) (p : Hy Props) (z : Hy (ℝ → Ticket K)) : Prop where
  green {B : Hy Box} (d : Bud b B) : Green b B p (z (step B))

variable {b : Budget} {B : Hy Box}

omit [Radio] [Cusp.Engine] in
theorem quotient_bud {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : HC E} (hp : p.Valid) (d : Bud b B)
    (hx : x ≲g[b, p.box B] 1) :
    (B.len 0)⁻¹ • (vertex {0} x - vertex ∅ x) ≲g[b,p] 1 := by
  have h := ((hp.evValid.box_singleton_iff d.axes).mp hx).2
  simp only [one_mul] at h
  exact (hp.evValid.smul (a := (B.len 0)⁻¹) .rfl h).trans (.of_ev_eq
    (.of_forall fun [_] => inv_mul_cancel₀ (B.pos _).ne'))

omit [Cusp.Engine] in
theorem price_valid (h : Sound K) : (price K).Valid :=
  h.key.valid.prod ((Gauge.ofNorm_valid.cube _ _).prod (Wave_valid.prod Iso_valid))

variable [MessageAPI] [PhiAPI]

theorem Edges.slip_bud {p : Hy Props} {z : Hy (ℝ → Ticket K)}
    (h : Sound K) (e : Edges b p z) (d : Bud b B) :
    slip p z (B.len 0) ≲g[b, price K] 1 := by
  have g := e.green d
  have s : speed p z (B.len 0) ≲g[b, Gauge.ofNorm] 1 :=
    (quotient_bud Gauge.ofNorm_valid d (g.stream h) :)
  have j := MessageAPI.push_low g.stack.toPulseBoard
    ((h.read s).const_box WS_evValid _)
  let A : HC _ :=
    ((z (step B)).echo p, (z (step B)).play.slots, backing p (z (step B)),
      (z (step B)).play.push p (K.key.read (speed p z (B.len 0))))
  have v : A ≲g[b, (price K).box B] 1 :=
    (h.key.valid.evValid.box_prod_iff
      ((Gauge.ofNorm_valid.cube _ _).prod (Wave_valid.prod Iso_valid)).evValid).mpr
      ⟨g.window h,
        ((normOK.cube _ _).box_prod_iff (Wave_valid.prod Iso_valid).evValid).mpr
          ⟨g.detail,
            (Wave_valid.evValid.box_prod_iff Iso_evValid).mpr
              ⟨(PhiAPI.box g.stack g.charged).2, j⟩⟩⟩
  have eq [UIdx] : slip p z (B.len 0) = (B.len 0)⁻¹ • (vertex {0} A - vertex ∅ A) := rfl
  simp only [eq]
  exact quotient_bud (price_valid h) d v

theorem Edges.receipt {p : Hy Props} {z : Hy (ℝ → Ticket K)}
    (h : Sound K) (e : Edges b p z) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (Receipt p z C) := by
  obtain ⟨A,d⟩ := (eventually_bud b).exists
  let ok : Hy (Box → Prop) := fun B => B.axes = {0} ∧ B.len 0 ≤ A.len 0
  have bud (B : Hy Box) (g : Ev (ok B)) : Bud b B :=
    ⟨g.mono fun h => h.1, fun h =>
      d.tiny (h.trans (.of_le (.of_forall fun [_] => (B.pos _).le) (g.mono fun h => h.2)))⟩
  have good : Ev (∀ B : Box, ok B → Good p (z (B.len 0))) :=
    ev_forall.mpr fun B => ev_imp.mpr fun g =>
      ((ev_at_singleton (bud B g).axes).mp (e.green (bud B g)).good).2
  obtain ⟨C,k,_,bd⟩ := (price_valid h).evValid.uniform_const ok
    (fun B => slip p z (B.len 0)) 1 (fun B g => e.slip_bud h (bud B g))
  refine ⟨C,k,?_⟩
  filter_upwards [good,bd] with _ g f
  filter_upwards [Ioc_mem_nhdsGT (A.pos 0)] with s hs
  let B : Box := ⟨{0}, fun _ => s, fun _ => hs.1, fun _ => hs.2.trans (A.le_one _)⟩
  exact ⟨g B ⟨rfl,hs.2⟩,f B ⟨rfl,hs.2⟩⟩

theorem Edges.receipt_const (h : Sound K) (e : Edges .base p z) :
    ∃ C, Receipt p z C :=
  let ⟨_,_,g⟩ := e.receipt h
  ev_const.mp (g.mono fun k => ⟨_,k⟩)

/-! ## The line cube -/

omit [Radio] [Cusp.Engine] [MessageAPI] [PhiAPI] in
theorem line_bud {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} (h : x ≲g[b, Gauge.ofNorm] 1) (d : Bud b B) :
    TinyVertices b B (step B • x) ∧
    step B • x ≲g[b, Gauge.ofNorm.box B] 1 := by
  let w : HC E := step B • x
  have left : vertex ∅ w ≺₀g[b, Gauge.ofNorm] 1 :=
    normOK.zero.congr (.of_forall (zero_smul ℝ _).symm)
  have rt : vertex {0} w ≺₀g[b, Gauge.ofNorm] 1 := by
    have r := normOK.smul_left d.tiny.little h
    simp only [one_mul] at r
    exact r
  refine ⟨?_,(normOK.box_singleton_iff d.axes).mpr ⟨left.bound,?_⟩⟩
  · intro s g
    have i : vertex s w ≺₀g[b, Gauge.ofNorm] 1 := by
      rcases d.split g with e|e
      · exact left.congr (e.mono fun i => by rw [i])
      · exact rt.congr (e.mono fun i => by rw [i])
    change ‖vertex s w‖ ≺[b] 1
    ugrow [gbound_ofNorm_iff.mp i]
  · have r := normOK.smul (a := B.len 0) .rfl h
    simp only [mul_one,one_mul] at *
    exact r.congr (.of_forall fun [_] => by
      change _ = _ - (0:ℝ) • _
      rw [zero_smul, sub_zero]; rfl)

end

/-!
# Writing the differential into the chart

A readback comparison principle for the linear matching problem. Compare
a ray through a successful trial to a linear solution. If they are at
the same input, they determine the same field, slots, rates, and even
the same stream in code space.

The latter uses the wave remainder to invoke uniqueness for the reset
operator and solve for the read stream; the stream itself is then fixed
through the echo.
-/

open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Branching.Stab.MR SmoothBranching.Stab.MR SmoothBranching.Stab.Codec
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

variable [Radio] [Cusp.Engine] {θ : Turf} {r : Rack} {K : Setup θ r}

/-- A test on a candidate full differential row. -/
structure Shot (K : Setup θ r) (p : Props) (t : Take θ)
    (v : Direction r) (s : Song θ) : Prop where
  vector : s.u = K.vector v
  tune : t.TuneOn true univ s
  slots : Function.Periodic s.slots t.P
  traffic : s.rates = v.rates
  tape : s.tape = fun _ => v.page
  equation : s.force = t.push p (K.key.read v.stream)
  reg : norms s = v.norm
  dial : t.dtune r s.u = 0
  rem : (Ground.Wave θ.mid univ).mem (t.drem s - K.key.read v.stream)
  echo : K.key.write (K.key.read (v.stream - v.x)) = v.stream - v.x

variable {p : Props} {z : Ticket K} {t : Take θ}
    {v w : Direction r} {a b : Song θ}

omit [Cusp.Engine] in
theorem Sound.low (h : Sound K) (v : Direction r) :
    (low θ).mem (K.vector v) :=
  WS_valid.add_mem (h.read_low _) (h.rod_low _)

namespace Shot

variable (h : Sound K)

include h

theorem periodic (g : Good p z) (s : Shot K p z.play v a) :
    a.tip.Periodic z.play.P := by
  refine ⟨fun _ => rfl, ?_, s.slots⟩
  rw [Song.tip_u,s.vector,g.period]
  exact (h.key.periodic _).add (h.rod_periodic _)

/-! ## Reading -/

theorem read [Tracks] [RegAPI] [QuotientAPI] [Cusp.SecantAPI] [LawAPI]
    {z : ℝ → Ticket K} {δ : Hy ℝ} {C : ℝ}
    (ray : Ray p z v) (bill : Receipt p z C) (g : Recording p z v δ a) :
    Shot K p (z 0).play v a :=
  ⟨g.field,g.eqn,
    relay_period (near_grain g.ds) (g.right.periodic_slots.mono fun hp t =>
      congrArg (δ⁻¹ • ·) ((hp.sub g.ref.period_slots) t)),
    g.traffic,g.tape,g.equation,g.reg,g.dial,g.wave,(ray.window h bill).2⟩

/-! ## Comparison -/

variable [RegAPI] [IsoAPI]

theorem balanced (g : Good p z) (s : Shot K p z.play v a) :
    gaugeRead r z.play.u (K.key.read v.x) + diffD r z.play.u (K.rod v.y) = 0 := by
  rw [← read_gap g.reaches.licensed (h.rod_gap v.y), ← map_add, ← Setup.vector,
    read_gap g.reaches.licensed (ws_iso (h.low v) (by turf_pay h.valid))]
  exact s.vector ▸ s.dial

theorem match_dial (g : Good p z) (s : Shot K p z.play v a) (q : Shot K p z.play w b)
    (ex : v.x = w.x) : v.y = w.y := by
  have h₁ := s.balanced h g
  rw [ex] at h₁
  exact g.reaches.inj (add_left_cancel (h₁.trans (q.balanced h g).symm))

variable [SlotUniqueness] [LiftAPI]

theorem compare (g : Good p z)
    (s : Shot K p z.play v a) (q : Shot K p z.play w b)
    (ex : v.x = w.x) (en : v.norm = w.norm) (ep : v.page = w.page) :
    v.stream = w.stream ∧ v.y = w.y ∧ v.rates = w.rates := by
  have y := s.match_dial h g q ex
  have field : a.u = b.u := by rw [s.vector,q.vector,Setup.vector,Setup.vector,ex,y]
  obtain ⟨rates,slots⟩ := SlotUniqueness.periodic g.admits.basic.toLive
    ⟨.zero,s.tune.smooth⟩ ⟨.zero,q.tune.smooth⟩
    s.tune.slots q.tune.slots s.tune.law q.tune.law
    (s.periodic h g) (q.periodic h g) field (s.reg.trans (en.trans q.reg.symm))
  refine ⟨?_,y,s.traffic.symm.trans (rates.trans q.traffic)⟩
  have tip : a.tip = b.tip := Prod.ext rates (Prod.ext rfl (Prod.ext field slots))
  have rem : z.play.drem a = z.play.drem b := by
    rw [Take.drem_apply,Take.drem_apply,Take.dcusp_apply,Take.dcusp_apply,
      field,tip,s.tape,q.tape,ep]
  have stream : K.key.read (v.stream - w.stream) = 0 := by
    refine LiftAPI.unique g.admits (h.key.canon _) (h.read_low _) ?_ ?_
    · have wave := Wave_valid.sub_mem q.rem s.rem
      rw [rem, sub_sub_sub_cancel_left] at wave
      rw [map_sub]
      exact wave
    · intro t x hx
      rw [map_sub,map_sub,← s.equation, ← q.equation]
      exact sub_eq_zero.mpr (by
        rw [← s.tune.eqn t trivial hx, ← q.tune.eqn t trivial hx, field])
  rw [map_sub, sub_eq_zero] at stream
  have eq : K.key.read (v.stream - v.x) = K.key.read (w.stream - w.x) := by
    rw [map_sub,map_sub,stream,ex]
  have c := congrArg K.key.write eq
  rw [s.echo,q.echo,ex] at c
  exact sub_left_inj.mp c

end Shot

/-! ## Writing -/

namespace Setup

/-- Displacement relative to stream target and dial, for a given song. -/
def gap (K : Setup θ r) (stream : X) (y : Dial r) (s : Song θ) : Film :=
  s.u - (K.key.read stream + K.rod y)

/-- Input to try for the desired song and targets. -/
def feed (K : Setup θ r) (stream : X) (y : Dial r) (s : Song θ) : X :=
  stream + K.key.write (K.gap stream y s)

end Setup

/-- A linearized solution with enough regularity computes
an input that should produce the desired target output.
Here we require a nice stream target. -/
theorem write_shot (h : Sound K) {stream : X} {page : Page}
    (y : Dial r) (per : t.P = K.period)
    (tune : t.TuneOn true univ a)
    (period : Function.Periodic a.u t.P)
    (slots : Function.Periodic a.slots t.P)
    (force : a.force = t.push p (K.key.read stream))
    (tape : a.tape = fun _ => page)
    (dial : t.dtune r a.u = 0)
    (wave : (Ground.Wave θ.mid univ).mem (t.drem a))
    (high : (rich θ).mem a.u)
    (cost : (rich θ).mem (K.key.read stream))
    (phase : (Ground.Wave θ.mid univ).mem (K.key.read stream)) :
    Shot K p t ⟨K.feed stream y a, norms a, page, stream, y, a.rates⟩ a := by
  rw [per] at period
  have dec : K.key.read (K.key.write (K.gap stream y a)) = K.gap stream y a := by
    rw [Setup.gap,map_sub,map_sub,h.key.read_write period high ⟨tune.per,tune.fits⟩,
      map_add,map_add,h.rod_written,
      h.key.read_write (h.key.periodic _) cost (h.key.canon _)]
  refine ⟨?_,tune,slots,rfl,tape,force,rfl,dial, Wave_valid.sub_mem wave phase, ?_⟩
  · dsimp only [Setup.vector,Setup.feed]
    rw [map_add,dec,add_right_comm,Setup.gap,add_sub_cancel]
  · dsimp only [Setup.feed]
    rw [sub_add_cancel_left,map_neg,dec,map_neg]

theorem Ray.produces [SlotUniqueness] [LiftAPI] [RegAPI] [StackAPI] [MessageAPI] [PhiAPI]
    [IsoAPI] [Tracks] [QuotientAPI] [Cusp.SecantAPI] [LawAPI]
    {z : ℝ → Ticket K} {C : ℝ}
    (ray : Ray p z v) (h : Sound K) (bill : Receipt p z C)
    (shot : Shot K p (z 0).play w a)
    (ex : v.x = w.x) (en : v.norm = w.norm) (ep : v.page = w.page) :
    v.stream = w.stream ∧ v.y = w.y ∧ v.rates = w.rates :=
  let ⟨_,_,_,g⟩ := ray.record h bill
  (Shot.read h ray bill g).compare h ray.start shot ex en ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Cabin
