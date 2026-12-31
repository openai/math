module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SphereStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.RegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashSphereAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.OpticsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.RoomSlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore.Encore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.API

/-!
# Cycle preparation

Assembly for the `MelodyAPI` theorem: fix tuning specs and construct
a station family with the required local properties near
zero amplitude (as in Ae1, Xe2). This will let us play cycles even
with extreme rate requests.

## Analytic preparation

* At spherical stages, get station regularity through a slightly
  oversized cap. At this step we use linear density; subsequently
  we can use openness.
* Maintain the analytic conditions at small steering amplitudes.
* Stretch the neck. This reparametrization preserves the station
  conditions (the elementary `Base` geometry gets checked separately).
* Verify the anchor-model requirements, including the effective
  exterior caps.

Meanwhile we set up the local problem for checking the remaining
(geometric) tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Cyl Render Damping Geometry Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

variable {n : ℕ} {S : Stage}

/-! ## Exactness

Given brightness matching, the station equations follow from the
local equations for the stage. -/

lemma inner_region : region (cut 0.206) ⊆ region (cut 0.210) :=
  fun _ hx => ⟨hx.1, hx.2.trans (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num))⟩

lemma Stage.Valid.exact [EAlg.GeometryAPI] (v : S.Valid n) (h : S.Matched) :
    ExactSeed (cut 0.206) S.seed := by
  intro x hx
  have hp : Gas.Profile 2 (Gas.light S.g (S.launch ^ 2) x) := by
    rw [h x (inner_region hx)]
    exact (v.root_profile x).sq
  have hn : 2 ≤ n := le_trans (by decide) v.order
  have hc := (v.seedAt.fst.of_le hn).isCd.contDiffAt hx.1
  rw [stressOp_apply hx.1 (v.base.good x hx.1) hc hp]
  simp [Stage.seed, h.einstein v (inner_region hx)]

/-! ## Preparing reciprocal damping and density at the double -/

variable {ρ gap : ℝ} {rule : Sector.Rule}

namespace Exact.Dusk

variable (d : Dusk ρ rule gap S) (v : S.Valid n) (he : S.ε ≤ 1 / (n+5 : ℝ))
include d v he

lemma gentle : Gentle n S.g :=
  have hi := v.double.κ_small.trans_le he
  have hd : 0.0001 * S.shot.κ < S.shot.κ :=
    mul_lt_of_lt_one_left v.double.κ_pos (by norm_num)
  ⟨v.base, d.calm_i hi, d.calm_d (hd.trans hi)⟩

lemma tune (hr : GasReg (cut 0.206) 1 S.seed) :
    Tuneful n S.shot.κ S.seed :=
  ⟨d.gentle v he, d.calm_i (lt_mul_of_one_lt_left v.double.κ_pos (by norm_num)),
    d.calm_d (mul_lt_mul_of_pos_right (by norm_num) v.double.κ_pos), hr,
    fun _ hz => v.bright (Icc_subset_Icc le_rfl (by norm_num) hz)⟩

end Exact.Dusk

variable {δ ε : ℝ} {W : Stage.Show δ ε n}

/-- Preparation at the double (without yet specifying the steering). -/
structure Prepared (ρ : ℝ) (rule : Sector.Rule) (gap : ℝ) (W : Stage.Show δ ε n) : Prop where
  eight : 8 ≤ n
  dusk (a) : Exact.Dusk ρ rule gap (W.stage a 0)
  tuned (a) : Tuneful n (W.stage a 0).shot.κ (W.stage a 0).seed

section
variable [Gas.CoreAPI] [EAlg.GeometryAPI]

lemma prepare [Linear.DensityAPI] [UpgradeAPI] :
    ∀ᶠ n in atTop, ∀ᶠ ε in 𝓝[>] 0,
      ∀ {ρ rule gap δ} (W : Stage.Show δ ε n), (∀ a, Exact.Dusk ρ rule gap (W.stage a 0)) →
        Prepared ρ rule gap W := by
  filter_upwards [Linear.DensityAPI.density, eventually_ge_atTop (gasBudget coreLevel)]
    with n hn high
  have core := (le_gasBudget _).trans high
  have eight := Rechart.eight_le_core.trans core
  obtain ⟨ε₀, pos, dense⟩ := hn
  filter_upwards [
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pos),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < 1 / (n+5 : ℝ) by positivity))]
    with ε low small ρ rule gap δ W dusk
  refine ⟨eight, dusk, fun a => ?_⟩

  -- Gentle propagation, hence matching.
  have v := W.valid_zero a
  have he := (W.ε_eq a 0).trans_le small
  have g := (dusk a).gentle v he
  have m := v.matched eight (g.of_le eight)

  -- Linear density; upgrade.
  have h := dense _ ((W.ε_eq a 0).trans_le low) ⟨v, W.m_eq a 0, m, g⟩
  have hi : cut 0.206 ∈ Ioo 0 1 := ⟨cut_pos _, cut_lt_one (by norm_num)⟩
  exact (dusk a).tune v he (h.reg (.inl hi) Nat.one_pos (v.css_seed.loops 1)
    ((v.seedAt.of_le core).mem_gas _) (g.of_le core).damped
    (fun _ => g.of_le high) (v.exact m) (.inl (v.witness hi.2)))

lemma Prepared.excellent [TransferAPI] (p : Prepared ρ rule gap W) :
    Steer.Excellent W where
  matched a := (W.valid_zero a).matched p.eight ((p.tuned a).gentle.of_le p.eight)
  gentle a := (p.tuned a).gentle
  reg a := (p.tuned a).reg
  css a := (p.dusk a).css
  wind a := funext (p.dusk a).wind
  strict a := (p.dusk a).strict
  exact a := by
    have hg := (W.seedAt (W.allowed a)).fst.stable_gentle
      (le_trans (by decide) p.eight) (p.tuned a).gentle
    filter_upwards [hg, W.eventually_allowed (W.allowed a)] with z g hz
    have v := W.valid _ _ hz
    exact v.exact (v.matched p.eight (g.of_le p.eight))

end

/-! ## Stretching

The contractive slope maps the band of brightness into itself.
All the station properties used here are preserved provided the
elementary geometry condition is met.
-/

lemma cap_room : cut 0.205 ≤ cut 0.206 :=
  (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le

lemma Gleams.neck [CurvatureAPI] {g : Fabric} (h : Gleams g)
    (hg : Good g) (hc : IsCd 2 g) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Gleams ((Rechart.neck s).fabric g) := by
  have shrinks : (Rechart.neck s).r 0.2035 ≤ 0.2035 := by
    rw [Rechart.neck_r hs (by constructor <;> norm_num)]
    linarith only [hs.2]
  intro z hz
  refine (Rechart.neck s).bright_band hg hc (fun _ hmem => h _ ⟨?_, hmem.2.trans shrinks⟩) hz
  exact le_trans (((Rechart.neck s).r_left (by norm_num)).ge) hmem.1

lemma Tuneful.neck [CurvatureAPI] [Rechart.RegAPI] [TransferAPI]
    {κ s : ℝ} {y : Seed} (h : Tuneful n κ y)
    (hs : s ∈ Ioo 0 1) (hb : Base ((Rechart.neck s).fabric y.1)) :
    Tuneful n κ ((Rechart.neck s).seed y) := by
  let R := Rechart.neck s
  have h2 : 2 ≤ coreLevel := le_trans (by decide) Rechart.eight_le_core
  have hc : IsCd 2 y.1 := h.reg.cd.of_le (by exact_mod_cast h2)
  exact ⟨R.gentle h.gentle hc hb, R.calm_i h.softI, R.calm_d h.gentle.base hb hc h.softD,
    R.gasReg h.reg hb cap_room, h.gleams.neck h.reg.good hc hs⟩

/-! ## Split geometry and effective caps at an anchor -/

private lemma center_radius : rad center = 0.17 := by
  have h : rad Neck.north = 1 := by simp [Neck.north, rad_eq_one]
  rw [center, rad_smul, h, mul_one, abs_of_pos (by norm_num)]

namespace Exact

lemma Dawn.anchor [Gas.CoreAPI] [Rechart.RegAPI] [Caps.API]
    {R : Rechart} {k J : ℕ} (d : Dawn S R)
    (v : S.Valid n) (ha : S.shot.Accessible (n+2)) (hp : 0 < S.h)
    (hb : Base (R.fabric S.g)) (hr : GasReg (cut 0.206) 1 S.seed)
    (hk : 2*k + 200 ≤ n) :
    AnchorModel k J (R.seed S.seed) := by
  have plate t x : (horizon (R.fabric S.g)).r t x = radius S R := by
    rw [horizon, d.edge_eq]; rfl
  have shell : (horizon (R.fabric S.g)).InShell 0.14 0.18 := by
    refine ⟨fun t x => ?_, (d.strict J).face⟩
    rw [plate]
    exact Ioo_subset_Ioo (by norm_num) (by norm_num) d.bounds
  refine ⟨d.strict J, shell, d.clearance _ center_radius, fun zone sub => ?_⟩

  -- The gas brightness requirement in the cap theorem holds for
  -- the Render field on the stretched cylinder itself.
  have eight : 8 ≤ gasBudget coreLevel := Rechart.eight_le_core.trans (le_gasBudget _)
  have m := v.matched (by omega) ((hr.gentle rfl).of_le eight)
  have input : Caps.Input n S R (radius S R)
      (Gas.phys (Gas.light (R.fabric S.g) (S.launch ^ 2))) zone := by
    refine ⟨v, ha, hp, d.bounds, R.r_symm_r _, sub, fun x hx p => ?_⟩
    exact (R.light hr hb hx.1 p).trans
      (congrFun (m.phys (inner_region (R.map_region cap_room hx))) _)
  filter_upwards [Caps.API.anchor hk input] with B h
  obtain ⟨P, ready, width, eq⟩ := h
  exact ⟨P, ready, width, fun t x hx => (plate t x).trans (eq x hx)⟩

end Exact

end

/-!
## Steered families

We now set up the **local** problem. We have a steered family
with its stages prepared, an instrument (for now only using its
sector parameters and stretching factor), and the corresponding
`Melody` obtained by stretching the family on the chamber.
We get the analytic and anchor properties near the zero amplitude
slice, for strictly positive amplitudes. The geometric tests
(including closing the `Base` bootstrap) come separately.
-/

section

open Cyl Render Damping Geometry Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false

structure Rehearsal where
  /-- Requested regularity order. -/
  k : ℕ
  /-- Steering output regularity. -/
  l : ℕ
  /-- Stage regularity. -/
  n : ℕ
  regular : 8 ≤ k
  budget : k ≤ l
  core : coreLevel ≤ l
  caps : 2*k + 200 ≤ n

  i : Instrument
  valid : i.hall.Valid
  factor : 1000 ≤ i.C

  δ : ℝ
  ε : ℝ
  gap : ℝ
  W : Stage.Show δ ε n
  prepared : Prepared i.hall.ρ i.hall.rule gap W

  F : Steer.Family
  drift : Continuous F.drift
  eventually (a) : ∀ w ∈ Steer.box, ∀ᶠ p in 𝓝 (a, w, 0), Steer.At l W F p
  meets : ∃ J D η, Optics.Meets J (fun a => W.stage a 0) D η (fun p => (F.station p).1)

namespace Rehearsal

variable (s : Rehearsal)

def stage (a) := s.W.stage a 0

def slope (p : Steer.Par) := Optics.ratio s.i.C (s.stage p.1) p.2.2

def chart (p) := Rechart.neck (s.slope p)

/-- Melody after stretching. Keep exactly the steered I sheet:
the stretching is the identity on a neighborhood of it. -/
def song : Melody where
  seed p := (s.chart p).seed (s.F.station p)
  sheet := s.F.sheet
  κ0 a := (s.stage a).shot.κ
  cost := s.F.drift

/-- Metric before stretching. -/
def fabric (p : Steer.Par) := (s.F.station p).1

def zeroFace : Set Steer.Par := {p | p.2.1 ∈ Steer.box ∧ p.2.2 = 0}

variable {p : Steer.Par}

lemma view (a) : (s.stage a).Valid s.n := s.W.valid_zero a

lemma cd_κ : ContDiff ℝ (s.n+2 : ℕ) s.song.κ0 := s.W.κ_cd

lemma continuous_rate : Continuous s.song.rate :=
  (s.cd_κ.continuous.comp continuous_fst).add
    ((continuous_snd.snd.pow 2).mul (s.drift.comp continuous_fst))

lemma zero_rate (hp : p ∈ zeroFace) : s.song.rate p = (s.stage p.1).shot.κ := by
  rw [Melody.rate, hp.2, sq, zero_mul, zero_mul, add_zero]; rfl

lemma pos_factor : 0 < s.i.C := lt_of_lt_of_le (by norm_num) s.factor

lemma pos_divisor (a) : 0 < 35 * (s.stage a).b :=
  mul_pos (by norm_num) (s.view a).double.b_range.1

lemma smooth_b : ContDiff ℝ ∞ (fun a => (s.stage a).b) := by
  simpa only [stage, s.W.b_eq] using s.W.smooth_b

lemma cd_slope : ContDiff ℝ ∞ s.slope :=
  ((contDiff_snd.snd.pow 2).mul contDiff_const).div
    (contDiff_const.mul (s.smooth_b.comp contDiff_fst)) (fun _ => (s.pos_divisor _).ne')

lemma zero_slope (hp : p ∈ zeroFace) : s.slope p = 0 := by simp [slope, Optics.ratio, hp.2]

lemma seed_near (hp : p ∈ zeroFace) : ∀ᶠ q in 𝓝 p, Steer.At s.l s.W s.F q := by
  obtain ⟨a, w, l⟩ := p
  have : l = 0 := hp.2
  subst l
  exact s.eventually _ _ hp.1

lemma seed (hp : p ∈ zeroFace) : Steer.At s.l s.W s.F p :=
  (s.seed_near hp).self_of_nhds

lemma zero_fabric (hp : p ∈ zeroFace) : s.fabric p = (s.stage p.1).g := by
  rw [fabric, (s.seed hp).base hp.2]; rfl

lemma zero_sheet (hp : p ∈ zeroFace) : s.song.sheet p = Exact.hI :=
  (s.seed hp).round hp.2

/-- The analytic conditions supplemented by the elementary geometry bootstrap. -/
structure Notes (p : Steer.Par) : Prop where
  pos : 0 < p.2.2
  slope : s.slope p ∈ Ioo 0 1
  allowed : |-(p.2.2 ^ 4)| < s.W.radius p.1
  seed : Steer.At s.l s.W s.F p
  tune : Tuneful s.k (s.song.rate p) (s.F.station p)
  base : Base (s.song.g p)

lemma notes [TransferAPI] [UpgradeAPI] (hp : p ∈ zeroFace) :
    ∀ᶠ q in 𝓝 p, 0 < q.2.2 → Base (s.song.g q) → s.Notes q := by
  have ht : Tuneful s.k (s.song.rate p) (s.F.station p) := by
    rw [s.zero_rate hp, (s.seed hp).base hp.2]
    exact (s.prepared.tuned p.1).lower (by have := s.caps; omega)
  have hs : s.slope p < 1 := (s.zero_slope hp).trans_lt zero_lt_one
  have open_allowed : IsOpen {q : Steer.Par | |-(q.2.2 ^ 4)| < s.W.radius q.1} :=
    isOpen_lt ((continuous_snd.snd.pow 4).neg.abs)
      (s.W.smooth_radius.continuous.comp continuous_fst)
  have allowed : |-(p.2.2 ^ 4)| < s.W.radius p.1 := by
    simpa [hp.2] using s.W.radius_pos p.1
  filter_upwards [s.seed_near hp, open_allowed.mem_nhds allowed,
    s.cd_slope.continuous.continuousAt.eventually (gt_mem_nhds hs),
    (s.seed hp).station.stable_tuneful s.core s.continuous_rate.continuousAt ht]
    with q seed allow small tuned pos base
  have h := div_pos (mul_pos (pow_pos pos 2) s.pos_factor) (s.pos_divisor q.1)
  exact ⟨pos, ⟨h, small⟩, allow, seed, tuned seed.exact, base⟩

lemma three : 3 ≤ s.k := le_trans (by decide) s.regular

namespace Notes

variable {s} (h : s.Notes p)
include h

lemma smooth : SeedAt 1 s.k s.song.seed p :=
  Rechart.seedAt_neck h.slope (s.cd_slope.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)) (h.seed.station.of_le s.budget)

lemma tuned [CurvatureAPI] [Rechart.RegAPI] [TransferAPI] :
    Tuneful s.k (s.song.rate p) (s.song.seed p) :=
  h.tune.neck h.slope h.base

lemma equipped_before : Equipped (s.fabric p) :=
  .of_cd (s.three.trans s.budget) h.tune.gentle.base h.seed.station.fst.isCd

lemma equipped : Equipped (s.song.g p) := .of_cd s.three h.base h.smooth.fst.isCd

lemma anchor [Gas.CoreAPI] [Rechart.RegAPI] [Caps.API] [Exact.API]
    (J : ℕ) (hp : p.2.1 3 = 0) :
    AnchorModel s.k J (s.song.seed p) := by
  let μ := p.2.2 ^ 2
  have hμ : 0 < μ := pow_pos h.pos _
  let m := -(p.2.2 ^ 4)
  let S := s.W.stage p.1 m
  have v : S.Valid s.n := s.W.valid _ _ h.allowed
  have he : S.m = -μ ^ 2 := (s.W.m_eq _ _).trans (congrArg Neg.neg (pow_mul _ 2 2))

  -- At this end of the steering family we are exactly at the
  -- accessible stage with negative shot. Rewrite at the seed
  -- level so we can use the dawn and cap theorems.
  have hslope : s.slope p = μ * s.i.C / (35 * S.b) := by
    rw [s.W.b_eq p.1 m, ← s.W.b_eq p.1 0]; rfl
  let R := Rechart.neck (μ * s.i.C / (35 * S.b))
  have station : s.F.station p = S.seed := h.seed.sphere hp
  have e : s.song.seed p = R.seed S.seed := by
    change (Rechart.neck (s.slope p)).seed (s.F.station p) = _
    rw [hslope, station]
  have base : Base (R.fabric S.g) :=
    (congrArg (fun y : Seed => Base y.1) e).mp h.base
  obtain ⟨dawn, height⟩ := Exact.anchor v he s.factor (hslope ▸ h.slope) base
  have pos := (mul_pos (mul_pos s.pos_factor hμ) (sub_pos.mpr dawn.bounds.2)).trans_eq
    height.symm
  rw [e]
  exact dawn.anchor v (s.W.access _ _ h.allowed (neg_neg_of_pos (pow_pos h.pos _))) pos
    base (station ▸ h.tune.reg) s.caps

end Notes
end Rehearsal

end

/-!
## The marked sheets

At positive amplitudes near a fixed setting of the steering
parameters, we get the stationary I geometry, along with its exact
pole markings. This uses smooth persistence at the spherical model,
both before and after stretching. After stretching we ask for the
convergence only in an I subchamber. In particular this step is
independent of the estimates for passing through the neck.
-/

section
namespace Rehearsal

open Cyl Geometry Bichar Exact Cadence World World.Signal Set Filter Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

lemma stage_equipped (s : Rehearsal) (a) : Equipped (s.stage a).g :=
  .of_cd (le_trans (by decide) s.prepared.eight) (s.view a).base (s.view a).seedAt.fst.isCd

lemma stage_held (s : Rehearsal) (a) : Held (gi (s.stage a).g) hI :=
  let v := (s.prepared.dusk a).arena one_pos
  ⟨v.setting.valid, v.setting.facing, fun _ _ => show (0.1:ℝ) ∈ _ from
    ⟨by norm_num, by norm_num⟩, v.only⟩

lemma area_open : IsOpen area :=
  isOpen_Iio.preimage (continuous_rad.comp continuous_sp)

private lemma correction {h : Sheet} {g} (v : h.Valid g) :
    h.corrected Corr.unit = h := by
  apply Sheet.ext
  funext ⟨s, x⟩
  refine Prod.ext rfl ?_
  exact congrArg (fun e : Bichar.Phase => e.2) (normed_eq (e := h.phase s x) (v.unit s x))

/-! ## Transfer within I

It suffices to have convergence within the I subchamber; we can use
the same argument before and after stretching. -/

structure Echoes (s : Rehearsal) (a : ℝ) (g : Hy Fabric) (h : Hy Sheet) : Prop where
  equipped : Ev (Equipped g)
  css : Ev (h.CSS (gi g))
  channel : TendsCOn 2 uf (fun _ => gi g) (gi (s.stage a).g) area
  sheet : TendsCOn 1 uf (fun _ => h.state) hI.state {w | rad w.2 = 1}

namespace Echoes

variable {s : Rehearsal} {a : ℝ} {g : Hy Fabric} {h : Hy Sheet}
variable (e : Echoes s a g h)
include e

lemma weak (τ : Hy ℝ) :
    Weak uf (fun _ => Bichar.shift τ (gi g)) (fun _ => Corr.unit)
      (gi (s.stage a).g) area := by
  have eq : Ev (Bichar.shift τ (gi g) = gi g) := e.css.mono fun v => v.steady _
  have convergence : TendsCOn 2 uf (fun _ => Bichar.shift τ (gi g)) (gi (s.stage a).g) area := by
    intro z hz
    refine (e.channel z hz).congr ?_ (EventuallyEq.refl ..)
    exact (tendsto_fst.eventually eq).mono fun _ hi => congrFun hi.symm _
  refine (plus_of_tends ?_ convergence).toWeak
  refine baseLimit_of_sliced area_open convergence
    (fun _ hz => (s.view a).base.sliced_i (le_of_lt hz)) (fun z hz => ?_)
  filter_upwards [tendsto_fst.eventually eq, tendsto_fst.eventually e.equipped,
    tendsto_snd.eventually (area_open.mem_nhds hz)] with _ eq he hz
  rw [eq]
  exact he.base.sliced_i (le_of_lt hz)

lemma seen (τ : Hy ℝ) : Seen g Corr.unit h τ (s.stage a).g hI := by
  have hs := s.stage_held a
  refine ⟨⟨hs.valid, hs.inRegion, e.weak τ⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have eq : Ev ((h.corrected Corr.unit).shift τ = h) := by
      filter_upwards [e.css] with _ hc
      rw [correction hc.valid, hc.static]
    refine (e.sheet z hz).congr ?_ (EventuallyEq.refl ..)
    filter_upwards [tendsto_fst.eventually eq] with _ eq
    rw [eq]
  · have eq : Ev (h.shift τ = h) := e.css.mono fun hc => hc.static _
    refine ((e.sheet z hz).of_le (by decide)).congr ?_ (EventuallyEq.refl ..)
    filter_upwards [tendsto_fst.eventually eq] with _ eq
    rw [eq]

lemma held [Sheet.GentleTransferAPI] : Ev (Held (gi g) h) := by
  have d := s.prepared.dusk a
  exact transfer_held (P := 1) (e.equipped.mono fun v => v.base)
    (e.equipped.mono fun v => v.cd) (e.css.mono fun v => v.valid)
    (e.css.mono fun v => v.periodic one_pos)
    (fun τ => ⟨_, _, _, e.seen τ, s.stage_held a, (d.arena one_pos).setting, d.strict 1⟩)

lemma arena [Sheet.GentleTransferAPI] {ξ : Hy ℝ} (m : Ev (h.Gentle (gi g) (-1) ξ)) :
    Ev (h.Arena (gi g) (Cyl.shift 1) Sector.R ξ) := by
  filter_upwards [e.held, e.equipped, e.css, m] with _ hh he hc hm
  exact hh.arena he.base he.cd (hc.periodic (Cyl.shift_pos zero_lt_one)) hm

lemma window :
    Sheet.ArenaWindow Sector.R h (gi g) Corr.unit 0 hI (gi (s.stage a).g) :=
  (e.seen _).arenaWindow ((s.prepared.dusk a).arena one_pos)

lemma sector [Sector.API] {ξ : Hy ℝ} (m : Ev (h.Arena (gi g) (Cyl.shift 1) Sector.R ξ)) :
    Ev (Sector.Wide s.i.hall.ρ (gi g) ∧ Sector.I s.i.hall.ρ s.i.hall.rule h (gi g)) := by
  have d := s.prepared.dusk a
  exact Sector.transfer_I_fixed s.valid.width s.valid (m.mono fun v => ⟨_, v, rfl⟩)
    e.window d.wide d.sector

lemma release [TubeAPI] [FlashAPI] : Ev (HasRelease (gi g)) := by
  have t : Ev (TubeI (gi g) univ) := e.equipped.mono fun v => v.i
  obtain ⟨D, hd, ev⟩ := HasRelease.track t fun τ =>
    ⟨_, (s.stage_equipped a).i, (s.prepared.dusk a).release,
      (e.weak τ).metric.tendstoLocallyUniformlyOn.mono
        (fun _ hz => (mem_disk.mp hz.2).trans_lt (by norm_num [rim]))⟩
  exact ev.mono fun v => ⟨D, hd, v⟩

end Echoes

/-! ## Steering -/

variable (s : Rehearsal)

lemma cont_sheet {p} (h : Steer.At s.l s.W s.F p) :
    TendsCOn 1 (𝓝 p) (fun q => (s.song.sheet q).state) (s.song.sheet p).state
      {w | rad w.2 = 1} := by
  have hn : 1 ≤ s.l := le_trans (by decide) (s.three.trans s.budget)
  intro z hz
  exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post
    ((h.sheet z.1 z.2 hz).of_le (by exact_mod_cast hn))

lemma same (p) {z} (hz : z ∈ area) : gi (s.fabric p) z = gi (s.song.g p) z :=
  ((s.chart p).gi_fabric _ (lt_trans hz (by norm_num))).symm

lemma small : s.i.hall.ρ < 0.001 := Sector.Base.small s.valid

lemma round_rear {p} (h : Sector.Round s.i.hall.ρ (s.fabric p)) :
    Sector.Round s.i.hall.ρ (s.song.g p) := by
  intro z hz
  have eq := (s.chart p).fabric_ofI (s.fabric p)
    (hz.2.trans_lt (s.small.trans (by norm_num)))
  rw [ofI_toI hz.1] at eq
  change s.song.g p z = _ at eq
  unfold met
  rw [eq]
  exact h z hz

def Star (p : Steer.Par) : Prop :=
  (s.song.sheet p).Star (gi (s.song.g p)) (s.song.rate p)
    (Tempo.rates (p.2.1 0) (p.2.2 ^ 2))
    (s.song.rate p + p.2.2 ^ 2 * p.2.1 1) (p.2.2 ^ 2)

variable {s}

lemma Notes.star [Sheet.PoleAPI] {p} (h : s.Notes p) (hd : p.2.1 3 = 1)
    (he : Held (gi (s.fabric p)) (s.song.sheet p)) : s.Star p := by
  have v := h.seed.star hd h.pos.ne'
  have eq : Steer.rates p = Tempo.rates (p.2.1 0) (p.2.2 ^ 2) := by
    funext i; fin_cases i <;> rfl
  rw [eq] at v
  exact v.laws.congr (steady_back .i h.smooth.fst.css)
    (fun t x hx => (area_open.eventually_mem (he.inRegion t x hx)).mono
      (fun _ hz => s.same p hz))

/-- Small steering amplitude on the marked face. -/
structure Theme (s : Rehearsal) (p : Steer.Par) (q : Hy Steer.Par) : Prop where
  zero : p ∈ zeroFace
  near : Near (𝓝 p) q
  notes : Ev (s.Notes q)
  face : Ev (q.2.1 3 = 1)

namespace Theme

variable {p : Steer.Par} {q : Hy Steer.Par} (t : Theme s p q)
include t

lemma slope : Near (𝓝 0) (s.slope q) := by
  rw [← s.zero_slope t.zero]
  exact (s.cd_slope.continuous.tendsto p).comp t.near

lemma fabric :
    TendsCOn 3 uf (fun _ => s.fabric q) (s.stage p.1).g X := by
  rw [← s.zero_fabric t.zero]
  exact ((s.seed t.zero).station.of_le (s.three.trans s.budget)).fst.tends_near t.near

lemma before : Echoes s p.1 (s.fabric q) (s.song.sheet q) where
  equipped := t.notes.mono fun h => h.equipped_before
  css := t.notes.mono fun h => h.seed.css
  channel := fun z _ =>
    tendsCOn_back (by decide) (t.fabric.of_le (by decide)) .i z trivial
  sheet := by
    rw [← s.zero_sheet t.zero]
    exact fun z hz => (s.cont_sheet (s.seed t.zero) z hz).reindex t.near

lemma round [Sector.API] : Ev (Sector.Round s.i.hall.ρ (s.song.g q)) := by
  have hb : Ev (Base (s.fabric q) ∧ Echo 1 (s.fabric q)) :=
    t.notes.mono fun h => ⟨h.equipped_before.base, h.seed.station.fst.echo⟩
  exact (Sector.transfer_round_fixed s.small Nat.one_pos hb
    (s.view p.1).base (s.prepared.dusk p.1).round
    (fun z hz => tendsCAt_met ((t.fabric z hz).of_le (by decide)))).mono
      fun h => s.round_rear h

variable [Sheet.GentleTransferAPI] [Sheet.PoleAPI]

lemma star : Ev (s.Star q) := by
  filter_upwards [t.notes, t.face, t.before.held] with _ h f e
  exact h.star f e

lemma rear : Echoes s p.1 (s.song.g q) (s.song.sheet q) where
  equipped := t.notes.mono fun h => h.equipped
  css := t.star.mono fun h => Sheet.Star.css h
  channel z hz := (t.before.channel z hz).congr
    ((tendsto_snd.eventually (area_open.mem_nhds hz)).mono (fun _ hz => s.same _ hz))
    (EventuallyEq.refl ..)
  sheet := t.before.sheet

end Theme

/-! ## Combining geometric inputs for the marked members -/

variable (s)

def Cone (q) := Sector.Cone s.i.hall.ρ s.i.hall.rule s.i.hall.locus 0.203 (s.song.g q)

def Pin (q) := Sector.Pin s.i.hall.ρ s.i.hall.locus 0.203 (s.song.g q)
  (s.song.sheet q) (gi (s.song.g q))

def Marking (q) := Marked s.i.hall s.song.sheet q (s.song.g q) (s.song.rate q)

variable {s}

variable [Optics.API] [Sheet.GentleTransferAPI] [Sheet.PoleAPI]

lemma Theme.pin {p : Steer.Par} {q : Hy Steer.Par} (t : Theme s p q) {ξ : Hy ℝ}
    (h : Ev ((s.song.sheet q).Arena (gi (s.song.g q)) (Cyl.shift 1) Sector.R ξ)) :
    Ev (s.Pin q) := by
  have hp : Near (𝓝[>] 0) (s.slope q) :=
    tendsto_nhdsWithin_iff.mpr ⟨t.slope, t.notes.mono fun n => n.slope.1⟩
  refine Optics.pin s.i.hall.δ s.small hp t.fabric ?_ t.rear.window
    (s.view p.1).base (s.prepared.dusk p.1).pin
  filter_upwards [t.notes, h, t.rear.held] with _ n a held
  have hn : 2 ≤ s.l := le_trans (by decide) (s.three.trans s.budget)
  exact ⟨rfl, n.equipped_before.base, n.seed.station.fst.echo,
    (n.seed.station.of_le hn).fst.isCd, n.base,
    fun t x => le_trans (by norm_num) (held.band t x).1.le, _, a⟩

variable [Sector.API] [TubeAPI] [FlashAPI]

lemma Theme.marking {p : Steer.Par} {q : Hy Steer.Par} (t : Theme s p q)
    (cone : Ev (s.Cone q)) : Ev (s.Marking q) := by
  have u := t.rear
  have openings : Ev (∀ ξ, (s.song.sheet q).Gentle (gi (s.song.g q)) (-1) ξ →
      s.i.hall.Openings (s.song.g q) (s.song.sheet q)) := by
    refine ev_forall.mpr fun ξ => ev_imp.mpr fun h => ?_
    have a := u.arena h
    filter_upwards [cone, t.pin a, t.round, u.sector a, u.release, u.equipped]
      with _ cone pin round sector release eq
    have gate := eq.base.gate eq.live (cap := 0.202) (by constructor <;> norm_num)
    exact ⟨round, sector.1, sector.2,
      Sector.Cone.shrink cone gate (by norm_num) (s.small.trans (by norm_num)),
      Sector.Pin.shrink pin gate (by norm_num) (Sector.Base.zone_before s.valid (by norm_num)),
      release⟩
  filter_upwards [t.star, t.notes, u.held, openings] with _ star n held openings
  exact ⟨star, s.cont_sheet n.seed, held, openings⟩

variable (s)

/-- Near a zero-amplitude setting we settle the markings, provided
the sector optics have been secured through the (stretched) neck. -/
theorem marking {p} (hp : p ∈ zeroFace) :
    ∀ᶠ q in 𝓝 p, s.Notes q → q.2.1 3 = 1 → s.Cone q → s.Marking q :=
  eventually_iff_near.mpr fun _ h => ev_imp.mpr fun n => ev_imp.mpr fun f =>
    ev_imp.mpr fun c => Theme.marking (p := p) ⟨hp, h, n, f⟩ c

end Rehearsal
end

/-!
## Calibration and synthesis

We can now complete the assembly for `MelodyAPI`. First fix the
instrument for tuning. The scale is large and then the tolerance
small, so that fitting these models buys not just tunability but
the flashing signals.

The optics theorem supplies us with that fit as well as elementary
geometry and the sector optics of the stretched neck. The local
analysis then shows that all our model requirements are met for
small enough amplitudes.
-/

open Cyl Geometry World World.Signal Render Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Instrument

variable (i : Instrument)

structure Lens (J : ℕ) (K : ℝ) : Prop where
  factor : 1000 ≤ i.C
  width : 100 * K ≤ i.C
  tol : 0 < i.τ
  flash {d c g} : c ∈ Icc 0.2 0.3 → Tuning.Fits i.τ J (i.model d c) i.C g →
    ∀ {p}, p ∈ Tuning.box →
    SteadyMetric (g p) → Geometry.Setup (g p) rim stop →
    (∀ r ∈ Icc 0.112 0.203, K ≤ |i.C * (r - 0.17)| → Geometry.Radial (g p) r) →
    HasFlash (g p) 0.137 0.183

theorem calibrate [FlashLensAPI] (K : ℝ) (hall : Hall)
    {creased : Bool} {J : ℕ} {γ H δ : ℝ} {model : ℝ → ℝ → Neck}
    (book : Optics.Book γ H δ creased model) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ τ in 𝓝[>] 0, Lens ⟨model, C, τ, hall⟩ J K := by
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop (100 * K),
    FlashLensAPI.lens H K] with C factor width h
  obtain ⟨ε, hp, lens⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hp] with τ ht
  refine ⟨factor, width, ht.1, ?_⟩
  intro d c g hc fit p hbox steady setup radial
  obtain ⟨μ, hμ, value⟩ := fit.value hbox
  refine lens ((book.page d).valid _ hc) _ hbox.1 _
    ((abs_le.mpr hbox.2).trans (by norm_num)) steady setup ?_ μ hμ ?_
  · intro z hz shoulder
    have r : rad (sp z) ∈ Icc 0.112 0.203 :=
      Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) hz
    rw [Neck.X, neg_mul, abs_neg] at shoulder
    exact radial _ r shoulder z rfl
  · intro x hx
    have hx' := Icc_subset_Icc (by norm_num : (0.159:ℝ) ≤ 0.16)
      (by norm_num : (0.18:ℝ) ≤ 0.181) hx
    obtain ⟨a, ha, hv⟩ := value (tx 0 x) (by simpa [shell])
    exact ⟨a, ha, hv.trans_lt ht.2⟩

end Instrument

/-!
### A reusable preparation interface

Given an optical book, large scale and then small tolerance, we can
turn *any* successful steering (at required grades) into a melody.
Retain the stretch relation so one may also give extra control of
stations if working with a strengthened steering theorem. No tuning
conclusion yet: this applies beyond the exact pin setup.
-/

@[expose] public section
namespace Workshop

/-- Relation between steering and final stations. Also records that just
before stretching we had gas regularity, and that the stretch was in
its smooth regime. At zero detuning records the fit with precise clock. -/
structure Stretch (i : Instrument) (J : ℕ) (S : ℝ → Stage)
    (F : Steer.Family) (m : Melody) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : Steer.Par => Optics.ratio i.C (S p.1) p.2.2)
  seed (p) : m.seed p = (Optics.rear i.C (S p.1) p.2.2).seed (F.station p)
  ample (a) : ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] 0, ∀ w ∈ Steer.box,
    Optics.ratio i.C (S z.1) z.2 ∈ Ioo 0 1 ∧ GasReg (cut 0.206) 1 (F.station (z.1, w, z.2))
  fit (a) : ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] 0, ∀ d e, |d| ≤ 1/2 → |e| ≤ 1 → ∀ s ∈ Icc (0 : ℝ) 1,
    Optics.ExactFit i.τ J (i.model d (S z.1).coef) i.C s (z.2 ^ 2)
      (ge (m.g (z.1, knobs d e (s, 0), z.2)))

/-- For the given calibration, we can set a steering order l. For all
large stage orders n and small ε, we can prepare the exact stages,
design, and continuous steering tolerance η. If the steering succeeds,
a melody results: the marking, flash, room and anchor data and geometric fit
are all guaranteed at their respective budgets. -/
def Recipe (k J : ℕ) (i : Instrument) : Prop :=
  i.hall.Valid ∧ ∃ l, k ≤ l ∧ coreLevel ≤ l ∧
    ∀ᶠ n in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ, ∃ W : Stage.Show δ ε n,
      Steer.Excellent W ∧
      let D := Optics.blueprint i.model (fun a => (W.stage a 0).coef)
      Steer.Spec n D ∧ ∃ η, Continuous η ∧ (∀ a, 0 < η a) ∧
        ∀ F, Steer.Steered l W D η F →
          ∃ m : Melody, m.Valid i k J ∧ Stretch i J (fun a => W.stage a 0) F m

class API : Prop where
  prepare (k J : ℕ) (high : 24 ≤ J) (budget : J + 5 ≤ k) :
    ∃ ρ rule γ, γ ∈ Ioc (0 : ℝ) 1 ∧
      ∀ {H δ creased model}, Optics.Book γ H δ creased model →
        ∀ᶠ C in atTop, ∀ᶠ τ in 𝓝[>] 0, Recipe k J ⟨model, C, τ, ⟨ρ, rule, δ⟩⟩

end Workshop
end

/-! ### Performance -/

namespace Rehearsal
open SmoothBranching.Extensions

variable (s : Rehearsal)

/-- Local tests (analytic, room, markings), still assuming elementary geometry
and the sector-cone test as needed. -/
def Check (p : Steer.Par) : Prop :=
  Base (s.song.g p) → s.Notes p ∧ HasRoom (ge (s.song.g p)) ∧
    (p.2.1 3 = 1 → s.Cone p → s.Marking p)

variable [RoomAPI]
variable [Optics.API] [Sheet.GentleTransferAPI] [Sheet.PoleAPI]
  [Sector.API] [TubeAPI] [FlashAPI] [Damping.TransferAPI] [UpgradeAPI]

lemma check (a) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, ∀ w ∈ Steer.box, s.Check (p.1, w, p.2) := by
  refine Steer.isCompact_box.eventually_all fun w hw => ?_
  let l := (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) ×ˢ 𝓝 w
  have t : Tendsto (fun p => (p.1.1, p.2, p.1.2)) l (𝓝 (a, w, (0:ℝ))) :=
    (tendsto_fst.comp tendsto_fst).prodMk_nhds
      (tendsto_snd.prodMk_nhds ((tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds))
  have z : (a, w, 0) ∈ zeroFace := ⟨hw, rfl⟩
  obtain ⟨_, _, _, meet⟩ := s.meets
  filter_upwards [t.eventually (s.notes z), t.eventually (s.marking z),
    t.eventually (meet.room s.W s.pos_factor hw),
    (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with p n m room pos base
  have h := n pos base
  exact ⟨h, room pos h.equipped_before.base base h.equipped.cd, m h⟩

/-- Output of the optical modeling theorem. -/
abbrev Run (J : ℕ) (K a l : ℝ) :=
  Optics.Run J s.i.hall.ρ s.i.hall.rule s.i.hall.δ K s.i.C s.i.τ s.i.model (s.stage a) l
    (fun w => s.fabric (a, w, l))

lemma stretch {J : ℕ} {K} (ready : ∀ a, ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, s.Run J K p.1 p.2) :
    Workshop.Stretch s.i J s.stage s.F s.song where
  smooth := s.cd_slope
  seed _ := rfl
  ample a := by
    filter_upwards [ready a, s.check a] with p r check w hw
    have n := (check w hw (r.base w hw)).1
    exact ⟨n.slope, n.tune.reg⟩
  fit a := by
    filter_upwards [ready a] with _ r d e hd he using (r.fits d e hd he).2

variable [CurvatureAPI] [Gas.CoreAPI] [Rechart.RegAPI] [Caps.API] [Exact.API]

theorem complete {J : ℕ} {K} (lens : s.i.Lens J K)
    (ready : ∀ a, ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, s.Run J K p.1 p.2) :
    s.song.Valid s.i s.k J where
  rate := s.cd_κ.continuous
  pos a := (s.view a).double.κ_pos
  tiny := s.W.tiny
  cost := s.drift
  ample a := by
    filter_upwards [ready a, s.check a] with p r check d e hd he
    have hc := (s.view p.1).curvature
    have fit := (r.fits d e hd he).1
    refine ⟨fun t ht => ?_, _, hc, fit⟩

    -- Stretch and use the local tests.
    have w := Optics.knobs_mem_box hd he ht
    obtain ⟨n, room, mark⟩ := check _ w (r.base _ w)
    have flash := lens.flash hc fit ht (steady_back .e n.smooth.fst.css)
      n.equipped.e (r.radial _ w)
    exact ⟨n.smooth, n.tuned, flash, room, fun _ h => r.shoulder lens.width w h,
      fun h _ => n.anchor J h, fun h hs =>
        mark h (r.cone _ w h (hs.trans (by norm_num)))⟩

end Rehearsal

/-! ## Choice of budgets and tolerances -/

lemma Steer.Steered.meets {δ ε : ℝ} {n k : ℕ} {W : Stage.Show δ ε n}
    {D : Steer.Design} {η : ℝ → ℝ} {F : Steer.Family} (v : Steer.Steered k W D η F)
    {J : ℕ} (hk : J + 10 ≤ k) :
    Optics.Meets J (fun a => W.stage a 0) D η (fun p => (F.station p).1) where
  seed a w hw := by
    have hc : Continuous (fun p : ℝ × V 4 => (p.1, p.2, (0:ℝ))) := by fun_prop
    filter_upwards [(hc.tendsto (a, w)).eventually (v.eventually a w hw)] with p h
    exact congrArg Prod.fst (h.base rfl)
  reg a w hw := ((v.eventually a w hw).self_of_nhds.station.of_le hk).fst
  reading := ⟨k, hk, _, v.reading⟩

public theorem makeWorkshop [Optics.API] [Sheet.GentleTransferAPI] [Sheet.PoleAPI]
    [Sector.API] [TubeAPI] [FlashAPI] [Damping.TransferAPI] [UpgradeAPI]
    [CurvatureAPI] [Gas.CoreAPI] [Rechart.RegAPI] [Caps.API] [Exact.API]
    [EAlg.GeometryAPI] [Linear.DensityAPI] [FlashLensAPI]
    [Stages] [RoomAPI] : Workshop.API where
  prepare k J high budget := by
    -- Aperture choices, independent of steering.
    obtain ⟨δ, hd, shows⟩ := Stages.exists_show
    obtain ⟨ρ, ok, gap, pos, base, geometry⟩ := Exact.stage hd
    let γ := min (gap / 8) 1
    have he : 8 * γ ≤ gap := by linarith [show γ ≤ gap / 8 from min_le_left ..]
    refine ⟨ρ, ok, γ, ⟨lt_min (by positivity) zero_lt_one, min_le_right ..⟩, ?_⟩

    -- Calibration against any supplied book.
    intro H width creased model book
    let hall : Hall := ⟨ρ, ok, width⟩
    have hv : hall.Valid :=
      { base with compact := Neck.isCompact_locus width, band := fun _ => Neck.locus_radius }
    obtain ⟨K, -, frequent⟩ := Optics.plan (J := J) base book he
    filter_upwards [frequent, Instrument.calibrate (J := J) K hall book] with C optics lenses
    filter_upwards [lenses] with τ lens
    let i : Instrument := ⟨model, C, τ, hall⟩

    -- Steering budget, exact stages at high order.
    let l := max coreLevel (k + 10)
    have kl : k ≤ l := by unfold l; omega
    refine ⟨hv, l, kl, le_max_left .., ?_⟩
    filter_upwards [eventually_ge_atTop (2*k + 200), prepare] with n caps prep
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 0.000001), prep, geometry]
      with ε low prep geo
    obtain ⟨W⟩ := shows ε low n (by omega)
    have d := prep W (fun a =>
      geo (W.valid_zero a) (W.m_eq a 0) (W.δ_eq a 0) (W.ε_eq a 0))

    -- Design tolerance; rehearsal successfully concludes.
    obtain ⟨spec, η, cont, pos', finish⟩ :=
      optics W (by omega) (fun a => (d.dusk a).wall) τ lens.tol
    refine ⟨δ, W, d.excellent, spec, η, cont, pos', fun F result => ?_⟩
    have meets := result.meets (J := J) (by unfold l; omega)
    let s : Rehearsal :=
      ⟨k, l, n, by omega, kl, le_max_left .., caps, i, hv,
        lens.factor, δ, ε, gap, W, d, F, result.drift.continuous, result.eventually,
        _, _, _, meets⟩
    have ready := finish _ meets
    exact ⟨s.song, s.complete lens ready, s.stretch ready⟩

/-! ### Tuning -/

public theorem makeMelodyAPI [Workshop.API] [Tuning.ScheduleAPI] [Steer.API]
    [TubeAPI] [Lor.PathTheory] : MelodyAPI where
  prepare creased k J high budget := by
    obtain ⟨ρ, ok, γ, hg, plans⟩ := Workshop.API.prepare k J high budget
    obtain ⟨H, δ, model, book, twins, same, pinned⟩ := Optics.exists_book hg creased J

    -- Fix scale and tolerance for preparation, tuning and any encore.
    obtain ⟨C, large, recipes⟩ :=
      ((eventually_ge_atTop (10^4 * H)).and (plans book)).exists
    obtain ⟨σ, hs, tune⟩ := ((book.page 0).family pinned).tolerance high large
      (show (0:ℝ) < 0.5 by norm_num)
    have small : ∀ᶠ τ in 𝓝[>] 0, τ ∈ Ioc 0 σ := Ioc_mem_nhdsGT hs
    have hC : 0 < C := by linarith [(book.page 0).size]
    obtain ⟨τ, rich, ht, hall, l, -, -, plans⟩ :=
      ((Encore.rich (J := J) book twins hC ⟨ρ, ok, δ⟩).and (small.and recipes)).exists
    let i : Instrument := ⟨model, C, τ, ⟨ρ, ok, δ⟩⟩
    have valid : i.Valid creased J := by
      refine ⟨hall, fun {d} h g U ctr => tune g U ?_, rich⟩
      rw [← same d h]
      exact { ctr with fits := fun a =>
        let ⟨c, hc, fit⟩ := ctr.fits a
        ⟨c, hc, fit.mono ht.2⟩ }

    -- Steer at the prescribed tolerance.
    obtain ⟨n, prep, ε₀, ep, steer⟩ := (plans.and (Steer.API.steer l)).exists
    have box : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT ep
    obtain ⟨ε, size, δ', W, excellent, spec, η, cont, pos, finish⟩ := (box.and prep).exists
    obtain ⟨F, result⟩ :=
      steer ε size W excellent (spec.of_le (Nat.sub_le ..)) cont pos
    obtain ⟨m, success, -⟩ := finish F result
    exact ⟨i, m, valid, success⟩

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeWorkshop SmoothBranching.Sphere.makeMelodyAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
