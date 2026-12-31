module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Head
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

open scoped Names

open_stabilization_methods

/-!
# Launching drums

Cd3, Cf, Hj2, Xp2. Preparation of single probing packets. A pose is
fixed and a route chosen for the incoming and outgoing construction.

* Given the central seed, we form actual longitudinal pulses and use
  their envelopes to seed WKB rows in each required direction.
* We record probe playback facts for these tapes, including support
  by page incidence near the red ray.
* The WKB family read in comoving coordinates agrees, up to small
  drift, with the principal page playback of these tapes in both
  base and variation. This uses the limiting chart on page labels;
  see `chair`, `stream`.

A `Drum` is a single packet (fields, page, plus some of the inputs and
intermediate objects), including one voice-tag. Thus it relates to two
rows: one for each real component of the variation. We can have a finite
family of tags, sharing the very same base packet. There is also a null
voice, useful when we want no tags.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "Z" => V 4
variable {e : Cal.Env} {r : Rig e} {a : Route r}

/-! ## A voice, with its musical assumptions -/

abbrev Rig.o [Tracks] (r : Rig e) (v : Voice) := v.song r.τ

def Rig.slope (r : Rig e) (v : Voice) : ℝ → ℝ :=
  fun t => Real.exp (v.ν * r.τ.rates.κ * t)

def Rig.dir [Tracks] (r : Rig e) (v : Voice) (w : ℂ) : Dir e.θ :=
  ⟨r.o v w, v.ν⟩

structure Right [Tracks] (r : Rig e) (N : ℕ) (v : Voice) : Prop extends Voice.OK v r.τ N where
  turf : e.θ.Valid
  plays : r.s.Wind v.z (v.tag e.θ r.s.tape) (r.o v)
  input (w) : WInput .base r.τ r.M.lo (r.o v w) (r.slope v)

namespace Right

variable [Tracks] {N : ℕ} {v : Voice} (h : Right r N v)
include h

lemma rates (w : ℂ) : (r.o v w).rates = 0 :=
  congrArg (fun p : Cx Drive => (p w).rates) h.plays.1

lemma z : v.z ≠ 0 :=
  norm_pos_iff.mp (by rw [h.rate]; exact Real.exp_pos _)

lemma alpha : 0 < e.θ.α := by upar at h.turf.tower

lemma min_ν : -(0.01 * e.θ.α) ≤ v.ν :=
  le_trans (by upar at h.turf.tower) h.lower

lemma max_ν : v.ν ≤ e.θ.B := h.upper.trans (by upar at h.turf.tower)

lemma depth_le : v.m.depth ≤ e.θ.μ := by
  have : e.θ.B ≤ e.θ.μ := by upar at h.turf.tower
  have := h.depth
  omega

lemma step (k : ℤ) : ‖v.z ^ k‖ = r.slope v (k * r.τ.P) := by
  rw [norm_zpow, h.rate, ← Real.rpow_intCast, ← Real.exp_mul, Rig.slope,
    mul_assoc, mul_comm r.τ.P]

lemma tune [Stage] [Cusp.Engine] [Gear.Climate] [RegularityAPI] [TailAdapterAPI]
    (g : r.SetUp) (w : ℂ) : r.Tuned (r.dir v w) :=
  g.tune (lt_of_lt_of_le (by linarith [h.alpha]) h.min_ν) (h.rates w) (h.input w)

lemma singleton :
    Packet.Music r.s r.M ⟨N,1,fun _ => v⟩ :=
  ⟨fun _ => h.toOK, fun _ => h.plays, fun _ => h.input⟩

end Right

def mute : Voice := ⟨1,0,0,0⟩

lemma mute_tag (θ : Turf) (p : Page) : mute.tag θ p = 0 := by
  simp [mute, Voice.tag, Voice.word]

lemma mute_song [Tracks] {θ : Turf} (τ : Take θ) : mute.song τ = 0 := by
  simp [Voice.song, Voice.drive, mute_tag]

lemma mute_right [Tracks] [StateAPI] (hθ : e.θ.Valid) (hk : 0 ≤ r.τ.rates.κ) (N : ℕ) :
    Right r N mute where
  rate := by simp [mute]
  lower := by unfold mute; dsimp; upar at hθ.tower
  upper := by unfold mute; dsimp; positivity
  depth := by simp [mute]; upar at hθ.tower
  nonneg := by simp [mute,Weyl.Mono.order]
  order := by simp [mute,Weyl.Mono.order]
  turf := hθ
  plays := by
    rw [Rig.o,mute_song,mute_tag]
    refine ⟨by simp, by simp, fun w => ?_⟩
    change r.τ.Plays 0
    exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact st_valid.zero_mem⟩

  input w := by
    rw [Rig.o,mute_song, show r.slope mute = 1 by funext t; simp [Rig.slope,mute]]
    change WInput _ _ _ 0 1
    exact .of_periodic (.of_forall hk) (.of_forall (Submodule.zero_mem _))
      (.of_forall (map_zero _)) (by simp only [map_zero]; exact st_valid.evValid.zero)
      (.of_forall rfl) (.const ‖(0 : Song e.θ).rates‖) .zero

/-! ## Drum data -/

abbrev ScreenC := Fin 2 → ℂ
abbrev EnvFn := ℝ → V 3 → ScreenC

/-- Projection of a complex wave; parameter is phase and/or scaling. -/
def listen (u : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (u • ContinuousLinearMap.id ℝ ℂ)

structure Face where
  q : Hy (Cx Page)
  base : EnvFn
  n : Hy ℕ
  f : Hy Wave

structure Accent where
  tag : Bool → EnvFn
  df : Hy (Cx Wave)

structure Drum {e : Cal.Env} {r : Rig e} (_a : Route r) extends Face, Accent where
  v : Voice
  cost : ℕ
  target : ScreenC

namespace Drum

variable (d : Drum a)

abbrev price : Hy ℝ := K ^ d.cost

/-- Tapes for the real probe at projection u. -/
def p (u : ℂ) : Hy (ℤ → Page) := fun _ => Page.long e.θ (d.q u)

def dp (u : ℂ) : Hy (Cx (ℤ → Page)) :=
  Cx.map Drive.tape (Drive.wind d.v.z (d.v.tag e.θ (d.p u 0)))

lemma dp_apply [UIdx] (u w : ℂ) (k : ℤ) :
    d.dp u w k = d.v.tag e.θ (d.p u 0) (w * d.v.z ^ k) := rfl

lemma dp_zero [UIdx] (u w : ℂ) :
    d.dp u w 0 = d.v.tag e.θ (d.p u 0) w := by rw [dp_apply, zpow_zero, mul_one]

def env (b : Bool) : Hy EnvFn :=
  fun s x => d.base K⁻¹ x + s • (d.price • d.tag b K⁻¹ x)

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Rig.pageMap (r : Rig e) (l : V 3) : V 3 :=
  r.σ (l 0, sp l)

def row [Tracks] (b : Bool) : Row r where
  dir := r.dir d.v (pole b)
  gap := a.gap
  cost := d.cost
  seed := fun s => d.env b s ∘ r.pageMap
  n := d.n

def symbol (b : Bool) : Mat 2 2 :=
  d.v.symbol d.cost r.center (grad r.ink r.center) (pole b)

structure Prepared : Prop where
  support [UIdx] (u : ℂ) : tsupport (d.q u) ⊆ a.boxlet
  size (u : ℂ) (k : ℕ) : Weyl.size k (d.q u) ≲[poly] 1
  base : Pulse.Envelope a.boxlet d.base
  tag (b) : Pulse.Envelope a.boxlet (d.tag b)
  center : d.base 0 =ᶠ[𝓝 r.center] fun _ => d.target
  chief (b i) : d.tag b 0 r.center i =
    Complex.I ^ d.cost * ∑ j, (d.symbol b i j : ℂ) * d.target j
  wave [UIdx] (u : ℂ) (x) : Weyl.Dv e.θ.L (d.p u 0) x =
    fanout (listen u) (Focus.tone (r.ink x) • d.base K⁻¹ x)
  dwave [UIdx] (u : ℂ) (b x) : Weyl.Dv e.θ.L (d.dp u (pole b) 0) x =
    fanout (listen u) (Focus.tone (r.ink x) • (d.price • d.tag b K⁻¹ x))

structure OK [Cusp.Engine] [Gear.Climate] [Tracks] : Prop extends d.Prepared where
  route : a.Valid
  vocal : Vocal r.s r.τ r.M
  right : Right r d.cost d.v
  wide (b) : a.Wide (d.row b)
  ray (b) : a.Ray (d.row b) d.f
  tagged : a.Tag d.row d.v.z d.f d.df

/-- Drum assembly notation. -/
def put (a : Route r) (N : ℕ) (x : ScreenC) (H : Face) (v : Voice) (B : Accent) :
    Drum a := ⟨H,B,v,N,x⟩

lemma env_zero [UIdx] (b) : d.env b 0 = d.base K⁻¹ := by ext1; simp [env]

lemma same [Tracks] [UIdx] (d' : Drum a) (e : d.toFace = d'.toFace) (b b' : Bool) :
    (d.row b).amp 0 = (d'.row b').amp 0 ∧ (d.row b).light = (d'.row b').light :=
  Row.same rfl (by simp only [row, env_zero, e]) (by simp only [row, e])

/-! ## Pulse preparation -/

variable {d}

lemma cutoff (x : V 3) {R : ℝ} (h : 0 < R) :
    ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall x R ∧
      f =ᶠ[𝓝 x] 1 := by
  let b y := 2 - 2 * (rad (y - x))^2 / R^2
  have hb : ContDiff ℝ ∞ b := by simp only [b,rad_sq,dotProduct]; fun_prop
  refine ⟨_, Real.smoothTransition.contDiff.comp hb,
    closure_minimal ?_ Metric.isClosed_closedBall, ?_⟩
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (norm_le_rad _).trans (le_of_not_gt fun e =>
      hy (Real.smoothTransition.zero_of_nonpos ?_))
    rw [show b y = 2 - _ from rfl, sub_nonpos, le_div_iff₀ (by positivity)]
    gcongr
  · exact (hb.continuous.continuousAt.eventually
      (le_mem_nhds (show 1 < b x by norm_num [b]))).mono
      (fun _ => Real.smoothTransition.one_of_one_le)

lemma listen_tone [UIdx] (u : ℂ) (ψ : V 3 → ℝ) (x) (b : ScreenC) (j) :
    fanout (listen u) (Focus.tone (ψ x) • b) j =
      (u * Pulse.exp ψ K x * b j).re := by
  change (u * (_ * _)).re = _
  rw [← mul_assoc, Focus.tone, Complex.ofReal_mul, mul_comm _ Complex.I, ← mul_assoc]
  rfl

lemma prepare [Tracks] (g : a.Valid) (N : ℕ) (x : ScreenC) :
    ∃ q base, ∀ v : Voice, Right r N v →
      ∃ tag, ∀ n f df, (put a N x ⟨q,base,n,f⟩ v ⟨tag,df⟩).Prepared := by
  obtain ⟨c,cd,cs,ce⟩ := cutoff r.center g.small_pos
  let s y := c y • x
  have cs' : tsupport s ⊆ a.boxlet :=
    (tsupport_smul_subset_left _ (fun _ => x)).trans cs
  have cp : tsupport s ⊆ r.page := fun _ h => (g.boxlet (cs' h)).1
  obtain ⟨q,hq⟩ := Pulse.exists_good e.θ (a := s) (cd.smul contDiff_const)
    ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) cs')
    (fun _ h => g.solid.ink_cd (cp h)) (fun _ h => (g.solid.ink_pos (cp h)).ne')
  obtain ⟨b,hb,b0,we⟩ := hq.wave
  have center : s =ᶠ[𝓝 r.center] fun _ => x :=
    ce.mono fun _ h => by simp [s,h]
  have widen {t : EnvFn} (ht : Pulse.Envelope (tsupport s) t) :
      Pulse.Envelope a.boxlet t := ⟨ht.cd, fun _ _ h => ht.off _ _ (mt (@cs' _) h)⟩

  refine ⟨q K, b, fun v h => ?_⟩
  choose t ht t0 dwe using fun j =>
    hq.tag v N (pole j) h.depth_le h.nonneg h.order
  refine ⟨t, fun _ _ _ => ⟨?_, ?_, widen hb, fun j => widen (ht j),
    (EventuallyEq.of_eq b0).trans center, ?_, ?_, ?_⟩⟩
  · intro _ u
    refine closure_minimal (fun y hy => cs' ?_) Metric.isClosed_closedBall
    exact by_contra fun h => hy (hq.off _ _ _ h)
  · intro u k
    obtain ⟨C,hC⟩ := hq.bound k u
    refine .trans (.of_le (.of_forall (Weyl.size_nonneg ..))
      (.of_forall (hC K (le_max_of_le_left (by norm_num))))) ?_
    ugrow [K_poly.pow k]
  · intro j i
    simpa only [center.self_of_nhds] using! t0 j r.center i
  · intro _ u y; funext i; rw [listen_tone]; exact we K March.K_pos u y i
  · intro _ u j y
    rw [dp_zero, smul_comm, map_smul]
    funext i; rw [Pi.smul_apply, listen_tone]; exact dwe j K March.K_pos u y i

lemma top_K : Near atTop K :=
  near_atTop.mpr fun c => (huge_K c (.const _)).mono le_of_lt

lemma inv_K : Near (𝓝 0) K⁻¹ :=
  top_K.map tendsto_inv_atTop_zero

namespace Prepared

variable (h : d.Prepared)
include h

lemma env_jet (b) {x : Hy (V 3)} {x₀} (hx : Near (𝓝 x₀) x) :
    TJetAt .base d.price 1 (d.env b) x := by
  have c : AllJetAt .base 1 (fun (_ : V 3) => K⁻¹) x :=
    .const (by
      have := near_zero_iff.mp inv_K
      ugrow [this])
  have m := c.prodMk (.of_near contDiffAt_id hx)
  exact TJetAt.linearize
    (m.comp_left (.of_near h.base.cd.contDiffAt (inv_K.prodMk hx)))
    ((m.comp_left (.of_near (h.tag b).cd.contDiffAt (inv_K.prodMk hx))).const_smul .rfl)

variable (g : a.Valid)
include g

omit h in
lemma pageMap {l : V 3} (hl : (l 0, sp l) ∈ r.f.tags) :
    ContDiffAt ℝ ∞ r.pageMap l :=
  ContDiffAt.comp (f := fun y : V 3 => (y 0, sp y)) l (g.solid.paged.σ_cd hl)
    ((show ContDiffAt ℝ ∞ (fun y : V 3 => y 0) l from by fun_prop).prodMk contDiff_sp.contDiffAt)

variable [Tracks]

lemma narrow (b) : (d.row b).Narrow a.p.width := by
  refine .of_forall ?_
  intro i y hy hw
  have tag : Label.unpack y ∈ r.f.tags := hy.1.trans (by norm_num)
  have n : r.pageMap (sp y) ∉ a.boxlet := fun he =>
    hw.not_gt ((g.solid.paged.ofPage_σ tag) ▸ (g.boxlet he).2)
  filter_upwards [continuous_snd.continuousAt.eventually
    ((pageMap g tag).continuousAt.eventually
    (Metric.isClosed_closedBall.isOpen_compl.eventually_mem n))] with z hz
  change d.env b z.1 (r.pageMap z.2) = 0
  rw [env, h.base.off _ _ hz, (h.tag b).off _ _ hz]; simp

lemma good (b) (t : r.Tuned (d.row b).dir) :
    (d.row b).march.Good := by
  refine ⟨(t.works g.gap.1).good, fun x hx => ?_⟩
  obtain ⟨l,hl,j⟩ := (r.f.compact_labels g.solid.core.width_pos 2).exists_near
    (x := Label.unpack x) (hx.mono fun hy => hy.1.le)
  have js : Near (𝓝 (tx l.1 l.2)) (sp x) := by
    have m : Near (𝓝 (tx l.1 l.2)) (tx (sp x 0) (sp (sp x))) :=
      j.map (txCLE 2).continuous.continuousAt
    simpa only [tx_sp] using m
  have c := pageMap g (l := tx l.1 l.2) (by
    simp only [tx_zero, sp_tx, Prod.mk.eta]
    exact (show r.f.size l ≤ 2 from hl).trans_lt (by norm_num))

  refine ((TJetAt.stationary (.of_near c js)).comp_left
    (h.env_jet b (js.map c.continuousAt))).mono_w ?_
  exact .of_le (.of_forall (pow_nonneg March.K_pos.le _))
    (.of_forall (le_add_of_nonneg_left (Real.exp_pos _).le))

lemma wide (b) (t : r.Tuned (d.row b).dir) (hn : Near atTop d.n)
    (k : (d.row b).march.Ready d.n) : a.Wide (d.row b) :=
  ⟨_,le_rfl,⟨t,g.gap.1,h.good g _ t,hn,k⟩,h.narrow g b,
   g.waist.trans (g.width_lt.trans (g.order.2.2.2.trans (by norm_num))),
   g.early⟩

end Prepared

/-! ## Joint launch -/

section

variable [Stage] [Cusp.Engine] [Gear.Climate] [Tracks]
  [RegularityAPI] [TailAdapterAPI] [RetAPI] [Focus.FadesAPI]

theorem launch {ι : Type} [Finite ι] (i₀ : ι)
    (g : r.SetUp) (t : a.Valid) (N : ℕ) (x : ScreenC)
    (v : ι → Voice) (h : ∀ i, Right r N (v i)) :
    ∃ H, ∀ i, ∃ B, (put a N x H (v i) B).OK := by
  obtain ⟨q,base,env⟩ := prepare t N x
  choose tag p using fun i => env _ (h i)
  let d i n := put a N x ⟨q,base,n,0⟩ (v i) ⟨tag i,0⟩
  obtain ⟨n,hn,rdy⟩ := March.Row.ready (fun k : ι × Bool => ((d k.1 0).row k.2).march)
    (fun k => (p ..).good t _ ((h k.1).tune g _))
  have wide i b : a.Wide ((d i n).row b) :=
    (p ..).wide t b ((h i).tune g _) hn (rdy (i,b))
  obtain ⟨f,ray,tagged⟩ := t.completes _ (wide i₀ false)
  refine ⟨⟨q,base,n,f⟩, fun i => ?_⟩
  have e (b : Bool) [UIdx] := ((d i n).same (d i₀ n) rfl b false).2
  obtain ⟨df,T⟩ := tagged _ (wide i) e _ (h i).z
  have R b : a.Ray ((d i n).row b) f :=
    ⟨by simp only [e]; exact ray.toOn, ray.echo, by simp only [e]; exact ray.transfer⟩
  exact ⟨⟨_,df⟩, p i n f df,t,g.vocal,h i,wide i,R,T⟩

variable [StateAPI]

theorem launch_music (g : r.SetUp) (t : a.Valid) {c}
    (h : Packet.Music r.s r.M c) (x : ScreenC) :
    ∃ H, (∃ B, (put a c.r x H mute B).OK) ∧
      ∀ i, ∃ B, (put a c.r x H (c.voice i) B).OK := by
  let v (i : Option (Fin c.n)) := i.elim mute c.voice
  have valid := g.vocal.base_on.valid
  have right : ∀ i, Right r c.r (v i)
    | none => mute_right valid t.solid.rates.κ_pos.le _
    | some i => ⟨h.ok i, valid, h.plays i, h.input i⟩
  obtain ⟨H,L⟩ := launch none g t _ x v right
  exact ⟨H,L none,fun i => L (some i)⟩

theorem launch_alone (g : r.SetUp) (t : a.Valid) (x : ScreenC) :
    ∃ d : Drum a, d.OK ∧ d.target = x := by
  obtain ⟨_,⟨_,h⟩,-⟩ := launch_music g t (c := Choir.empty)
    ⟨Choir.ok_empty _,fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ x
  exact ⟨_,h,rfl⟩

end

/-! ## Probe playback: support and size -/

open SmoothBranching.Weyl

lemma thick : Thick a.boxlet := by
  intro y hy
  rw [Route.boxlet, Metric.mem_closedBall, dist_eq_norm] at hy
  obtain ⟨s,hs,h⟩ := Thick.norm a.small (y - r.center) hy
  refine ⟨s,hs,fun t ht => ?_⟩
  rw [Route.boxlet, Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
  exact h t ht

variable [Cusp.Engine] [Gear.Climate] [Tracks]

namespace OK

variable (g : d.OK)
include g

lemma solid : r.Solid := g.route.solid

lemma sharp (b) : (d.row b).Sharp := (g.wide b).sharp

lemma cost_pos : 0 < r.deploy.cost := lt_trans (by norm_num) g.solid.tail.cost

lemma boxlet_page : a.boxlet ⊆ r.page :=
  fun _ h => (g.route.boxlet h).1

lemma box : a.boxlet ⊆ Page.box r.deploy.cost :=
  fun _ h => g.solid.paged.box (subset_closure (g.boxlet_page h))

lemma clears {q : Page} (h : tsupport q ⊆ a.boxlet) :
    Clears r.τ.rates r.M.lo q := by
  intro x hx
  have ratio := abs_le.mp (g.solid.paged.ratio (g.boxlet_page (h hx)))
  have hn : 0 ≤ r.τ.rates.rho (sp x) :=
    nonneg_of_mul_nonneg_right (by linarith [ratio.1,ratio.2])
      (sub_pos.mpr g.solid.tail.cost)
  refine le_trans ?_ ratio.1
  rw [← neg_mul]
  gcongr
  linarith [g.solid.setup.low]

lemma p_support [UIdx] (u k) : tsupport (d.p u k) ⊆ a.boxlet :=
  (Page.tsupport_long _ _).trans (g.support _)

lemma p_size (u : ℂ) (k : ℕ) : size k (d.p u 0) ≲[poly] 1 :=
  .trans (.of_le (.of_forall (size_nonneg ..)) (.of_forall (size_Dv ..))) (g.size _ _)

lemma depth (w) : (d.v.word w).depth ≤ e.θ.μ :=
  (WOp.depth_single ..).trans g.right.depth_le

lemma mom [UIdx] (u w) : Mom (d.v.word w).depth (d.p u 0) :=
  (mom_Dv ..).mono (g.depth w)

lemma dp_support [UIdx] (u w k) : tsupport (d.dp u w k) ⊆ a.boxlet :=
  closure_minimal
    (WOp.support_turn _ _ Metric.isClosed_closedBall thick (g.mom _ _)
      (subset_closure.trans (g.p_support _ _)))
    Metric.isClosed_closedBall

lemma dp_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [UIdx] (u w : ℂ) (j : ℤ),
      size k (d.dp u w j) ≤ C * ‖w‖ * size (k+2*e.θ.μ+3*e.θ.L) (d.p u 0) *
        r.slope d.v (j * r.τ.P) := by
  obtain ⟨C,hc,h⟩ := WOp.size_turn (Fin 2) (Fin 2) k e.θ.μ e.θ.L
  let f := d.v.word.toLinear.toContinuousLinearMap
  refine ⟨C * ‖f‖, by positivity, fun u w j =>
    (h _ _ (g.depth _) (g.mom _ _)).trans ?_⟩
  rw [mul_right_comm _ (size _ _), mul_assoc C ‖f‖, mul_assoc C (_*_), ← g.right.step,
    mul_assoc ‖f‖, ← norm_mul]
  have : 0 ≤ size (k+2*e.θ.μ+3*e.θ.L) (d.p u 0) := size_nonneg ..
  gcongr
  exact f.le_opNorm _

lemma dp_size (u w : ℂ) (k : ℕ) (j : Hy ℤ) :
    size k (d.dp u w j) ≲[poly] r.slope d.v (j * r.τ.P) := by
  obtain ⟨C,-,h⟩ := g.dp_bound k
  refine .trans (.of_le (.of_forall (size_nonneg ..)) (.of_forall (h ..))) ?_
  ugrow [g.p_size u (k+2*e.θ.μ+3*e.θ.L)]

lemma taped (u : ℂ) : Taped poly r.τ.rates r.M.lo 1 (d.p u) where
  box := ⟨_,g.cost_pos,.of_forall (fun j => (g.p_support _ j).trans g.box)⟩
  clears := .of_forall (fun j => g.clears (g.p_support _ j))
  size k _ _ := g.p_size u k

lemma dtaped (u w : ℂ) : Taped poly r.τ.rates r.M.lo
    (fun j _ => r.slope d.v (j * r.τ.P)) (d.dp u w) where
  box := ⟨_,g.cost_pos,.of_forall (fun j => (g.dp_support _ _ j).trans g.box)⟩
  clears := .of_forall (fun j => g.clears (g.dp_support _ _ j))
  size k j _ := g.dp_size u w k j

variable [ProbeAPI]

lemma estimates (u : ℂ) : Probe.Estimates poly r.τ r.M (d.p u) :=
  g.vocal.probe (g.taped u)

lemma destimates (u w : ℂ) :
    Probe.DEstimates poly r.τ r.M (r.slope d.v) d.v.ν (r.o d.v w) (d.p u) (d.dp u w) :=
  g.vocal.probe_song (g.taped u) (g.dtaped u w)
    ((g.right.input w).weaken (Budget.base_le _)) (.of_forall (g.right.rates _))
    (.of_forall ⟨g.right.min_ν,g.right.max_ν⟩) (.of_forall (fun _ => rfl))

end OK

/-! ## Probe playback: twist -/

def tape (d : Drum a) (u : ℂ) : Hy (Z → Ten ℝ) :=
  Probe.play r.τ (d.p u)

def dtapeG (d : Drum a) (u : ℂ) : Hy (Cx Field) :=
  Cx.map (((r.τ.tip.dplay₁ r.τ.cut r.τ.P).flip (d.p u)).comp Song.tip) (r.o d.v) +
    Cx.map (r.τ.tip.play r.τ.cut r.τ.P) (d.dp u)

def dtape (d : Drum a) (u : ℂ) : Hy (Cx (Z → Ten ℝ)) :=
  Cx.map (show Field →ₗ[ℝ] (Z → Ten ℝ) from ⟨⟨Ground.uncurry,fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (d.dtapeG u)

omit [Gear.Climate] in
lemma dtape_apply [UIdx] (u w : ℂ) :
    d.dtape u w = Probe.dplay r.τ (r.o d.v w) (d.p u) (d.dp u w) := rfl

namespace OK

variable (g : d.OK)
include g

lemma basic : r.τ.Basic := g.vocal.base_on.toBasic

lemma κ : 0 < r.τ.rates.κ := g.solid.rates.κ_pos

lemma κ_inv : |r.τ.rates.κ⁻¹ - e.θ.S| < 1 := by
  have h : |r.τ.rates.s - e.θ.Splan| < 0.01 := g.basic.reg.bright.near
  rw [Frame.Rates.s, Turf.Splan, abs_lt] at h
  rw [abs_lt]
  constructor <;> linarith [h.1,h.2]

lemma speed : |d.v.ν * r.τ.rates.κ| ≤ 1e-3 := by
  rw [abs_mul, abs_of_pos g.κ, ← le_div_iff₀ g.κ, div_eq_mul_inv, abs_le]
  upar at g.right.turf.tower [(abs_lt.mp g.κ_inv).1,g.right.min_ν,g.right.max_ν]

lemma period : 0 < r.τ.P := lt_of_lt_of_le zero_lt_one g.basic.one

lemma fed [UIdx] (u) : Cusp.Fed e.θ r.τ.P (d.p u) :=
  Cusp.fed_const g.cost_pos fun _ h => (g.box (g.p_support u 0 (subset_closure h))).1

lemma dfed [UIdx] (u w) : Cusp.Fed e.θ r.τ.P (d.dp u w) := by
  obtain ⟨C,hc,h⟩ := g.dp_bound (e.θ.S^4)
  refine ⟨_,g.cost_pos,C*‖w‖*size (e.θ.S^4+2*e.θ.μ+3*e.θ.L) (d.p u 0),
    fun j => ⟨fun _ h =>
    (g.box (g.dp_support u w j (subset_closure h))).1, (h ..).trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (size_nonneg ..))
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact g.speed)

lemma tip_shift (k : ℤ) : r.τ.tip.shift (k * r.τ.P) = r.τ.tip := by
  have p := g.basic.periodic
  rw [← zsmul_eq_mul, Cusp.Input.shift,
    funext (p.s.zsmul k), funext (p.u.zsmul k), funext (p.q.zsmul k)]

lemma tip_twist (w : ℂ) (k : ℤ) :
    (songTip (r.o d.v w)).shift (k * r.τ.P) = songTip (r.o d.v (w * d.v.z ^ k)) := by
  rw [← Test.shift_wind g.right.z g.right.plays]
  rfl

variable [Cusp.EmitAPI]

lemma tape_shift [UIdx] (u : ℂ) (k : ℤ) : Function.Periodic (d.tape u) (r.f.step k) := by
  intro x
  change Probe.play _ _ (x + tx (k * r.τ.P) 0) = Probe.play _ _ _
  rw [Probe.play, Ground.uncurry_apply, Pi.add_apply, sp_add, sp_tx, add_zero,
    tx_zero, ← Cusp.EmitAPI.shift g.basic.valid g.period (g.fed u) k
      (g.basic.reg.toWell.view (mem_univ _)), g.tip_shift]
  rfl

lemma tape_twist [UIdx] (u w : ℂ) (k : ℤ) (x : Z) :
    d.dtape u w (x + r.f.step k) = d.dtape u (w * d.v.z ^ k) x := by
  have e : (fun j => d.dp u w (j+k)) = d.dp u (w * d.v.z ^ k) := by
    funext j
    rw [dp_apply,dp_apply,add_comm,zpow_add₀ g.right.z,mul_assoc]
  rw [show r.f.step k = tx (k * r.τ.P) 0 from rfl, dtape_apply, dtape_apply, Probe.dplay,
    Ground.uncurry_apply, Pi.add_apply, sp_add, sp_tx, add_zero,
    tx_zero, ← Cusp.EmitAPI.dshift g.basic.valid g.period (g.fed u) (g.dfed u w) k
      (g.basic.reg.toWell.view (mem_univ _)), e,g.tip_shift,g.tip_twist]
  rfl

end OK

end Drum

/-! ## Playback support at the red ray -/

namespace Rig.Solid

variable (g : r.Solid)

include g

lemma slot (t) : (r.τ.frame t).OK := (g.built.ok.aligned.good t).ok

lemma coord : Continuous r.τ.view.coord := by
  have c : Continuous (Frame.unchart r.τ.frame) :=
    continuous_iff_continuousAt.mpr fun _ => (Frame.diff_unchart
      (g.built.ok.aligned.hasDerivAt _).differentiableAt (g.slot _)).continuousAt
  have e : sp ∘ Frame.unchart r.τ.frame = r.τ.view.coord := funext fun _ => sp_tx ..
  rw [← e]
  exact (contDiff_sp (m := 1)).continuous.comp c

lemma radius {x} (hx : x ∈ r.zone) : ‖sp x‖ ≤ 0.51 :=
  (norm_le_rad _).trans ((g.built.inside _ ((le_of_lt hx).trans (by norm_num))).le.trans
    (g.built.ok.small.le.trans (by norm_num)))

lemma coord_rewind (z : Z) :
    r.τ.view.coord (rewind r.τ z) = r.τ.rates.dil (z 0) * sp z := by
  change (r.τ.frame (z 0)).inv (sp _) = _
  rw [rewind,Function.comp_apply,Frame.Rates.roll, sub_zero, Frame.chart_tx, sp_tx]
  exact (g.slot _).inv_X _

lemma chart (x : Z) :
    Frame.chart r.τ.frame (tx (x 0) (r.τ.view.coord x)) = x :=
  Frame.chart_unchart (g.slot _)

lemma chart_dil (x : Z) :
    rewind r.τ (tx (x 0) (r.τ.rates.dil (-x 0) * r.τ.view.coord x)) = x := by
  rw [rewind,Function.comp_apply,Frame.Rates.roll,tx_zero,sp_tx,sub_zero,← mul_assoc]
  rw [← r.τ.rates.dil_add, add_neg_cancel,r.τ.rates.dil_zero, one_mul]
  exact g.chart x

lemma past {x : Hy (V 3)} {x₀} (hx : Near (𝓝 x₀) x) (hn : x₀ ≠ 0) {t : Hy ℝ}
    (h : ‖r.τ.rates.dil t * x‖ ≺ 1) : Near atBot t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hz : 0 < ‖x₀ i‖ := norm_pos_iff.mpr hi
  refine tendsto_atBot.mpr fun b => ?_
  let ε := Real.exp (b * r.τ.rates.speed i) * (‖x₀ i‖ / 2)
  filter_upwards [((hx.map (continuous_apply i).norm.continuousAt).mem
      (lt_mem_nhds (half_lt_self hz))),
    (near_zero_iff.mpr h).mem (gt_mem_nhds (show 0 < ε by unfold ε; positivity))]
    with k big sm
  by_contra! ht
  apply sm.not_ge
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [Pi.mul_apply, Frame.Rates.dil, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold ε
  have := g.rates.speed_pos i
  gcongr

end Rig.Solid
namespace Route.Valid

variable (g : a.Valid)
include g

lemma far_of_box {z : Hy Z} (h : ‖r.τ.view.coord (rewind r.τ z)‖ ≺ 1)
    (hz : Ev (sp z ∈ a.box)) : a.Far z := by
  obtain ⟨x,hx,b⟩ := (isCompact_closedBall ..).exists_near hz
  have hn : x ≠ 0 := fun e =>
    g.solid.paged.angle (g.box hx).1 (by rw [e]; rfl)
  simp only [g.solid.coord_rewind] at h
  exact ⟨g.solid.past b hn h,hz⟩

lemma reached {p : Hy (ℤ → Page)} (hs : Ev (∀ j, tsupport (p j) ⊆ a.boxlet))
    {x : Hy Z} (h : ‖r.τ.view.coord x‖ ≺ 1) (hr : Ev (Probe.reached r.τ p x)) :
    Ev (x ∈ r.f.tree a.width) := by
  obtain ⟨j,hj⟩ := ev_exists.mp hr
  let y : Hy Z := x - r.f.step j
  let z : Hy Z := tx (y 0) (r.τ.rates.dil (-y 0) * r.τ.view.coord y)
  have hz : Ev (sp z ∈ a.boxlet) := by
    filter_upwards [hj,hs] with i hj hs
    have t : -y 0 = j * r.τ.P - x 0 := neg_sub ..
    rw [sp_tx,t,g.solid.coord_sub]
    exact hs _ hj
  have h' : ‖r.τ.view.coord (rewind r.τ z)‖ ≺ 1 := by
    simp only [z,y,↓g.solid.chart_dil,g.solid.coord_sub]
    exact h

  have b := g.far_of_box h' (hz.mono fun hz => g.boxlet_box hz)
  filter_upwards [g.boxlet_read b.time hz] with i hb
  exact ⟨j, by rwa [g.solid.chart_dil] at hb⟩

lemma tree_nonred {x} (hx : x ∈ r.zone) (h : x ∈ r.f.tree a.width) : r.τ.view.coord x ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  rw [← g.solid.coord_sub x k]
  exact g.solid.not_red (g.berth hx k (r.f.skin_mono g.width_lt.le hk)).1

end Route.Valid

namespace Drum

variable [Cusp.Engine] [Gear.Climate] [Tracks]

structure Quiet [UIdx] (d : Drum a) (u : ℂ) (x : Z) : Prop where
  wave : d.f x = 0
  tag (w) : d.df w x = 0
  tape : d.tape u x = 0
  dtape (w) : d.dtape u w x = 0

namespace OK

variable [ProbeAPI]
variable {d : Drum a} (g : d.OK) {x : Hy Z}
include g

lemma quiet (u : ℂ) (hx : Ev (x ∈ r.zone)) (h : ‖r.τ.view.coord x‖ ≺ 1)
    (hn : Ev (x ∉ r.f.tree a.width)) : Ev (d.Quiet u x) := by
  have p : Ev (¬Probe.reached r.τ (d.p u) x) :=
    ev_not.mpr fun hr => ev_not.mp hn (g.route.reached (.of_forall (g.p_support u)) h hr)
  have b (w : ℂ) : Ev (d.dtape u w x = 0) := by
    have np : Ev (¬Probe.reached r.τ (d.dp u w) x) :=
      ev_not.mpr fun hr => ev_not.mp hn (g.route.reached (.of_forall (g.dp_support u w)) h hr)
    filter_upwards [hx,p,np,(g.destimates u w).reached] with i hx p np rch
    rw [dtape_apply]
    exact by_contra fun e => np ((rch _ (g.solid.radius hx) e).resolve_left p)
  filter_upwards [hx,hn,p,(g.estimates u).reached,b 1,b (-Complex.I),
    (g.ray false).support,g.tagged.support] with i hx hn p rch b c s t
  refine ⟨by_contra fun e => hn (s e).2, fun w => by_contra fun e => hn (t w e).2,
    by_contra fun e => p (rch _ (g.solid.radius hx) e), fun w => ?_⟩
  rw [pole_span _ w]
  simp [pole,b,c,-map_neg]

lemma quiet_red (u : ℂ) (hx : Ev (x ∈ r.zone)) (h : Ev (r.τ.view.coord x = 0)) :
    Ev (d.Quiet u x) := by
  refine g.quiet u hx ?_ ?_
  · refine near_zero_iff.mp ((Near.const _).congr ?_)
    filter_upwards [h] with i h; rw [h,norm_zero]
  · filter_upwards [hx,h] with i hx h t using g.route.tree_nonred hx t h

lemma quiet_off (u : ℂ) (hx : Ev (x ∈ r.zone)) (h : ‖r.τ.view.coord x‖ ≺ 1)
    (hr : Ev (r.τ.view.coord x ≠ 0)) (hn : Ev (x ∉ r.f.tree a.belt)) :
    Ev (∀ᶠ y in 𝓝 x, d.Quiet u y) := by
  have p : Ev (∀ y ∈ r.zone, ‖r.τ.view.coord y‖ < 2*‖r.τ.view.coord x‖ →
      y ∉ r.f.tree a.width → d.Quiet u y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun e =>
      ev_imp.mpr fun hn => g.quiet u hy ?_ hn
    refine Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) (e.mono le_of_lt)) ?_
    ugrow [h]
  filter_upwards [hx,hr,hn,p] with i hx hr hn p
  have d := g.solid.coord.norm.continuousAt.eventually
    (gt_mem_nhds (show ‖r.τ.view.coord x‖ < 2*‖r.τ.view.coord x‖ by linarith [norm_pos_iff.mpr hr]))
  filter_upwards [g.solid.zone_open.eventually_mem hx,d,
    g.route.off (g.solid.zone_field hx) hr hn] with y hy e h using p y hy e h

end OK
end Drum

/-! ## Exact meeting of principal heads on the limiting label chart -/

lemma fanout_send {I : Type} [Fintype I] (A : Matrix I (Fin 2) ℝ)
    (L : ℂ →L[ℝ] ℝ) (z : ℂ) (x : ScreenC) :
    fanout L (z • March.sendV A x) = A *ᵥ fanout L (z • x) := by
  ext i
  have e : March.sendV A x i = ∑ j, A i j • x j := by
    apply Complex.ext <;> simp only [Complex.re_sum, Complex.im_sum, Complex.smul_re,
      Complex.smul_im] <;> rfl
  change L (z • March.sendV A x i) = _
  rw [e, Finset.smul_sum, map_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm, map_smul]; rfl

lemma reroll (r : Frame.Rates) (z : Z) (t : ℝ) :
    sp (r.unroll t (r.roll 0 z)) = r.dil t * sp z := by
  funext i
  rw [sp_apply, r.unroll_apply, r.dil4_succ]

  rw [show r.roll 0 z 0 = z 0 from rfl, r.roll_apply, r.dil4_succ, sub_zero,
    ← mul_assoc, ← Pi.mul_apply, ← r.dil_add, sub_add_cancel]
  rfl

abbrev Rig.B₀ (r : Rig e) := r.f.B₀ r.τ 0

lemma route_head (g : a.Valid) {p : ℤ → Page} (h : ∀ j, tsupport (p j) ⊆ a.boxlet)
    {z : Z} (hz : sp z ∈ r.page) (J) :
    JP r.τ.rates r.τ.P J (fun k => Weyl.Dv e.θ.L (p k)) (r.τ.rates.roll 0 z) =
      (J (z 0) * r.τ.rates.msg (z 0)) *ᵥ Weyl.Dv e.θ.L (p 0) (sp z) := by
  rw [JP, tsum_eq_single 0]
  · rw [jp,Int.cast_zero,zero_mul,Frame.Rates.unroll_roll,sub_zero,
      Matrix.mulVec_mulVec]
    rfl
  intro k hk
  have s := Weyl.support_Dv Metric.isClosed_closedBall e.θ.L
    (subset_closure.trans (h k))
  have e : Weyl.Dv e.θ.L (p k) (r.τ.rates.dil (k * r.τ.P) * sp z) = 0 :=
    by_contra fun n => hk (g.solid.tail.unique k hz (g.boxlet (s n)).1).1
  rw [jp,reroll,e,Matrix.mulVec_zero,Matrix.mulVec_zero]

private lemma chair_deriv (A B : Matrix SymIx (Fin 2) ℝ) (x y : V 2) :
    HasDerivAt (fun s : ℝ => (A + s • B) *ᵥ (x + s • y))
      (B *ᵥ x + A *ᵥ y) 0 := by
  simp only [Matrix.mulVec_add]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have h (z : Ten ℝ) : HasDerivAt (fun s : ℝ => s • z) z 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
  simpa using!
    (((h (B *ᵥ x)).const_add (A *ᵥ x)).add
      ((h (A *ᵥ y)).add ((hasDerivAt_id' _).smul (h (B *ᵥ y)))))

namespace Drum

variable [Tracks]

/-- Principal probe head on the limiting label chart, including variation. -/
def chair (d : Drum a) (u : ℂ) (b : Bool) : Hy (ℝ → Z → Ten ℝ) :=
  fun s z => fanout (listen u) ((d.row b).march.head s (r.B₀ z))

namespace OK

variable [Cusp.Engine] [Gear.Climate] {d : Drum a} (g : d.OK)
include g

lemma chair_rule [UIdx] (u b) {z : Z} (hz : sp z ∈ r.page) (s : ℝ) :
    d.chair u b s z =
      let J := r.τ.tip.J (z 0)
      let dJ := r.τ.tip.dJ (songTip (r.o d.v (pole b))) (z 0)
      let L := r.τ.rates.msg (z 0)
      (J * L + s • (dJ * L)) *ᵥ (Weyl.Dv e.θ.L (d.p u 0) (sp z) +
        s • Weyl.Dv e.θ.L (d.dp u (pole b) 0) (sp z)) := by
  obtain ⟨h,e⟩ := Fleet.ofPage_spec hz
  have l : r.pageMap (sp (r.B₀ z)) = sp z :=
    (congrArg r.σ (Label.unpack_pack ..)).trans e
  have p : (d.row b).march.run.φ (r.B₀ z) = r.ink (sp z) := by
    exact ((g.solid.ink_σ h).symm.trans (congrArg r.ink e))
  dsimp only
  rw [chair,March.Row.head,Focus.modulate,March.Row.chief,p,fanout_send,
    g.wave,g.dwave, ← Matrix.smul_mul, ← Matrix.add_mul]
  rw [show (d.row b).march.b s (sp (r.B₀ z)) = d.env b s _ from rfl,l,
    env, smul_add, smul_comm _ s,map_add,map_smul _ s]
  rfl

lemma meeting [UIdx] (u b) {z : Z} (hz : sp z ∈ r.page) :
    d.chair u b 0 z = Probe.head r.τ (d.p u) (r.τ.rates.roll 0 z) ∧
      HasDerivAt (fun s => d.chair u b s z)
        (Probe.dhead r.τ (r.o d.v (pole b)) (d.p u) (d.dp u (pole b)) (r.τ.rates.roll 0 z)) 0 := by
  simp only [g.chair_rule u b hz, zero_smul, add_zero, Probe.head, Probe.dhead,Pi.add_apply,
    route_head g.route (g.p_support u) hz,
    route_head g.route (g.dp_support u (pole b)) hz]
  exact ⟨trivial, chair_deriv ..⟩

end OK
end Drum

/-! ## Drift from the limiting chart -/

private lemma drift
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w c b : Hy ℝ} {f g : Hy (Z → Z)} {x : Hy Z}
    {h : Hy (ℝ → Z → F)}
    (hf : AllJetAt poly 1 (fun y => f y - f x) x)
    (hg : AllJetAt poly 1 (fun y => g y - g x) x)
    (e : AllJetAt poly b (fun y => f y - g y) x)
    (hh : ∀ y : Hy Z, Ev (y ∈ segment ℝ (f x) (g x)) → TJetAt poly w c h y) :
    TJetAt poly w (b*c) (fun s y => h s (f y) - h s (g y)) x := by
  have l := (hh _ (.of_forall (left_mem_segment ..))).comp_centered (f := fun _ => f)
    (.stationary hf)
  have r := (hh _ (.of_forall (right_mem_segment ..))).comp_centered (f := fun _ => g)
    (.stationary hg)
  refine TJetAt.of_hasDeriv (l.sub r).cd
    ((e.comp_sub_centered hf hg fun _ hz => (hh _ hz).base).mono (by ugrow []))
    ((e.comp_sub_centered hf hg fun _ hz => (hh _ hz).tan).mono (by ugrow [])) ?_
  filter_upwards [l.ediff,r.ediff] with i L R
  filter_upwards [L,R] with y L R
  have a := (hasDerivAt_delta L).sub (hasDerivAt_delta R)
  exact a

abbrev Rig.fee (r : Rig e) (t : ℝ) : ℝ := r.d t ^ (0.4 * e.θ.α)
abbrev Rig.bulk (r : Rig e) (t : ℝ) : ℝ := r.d t ^ r.τ.rates.m
abbrev Rig.wage (r : Rig e) (v : Voice) (t : ℝ) : ℝ := 1 + r.slope v t

namespace Route.Valid

variable (g : a.Valid) {z : Hy Z}
include g

lemma fee_le (h : a.Far z) : Ev (r.fee (z 0) ≤ 1) := by
  have : 0 ≤ e.θ.α := by unfold Turf.α; positivity
  filter_upwards [((near_zero_iff.mpr (g.solid.tiny_iff.mpr h.time)).mem
    (ge_mem_nhds zero_lt_one))] with i hi
  exact Real.rpow_le_one (r.τ.rates.d_pos ..).le hi (by positivity)

lemma jet_B (h : a.Far z) :
    AllJetAt .base 1 (fun y => r.B y - r.B z) z := by
  have j := (g.read h).jet_B
  have t : AllJetAt .base 1 (fun y => (-z + y) 0) z :=
    ((AllJetAt.id (by simp; exact .zero)).comp_add_left (-z)).map
      (ContinuousLinearMap.proj 0)
  refine (((t.prodMk (j.sub (.const j.val))).map
    (txCLE 3).toContinuousLinearMap)).congr ?_
  refine .of_forall (.of_forall fun y => ?_)
  change _ = tx _ (sp (r.B y) - sp (r.B z))
  rw [← sp_sub, ← sub_eq_neg_add]
  exact (tx_sp _).symm

lemma jet_B₀ (h : a.Far z) :
    AllJetAt .base 1 (fun y => r.B₀ y - r.B₀ z) z := by
  have k : AllJetAt .base 1 (fun y => r.B y - r.B₀ y) z :=
    (g.read h).err_B.mono (.of_le
      (.of_forall (Real.rpow_nonneg (r.τ.rates.d_pos ..).le _)) (g.fee_le h))
  refine ((g.jet_B h).sub (k.sub (.const k.val))).congr
    (.of_forall (.of_forall fun y => ?_))
  change _ = r.B y - r.B z - ((r.B y - r.B₀ y) - (r.B z - r.B₀ z))
  rw [sub_sub_sub_comm,sub_sub_cancel,sub_sub_cancel]

lemma slide (h : a.Far z) {y : Hy Z} (s : Ev (y ∈ segment ℝ (r.B z) (r.B₀ z))) :
    Ev (y ∈ r.tray a.gap) ∧ Ev (y 0 = z 0) := by
  have e : Ev (y 0 = z 0) := by
    filter_upwards [s] with i hi
    obtain ⟨p,q,-,-,he,hey⟩ := hi
    rw [← hey]
    change p * z 0 + q * z 0 = _
    rw [← add_mul,he,one_mul]
  refine ⟨?_,e⟩
  obtain ⟨x,hx,hp,n,l⟩ := g.page_limit h
  have l₀ : Near (𝓝 (r.leaf x)) (Label.unpack (r.B₀ z)) :=
    n.map (g.solid.paged.ofPage_cd hp).continuousAt
  let L : Z →ₗ[ℝ] Label :=
    (txCLE 2).symm.toLinearMap.comp
      ((LinearMap.snd ℝ _ _).comp (txCLE 3).symm.toLinearMap)

  have yl : Near (𝓝 (r.leaf x)) (Label.unpack y) := by
    intro S hS
    change Ev (Label.unpack y ∈ S)
    obtain ⟨ε,he,t⟩ := Metric.mem_nhds_iff.mp hS
    filter_upwards [l.mem (Metric.ball_mem_nhds _ he),l₀.mem (Metric.ball_mem_nhds _ he), s]
      with i p q s
    exact t (((convex_ball _ ε).linear_preimage L).segment_subset p q s)
  have b := (g.box hx).2
  have hl : r.leaf x ∈ r.f.labels := b.trans (by norm_num)
  have c := g.solid.core.clock_cd 0 _ (g.solid.core.toLocalOK.label_time hl)
  let u := r.f.clock 0 (r.leaf x).1
  filter_upwards [e,
    (yl.map ((r.f.cd_size (m := ∞)).continuous.continuousAt)).mem
      (gt_mem_nhds (b.trans (by norm_num : (1:ℝ)<2))),
    ((yl.map continuous_fst.continuousAt).map c.continuousAt).mem
      (lt_mem_nhds (show u - 1 < u by linarith)),
    h.time.ev (eventually_lt_atBot (u-1-a.gap))] with i e b c t
  exact ⟨b,(lt_sub_iff_add_lt.mp (e.trans_lt t)).trans c⟩

end Route.Valid

namespace Drum

variable [Tracks]

abbrev flow (d : Drum a) (b : Bool) : Hy (ℝ → Wave) := (d.row b).march.signal d.n

abbrev leak (d : Drum a) (b : Bool) : Hy (ℝ → Wave) :=
  March.box (d.row b).deck.run (d.flow b)

def stream (d : Drum a) (u : ℂ) (b : Bool) : Hy (ℝ → Z → Ten ℝ) :=
  fun s z => fanout (listen u) (d.flow b s (r.B z))

def gutter (d : Drum a) (u : ℂ) (b : Bool) : Hy (ℝ → Z → Ten ℝ) :=
  fun s z => fanout (listen u) (d.leak b s (r.B z))

abbrev wage (d : Drum a) := r.wage d.v

lemma weight (d : Drum a) (b) (t : Hy ℝ) :
    (d.row b).march.weight t ≲[poly] d.wage t := by
  change r.slope d.v t + K ^ d.cost ≲[poly] 1 + r.slope d.v t
  exact .add (.of_le (.of_forall (Real.exp_pos _).le)
    (.of_forall (le_add_of_nonneg_left (by simp))))
      ((K_poly.pow d.cost).trans (by
        simp only [one_pow]
        exact .of_le (.of_forall (by simp))
          (.of_forall (le_add_of_nonneg_right (Real.exp_pos _).le))))

lemma M (d : Drum a) (b t) : (d.row b).march.run.M t = r.bulk t := by
  simp only [Rig.bulk, Rig.d, Frame.Rates.d_eq, sub_zero, ← Real.exp_mul,
    mul_comm (t * _) _, ← mul_assoc]
  rw [mul_right_comm]
  rfl

lemma gain (d : Drum a) (b t) : (d.row b).march.gain t = r.fee t * r.bulk t := by
  rw [March.Row.gain, M]
  simp only [Rig.fee, Rig.d, Frame.Rates.d_eq, sub_zero, ← Real.exp_mul]
  rw [mul_comm (t * _) _, ← mul_assoc, mul_right_comm]
  rfl

abbrev error (d : Drum a) : Hy ℝ := March.error d.n

namespace OK

variable [Cusp.Engine] [Gear.Climate] {d : Drum a} (g : d.OK) {z : Hy Z}
include g

lemma tray (h : a.Far z) : Ev (r.B z ∈ r.tray a.gap) :=
  (g.route.slide h (.of_forall (left_mem_segment ..))).1

variable [RetAPI]

lemma stream (u b) (h : a.Far z) :
    TJetAt poly (d.wage (z 0)) (r.bulk (z 0)) (d.stream u b) z := by
  have j := ((g.sharp b).ready.jet_signal (g.tray h)).mono_w (d.weight _ _)
  simp only [M] at j
  exact (j.comp_centered (f := fun _ => r.B)
    (.stationary ((g.route.jet_B h).mono_budget poly.base_le))).map _

lemma gutter (u b) (h : a.Far z) :
    TJetAt poly (d.wage (z 0)) (d.error * (r.fee (z 0) * r.bulk (z 0)))
      (d.gutter u b) z := by
  have j := ((g.sharp b).ready.residual (g.tray h)).mono_w (d.weight _ _)
  simp only [gain] at j
  exact (j.comp_centered (f := fun _ => r.B)
    (.stationary ((g.route.jet_B h).mono_budget poly.base_le))).map _

lemma chair_sub (u b) (h : a.Far z) :
    TJetAt poly (d.wage (z 0)) (r.fee (z 0) * r.bulk (z 0))
      (d.stream u b - d.chair u b) z := by
  have seg (y : Hy Z) (s : Ev (y ∈ segment ℝ (r.B z) (r.B₀ z))) :
      TJetAt poly (d.wage (z 0)) (r.bulk (z 0)) (d.flow b) y := by
    obtain ⟨t,e⟩ := g.route.slide h s
    have j := ((g.sharp b).ready.jet_signal t).mono_w (d.weight _ _)
    simp only [M] at j
    exact (j.mono_w (.of_abs_le (e.mono fun e => by rw [e]))).mono
      (.of_abs_le (e.mono fun e => by rw [e]))
  have j₀ := (g.route.jet_B₀ h).mono_budget poly.base_le
  have j := drift ((g.route.jet_B h).mono_budget poly.base_le) j₀
    ((g.route.read h).err_B.mono_budget poly.base_le) seg
  have c := ((g.sharp b).ready.signal_head
    (g.route.slide h (.of_forall (right_mem_segment ..))).1).mono_w (d.weight _ _)
  simp only [gain] at c
  have k := c.comp_centered (f := fun _ => r.B₀) (.stationary j₀)
  refine ((j.add k).map (fanout (listen u))).cong (.of_forall fun s x => ?_)
  change _ = fanout (listen u) (d.flow b s _ - d.flow b s _ + (d.flow b s _ - _))
  rw [sub_add_sub_cancel,map_sub]
  rfl

end OK
end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
