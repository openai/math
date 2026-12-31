module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailStudio
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

open scoped Names

open_stabilization_methods

/-!
# At the incoming end of the spool

Cd3, Cf, Hj2, Xp2. A packet and its playback, in a box in the past.
In comoving coordinates they agree well by WKB and playback theory.
They agree to much higher order modulo tiny errors by `Boost`,
using their equations; this is true also for the moving derivative.
Here we prove these estimates and read them in the Eulerian chart.

The main estimate at the past box in comoving coordinates is `Played.second`,
control of `bias` = WKB stream − playback, in the first-variation sense.
The bound has two terms: a high power of the longitudinal scale and a tiny
coefficient times a low power. `Hear` says what a moving field actually
represents in physical coordinates; we show there is no mismatch at all
between stream (resp. layer) and actual wave (resp. playback), accounting
for moving observation points in the variation. `echo_gutter` gives
the same for wave residuals (at a point). This together with the chart
calculus in `Studio` pays physical jet prices in this box.

To leave the box, we keep three traces: waveform, difference (wave minus
playback), residual. This is `staff` at base, `arm` for a variation, `bar`
for either. We propagate physical jet prices (value price only for
residuals) by linearity and twisted shifts.

`recording` is the result for points in the halo of the zone, excluding
the actual red ray but allowing arbitrary proximity to it. When close
to red, and inside the tree, we can find an echo back in the past box.
We use the prices established there. The twist can cost powers, but the
bounds still work with margin. Off the tree we are silent here.
And near ordinary points the untaxed prices and weak decay are immediate
from WKB and focus continuation, with possible finite echo.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open _root_.Set _root_.Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "Z" => V 4
variable {e : Cal.Env} {r : Rig e} {a : Route r}

local notation "δ" => Wedge.delta

/-! ## Equation calculus -/

section

variable (l : Z → LC SymIx ℝ) {f g : Z → Ten ℝ} {x : Z}

lemma op_eq (e : f =ᶠ[𝓝 x] g) : applyLC l f x = applyLC l g x :=
  congrArg (l x).resid
    (Prod.ext (Prod.ext e.self_of_nhds (funext fun _ => e.pd_eq))
      (funext fun i => funext fun j => e.pds_eq (l := [i,j])))

lemma op_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    applyLC l (f + g) x = applyLC l f x + applyLC l g x := by
  rw [applyLC, j2_add hf hg, ← LC.residL_apply, map_add]
  rfl

lemma op_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    applyLC l (f - g) x = applyLC l f x - applyLC l g x := by
  rw [eq_sub_iff_add_eq, ← op_add (f := f-g) l (hf.sub hg) hg, sub_add_cancel]

lemma op_smul (r : ℝ) : applyLC l (r • f) x = r • applyLC l f x := by
  rw [applyLC,j2_smul,← LC.residL_apply,map_smul]
  rfl

lemma dop {c : ℝ → Z → LC SymIx ℝ} {u : ℝ → Z → Ten ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (0,x))
    (hc : HasDerivAt (fun s => c s x) (l x) 0) :
    HasDerivAt (fun s => applyLC (c s) (u s) x)
      (applyLC (c 0) (δ u) x + applyLC l (u 0) x) 0 := by
  rw [add_comm]
  exact ((LC.residL ..).hasFDerivAt.comp_hasDerivAt _ hc).clm_apply (First.dj2 hu)

lemma op_roll (r : Frame.Rates) (hf : ContDiffAt ℝ 2 f (r.roll 0 x)) :
    applyLC (r.zLC 0 l) (f ∘ r.roll 0) x =
      r.d 0 (x 0) • applyLC l f (r.roll 0 x) := by
  rw [applyLC,Frame.Rates.zLC,LC.smul_resid,LC.resid_push]
  have h := j2_comp (x := r.roll 0 x)
    (u := f ∘ r.roll 0) (f := r.unroll 0)
  rw [Function.comp_assoc,show r.roll 0 ∘ r.unroll 0 = id from funext (r.roll_unroll _),
    Function.comp_id,r.unroll_roll] at h
  rw [← h (hf.comp x (r.contDiff_roll _).contDiffAt) (r.contDiff_unroll _).contDiffAt]
  rfl

end

/-! ## Decay powers -/

namespace Rig

variable (r : Rig e)

abbrev m := r.τ.rates.m

abbrev lo := r.m + 0.20 * e.θ.α
def hi (_r : Rig e) : ℝ := e.θ.S + 10^5 * (e.θ.B : ℝ)
def loss (_r : Rig e) := -(0.01 * e.θ.α)

/-- Variation tax. -/
abbrev tax (t : ℝ) := r.d t ^ r.loss

lemma d_pos (t) : 0 < r.d t := r.τ.rates.d_pos ..

lemma slope_pow (v t) : r.slope v t = r.d t ^ v.ν := by
  simp only [slope, d, Frame.Rates.d_eq, ← Real.exp_mul, sub_zero]
  rw [mul_comm _ v.ν,mul_comm t,← mul_assoc]

end Rig

namespace Drum

variable [Tracks]

abbrev alphaCost (d : Drum a) (t : ℝ) : Hy ℝ :=
  Boost.two d.error r.lo r.hi (r.d t)

variable [Cusp.Engine] [Gear.Climate]

/-- Also furnished with playback context. -/
structure Played (d : Drum a) : Prop extends d.OK where
  mix (w) : Studio.Mix r.τ r.M .base (r.o d.v w) (r.slope d.v)

lemma OK.played [RegularityAPI] [StationAPI] [MoldAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]
    {d : Drum a} (g : d.OK) : d.Played :=
  ⟨g,fun w => g.vocal.studio_mix (g.right.input w) (.of_forall (g.right.rates w))⟩

namespace Played

variable {d : Drum a} (g : d.Played) {z : Hy Z}
include g

lemma studio : Studio.Base r.τ r.M := (g.mix 1).toBase

lemma far (h : a.Far z) : Studio.Far r.τ r.M z :=
  (g.route.read h).far ((g.route.launch h).mono fun i => g.solid.inner i.1.1)

lemma pow_le (h : a.Far z) {p q : ℝ} (e : q ≤ p) :
    r.d (z 0) ^ p ≲[poly] r.d (z 0) ^ q :=
  .of_le (.of_forall (Real.rpow_nonneg (r.d_pos _).le _))
    (((near_zero_iff.mpr (g.far h).tiny).mem (ge_mem_nhds zero_lt_one)).mono
      fun i => Real.rpow_le_rpow_of_exponent_ge (r.d_pos _) i e)

lemma slope (h : a.Far z) :
    r.slope d.v (z 0) ≲[poly] r.tax (z 0) := by
  simp_rw [Rig.slope_pow]
  exact g.pow_le h g.right.min_ν

lemma wage (h : a.Far z) :
    d.wage (z 0) ≲[poly] r.tax (z 0) := by
  refine Budget.Bound.add ?_ (g.slope h)
  simpa only [Real.rpow_zero] using g.pow_le h (show r.loss ≤ 0 by
    unfold Rig.loss; linarith [g.right.alpha])

lemma m : |r.m - e.θ.S| ≤ 2 := by
  unfold Rig.m Frame.Rates.m Frame.Rates.s Frame.Rates.mean
  obtain ⟨a,b⟩ := abs_lt.mp g.κ_inv
  obtain ⟨c,d⟩ := g.studio.weights.α 0
  obtain ⟨e,f⟩ := g.studio.weights.α 1
  rw [abs_le]
  constructor <;> linarith

lemma lo_hi : r.lo ≤ r.hi := by
  unfold Rig.lo Rig.hi
  upar at g.right.turf.tower [(abs_le.mp g.m).2]

omit g [Tracks] [Cusp.Engine] [Gear.Climate] in
lemma high (t : Hy ℝ) :
    r.d t ^ r.hi ≲[poly] d.alphaCost t :=
  .of_le (.of_forall (Real.rpow_nonneg (r.d_pos _).le _))
    (.of_forall (le_add_of_nonneg_right
      (mul_nonneg (March.error_pos _).le (Real.rpow_nonneg (r.d_pos _).le _))))

omit g [Tracks] [Cusp.Engine] [Gear.Climate] in
lemma low (t : Hy ℝ) :
    d.error * r.d t ^ r.lo ≲[poly] d.alphaCost t :=
  .of_le (.of_forall (mul_nonneg (March.error_pos _).le (Real.rpow_nonneg (r.d_pos _).le _)))
    (.of_forall (le_add_of_nonneg_left (Real.rpow_nonneg (r.d_pos _).le _)))

/-! ## Reading band estimates -/

lemma wpure {w : Hy (ℝ → ℝ)} {p : ℝ} {f : Hy (Z → Ten ℝ)}
    (h : a.Far z) (hf : WPure poly (Studio.cone r.τ r.M) w p f) :
    AllJetAt poly (w (z 0) * r.d (z 0) ^ p) (f ∘ r.τ.rates.roll 0) z := by
  have v := g.studio.zoom.valid
  have e := (g.studio.zoomAt (g.far h)).domain
  let S := Studio.cone r.τ r.M
  by_cases hl : Ev (S.r.roll 0 z ∈ S.lower)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [hf.lower_germ v hl] with _ he
    exact (S.r.contDiff_roll (k := 0) 0).continuous.continuousAt.eventually he
  have b : Ev (S.r.roll 0 z ∈ S.band) := e.and (ev_not.mpr hl)
  have hv : S.Valid := ev_const.mp v.valid
  obtain ⟨x,_,_,n,_⟩ := g.route.page_limit h
  have eq : S.r.d 0 (z 0) ≐ S.ρ (sp (S.r.roll 0 z)) := by
    constructor
    · have e := (g.far h).scale
      simp_rw [View.ρ,g.studio.coord] at e
      exact e
    · simp_rw [hv.ρ_roll]
      obtain ⟨C,_,e⟩ := (n.map hv.continuous_ρ.continuousAt).bounded
      have : S.ρ (sp z) ≲ 1 := bound_one_iff.mpr ⟨C,e.mono le_of_lt⟩
      ugrow [this]
  have j := (v.roll_iff b eq).mpr (hf.band _ b)
  simp only [S, Frame.Rates.unroll_roll] at j
  exact j.mono (.mul .rfl (poly.of_bound
    (rpow_same eq (ev_d_pos ..) (v.rho_pos b) (.const _)).2))

end Played

abbrev backing (d : Drum a) (u : ℂ) : Hy (Z → Ten ℝ) :=
  Probe.aligned r.τ (d.p u) ∘ r.τ.rates.roll 0

abbrev singer (d : Drum a) (b : Bool) := r.o d.v (pole b)

abbrev dbacking (d : Drum a) (u : ℂ) (b : Bool) : Hy (Z → Ten ℝ) :=
  Probe.follow r.τ (d.singer b) (d.p u) (d.dp u (pole b)) ∘ r.τ.rates.roll 0

/-- First-order playback in the moving chart. -/
def layer (d : Drum a) (u : ℂ) (b : Bool) : Hy (ℝ → Z → Ten ℝ) :=
  fun s z => d.backing u z + s • d.dbacking u b z

def bias (d : Drum a) (u : ℂ) (b : Bool) : Hy (ℝ → Z → Ten ℝ) :=
  d.stream u b - d.layer u b

abbrev _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Rig.play (r : Rig e) :=
  r.τ.rates.zLC 0 r.τ.tip.alc

abbrev dplay (d : Drum a) (b : Bool) :=
  r.τ.rates.zLC 0 (r.τ.tip.dalc (songTip (d.singer b)))

namespace Played

variable {d : Drum a} (g : d.Played) {z : Hy Z}
include g

/-! ## Indicial model -/

omit g [Cusp.Engine] [Gear.Climate] [Tracks] in
lemma farther (h : Boost.FarBox r.center a.radius z) : a.Far z :=
  ⟨h.time,h.box.mono fun i => Metric.ball_subset_closedBall i⟩

lemma model :
    Boost.Model poly r.center a.radius r.τ.rates r.m (0.44 * e.θ.α)
      r.τ.tip.alc r.play where
  pos := g.κ
  gap := by have := g.right.alpha; positivity
  grows s t ht hs := by
    have h : a.Far (tx t r.center) :=
      ⟨ht,.of_forall (by intro; rw [sp_tx]; exact Metric.mem_closedBall_self g.route.radius_pos.le)⟩
    have j := (g.sharp false).works.good.grows (sp (r.B (tx t r.center))) s t
      ((g.tray h).mono fun y => by
        rwa [show tx t _ = _ from tx_sp (r.B (tx t r.center))]
      ) hs
    simp only [TailDeck.run,zero_smul,add_zero] at j
    exact j
  error _ hz := (g.studio.error (g.far (farther hz))).mono_budget poly.base_le
  rate _ hz := by
    have j := ((g.mix 1).nice (g.far (farther hz))).model.base
    simp only [Take.redOp_zero] at j
    exact j.mono_budget poly.base_le
  coeff z _ := by
    obtain ⟨w,h,n⟩ := g.studio.w_limit (z 0)
    refine ⟨.of_forall (mul_ne_zero (by norm_num) (g.studio.w_neg _).ne),?_⟩
    have j := ((g.mix 1).red_z z).base
    simp only [Take.redOp_zero] at j
    have l := (j.fst.apply 0).apply 1
    have cd : ContDiffAt ℝ ∞ (fun t => (-2 * t)⁻¹) w :=
      (contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero (by norm_num) h.ne)
    exact (l.comp_left (.of_near cd n)).mono_budget poly.base_le

lemma jet_dplay (b) (h : a.Far z) :
    AllJetAt poly (r.tax (z 0)) (d.dplay b) z := by
  have m := g.mix (pole b)
  have f := g.far h
  have j := (m.nice f).coeff.tan
  simp only [mul_one] at j
  refine ((j.mono_budget poly.base_le).mono (g.slope h)).congr ?_
  exact (m.play_deriv f.inside).mono fun e => e.mono fun _ d => d.deriv.symm

lemma overlap (b) (h : a.Far z) :
    Ev ((d.row b).deck.Overlap (r.B z) z) := by
  refine (g.sharp b).works.parameters.overlap (g.mix (pole b)) h.time ?_
  filter_upwards [g.tray h,(g.route.read h).map] with _ ht hx
  exact ((g.sharp b).works.point ht hx.symm).toChart

/-! ## Equations in the box -/

lemma fee_pow (h : a.Far z) :
    r.fee (z 0) * r.bulk (z 0) ≲[poly] r.d (z 0) ^ r.lo := by
  simp_rw [Rig.fee,Rig.bulk,← Real.rpow_add (r.d_pos _)]
  exact g.pow_le h (by unfold Rig.lo Rig.m; linarith [g.right.alpha])

section

variable [RetAPI]

lemma flow_cd (b) (h : a.Far z) :
    Ev (March.Twice (d.flow b) (r.B z)) :=
  ((g.sharp b).ready.jet_signal (g.tray h)).cd 2

lemma gutter_eq (u b) (h : a.Far z) :
    Ev (∀ᶠ p : ℝ × Z in 𝓝 (0,z), d.gutter u b p.1 p.2 =
      applyLC (r.τ.playLC (d.singer b) p.1) (d.stream u b p.1) p.2) := by
  filter_upwards [g.overlap b h,g.flow_cd b h] with _ o c
  have t : Tendsto (fun p : ℝ × Z => (p.1,r.B p.2)) (𝓝 (0,z)) (𝓝 (0,r.B z)) :=
    continuousAt_fst.prodMk_nhds (o.B_cd.continuousAt.tendsto.comp continuousAt_snd)
  filter_upwards [o.rechart,t.eventually (March.eventually_slice c)] with p l k
  rw [gutter,leak,March.box,emit_window _ _ k]
  have e := l.resid ((fanout (listen u)).contDiff.comp_contDiffAt _ k)
  rw [one_smul] at e
  exact e

lemma stream_eqs (u b) (h : a.Far z) :
    AllJetAt poly (d.alphaCost (z 0)) (applyLC r.play (d.stream u b 0)) z ∧
      AllJetAt poly (r.tax (z 0) * d.alphaCost (z 0))
        (applyLC r.play (δ (d.stream u b)) + applyLC (d.dplay b) (d.stream u b 0)) z := by
  have j := (((g.gutter u b h).mono_w (g.wage h)).mono
    ((Budget.Bound.mul .rfl (g.fee_pow h)).trans (low _)))
  refine ⟨j.base.congr ?_,j.tan.congr ?_⟩
  · filter_upwards [g.gutter_eq u b h] with _ e
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e] with y e
    simpa only [Take.playLC_zero] using! e.symm
  filter_upwards [g.gutter_eq u b h,(g.stream u b h).cd 3,
    (g.mix (pole b)).play_deriv (g.far h).inside] with _ e c p
  rw [Nat.cast_ofNat] at c
  filter_upwards [p,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((c.eventually (by decide)).and (eventually_eventually_nhds.mpr e))] with y p ⟨c,e⟩
  have l := (dop (d.dplay b) c p).congr_of_eventuallyEq (f₁ := fun s => d.gutter u b s y)
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e)
  rw [Take.playLC_zero] at l
  exact l.deriv.symm

end

lemma jet_d (h : a.Far z) : AllJetAt poly 1 (fun y => r.d (y 0)) z :=
  (jet_aff_exp (t := fun y : Z => y 0) ((jet_sub_id (z := z)).apply 0) 0 (.const r.τ.rates.κ)).mono
    (poly.of_bound (g.far h).tiny.bound)

lemma prom (h : a.Far z) :
    r.d (z 0) ^ (e.θ.prominence : ℝ) ≲[poly] d.alphaCost (z 0) :=
  (g.pow_le h (show r.hi ≤ _ from by
    unfold Rig.hi Turf.prominence; push_cast; linarith [Nat.cast_nonneg (α := ℝ) e.θ.B])).trans
      (high _)

omit g [Gear.Climate] in
lemma layer_zero [UIdx] (u b) : d.layer u b 0 = d.backing u :=
  funext fun _ => by rw [layer, zero_smul, add_zero]

omit g [Gear.Climate] in
lemma layer_deriv [UIdx] (u b y) :
    HasDerivAt (fun s => d.layer u b s y) (d.dbacking u b y) 0 := by
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0:ℝ)).smul_const (d.dbacking u b y)).const_add (d.backing u y)

omit g [Gear.Climate] in
lemma layer_tan [UIdx] (u b) : δ (d.layer u b) = d.dbacking u b :=
  funext fun y => (layer_deriv _ _ y).deriv

variable [ProbeAPI]

lemma layer_cd (u b) (h : a.Far z) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry (d.layer u b)) (0,z)) := by

  filter_upwards [(g.wpure h (g.estimates u).pure k).cd,
    (g.wpure h (g.destimates u (pole b)).pure k).cd] with _ c dc
  exact (c.comp (f := Prod.snd) (0,z) contDiffAt_snd).add
    (contDiffAt_fst.smul (dc.comp (f := Prod.snd) (0,z) contDiffAt_snd))

lemma layer_eqs (u b) (h : a.Far z) :
    AllJetAt poly (d.alphaCost (z 0)) (applyLC r.play (d.layer u b 0)) z ∧
      AllJetAt poly (r.tax (z 0) * d.alphaCost (z 0))
        (applyLC r.play (δ (d.layer u b)) + applyLC (d.dplay b) (d.layer u b 0)) z := by
  simp_rw [layer_tan,layer_zero]
  have c := g.estimates u
  have dc := g.destimates u (pole b)
  have v := g.studio.zoom.valid
  have e := (g.studio.zoomAt (g.far h)).domain
  have t := (r.τ.rates.contDiff_roll (k := 2) 0).continuous
  have cy := c.pure.cd v 2 _ e
  have dy := dc.pure.cd v 2 _ e
  simp only [Nat.cast_ofNat] at cy dy
  constructor
  · refine (((g.jet_d h).smul (g.wpure h c.wave)).mono ?_).congr ?_
    · simpa only [Pi.one_apply, one_mul] using g.prom h
    filter_upwards [cy] with _ c
    filter_upwards [t.continuousAt.eventually (c.eventually (by decide))] with y c
    exact op_roll _ _ c

  · refine (((g.jet_d h).smul (g.wpure h dc.wave)).mono ?_).congr ?_
    · simp only [one_mul]; exact (g.slope h).mul (g.prom h)
    filter_upwards [cy,dy] with _ c dc
    filter_upwards [t.continuousAt.eventually ((c.eventually (by decide)).and
      (dc.eventually (by decide)))] with y ⟨c,dc⟩
    simp only [Pi.add_apply, Function.comp_apply, smul_add]
    exact congrArg₂ (· + ·) (op_roll _ _ dc) (op_roll _ _ c)

variable [RetAPI]

/-! ## Bias: first accuracy, and wave equation -/

lemma first (u b) (h : a.Far z) :
    TJetAt poly (r.tax (z 0)) (r.d (z 0) ^ r.lo) (d.bias u b) z := by
  have p : Ev (∀ᶠ y in 𝓝 z, sp y ∈ r.page) :=
    (g.route.read h).through.mono fun e =>
      continuousAt_id.sp.eventually (g.solid.paged.isOpen.eventually_mem e)
  have x := g.wpure h (g.estimates u).head
  have y := g.wpure h (g.destimates u (pole b)).head
  have j := ((g.chair_sub u b h).mono_w (g.wage h)).mono (g.fee_pow h)
  refine TJetAt.of_hasDeriv ?_ ((j.base.sub (x.mono ?_)).congr ?_)
    (j.tan.sub (y.mono ?_)) ?_
  · intro k
    filter_upwards [(g.stream u b h).cd k, g.layer_cd u b h k] with _ c e
    exact c.sub e
  · simp only [Pi.one_apply,one_mul]
    exact g.pow_le h (by unfold Rig.lo Rig.m; linarith [g.right.alpha])
  · filter_upwards [p] with _ p
    filter_upwards [p] with y py
    simp only [bias, Pi.sub_apply, Function.comp_apply,(g.meeting u b py).1,
      layer_zero, sub_sub_sub_cancel_right]
  · simp_rw [Rig.slope_pow,Rig.tax,← Real.rpow_add (r.d_pos _)]
    exact g.pow_le h (by unfold Rig.lo Rig.m Rig.loss; linarith [g.right.alpha])
  · filter_upwards [p,j.ediff] with _ p e
    filter_upwards [p,e] with y py ey
    have l := (hasDerivAt_delta ey).sub ((layer_deriv (d := d) u b y).sub (g.meeting u b py).2)
    exact l.congr_of_eventuallyEq (.of_forall fun _ => by
      simp only [bias, Pi.sub_apply, sub_sub_sub_cancel_right])
omit [ProbeAPI] in
lemma tan_bias (u b) (h : a.Far z) :
    Ev (δ (d.bias u b) =ᶠ[𝓝 z] δ (d.stream u b) - d.dbacking u b) := by
  filter_upwards [(g.stream u b h).ediff] with _ e
  exact e.mono fun y ey =>
    ((hasDerivAt_delta ey).sub (layer_deriv (d := d) u b y)).deriv

lemma equation (u b) (h : a.Far z) :
    AllJetAt poly (d.alphaCost (z 0)) (applyLC r.play (d.bias u b 0)) z ∧
      AllJetAt poly (r.tax (z 0) * d.alphaCost (z 0))
        (applyLC r.play (δ (d.bias u b)) + applyLC (d.dplay b) (d.bias u b 0)) z := by
  obtain ⟨s,ds⟩ := g.stream_eqs u b h
  obtain ⟨l,dl⟩ := g.layer_eqs u b h
  simp only [bias, Pi.sub_apply,layer_zero,layer_tan] at l dl ⊢
  have x := (g.wpure h (g.estimates u).pure 2).cd
  have y := (g.wpure h (g.destimates u (pole b)).pure 2).cd
  have cs := ((g.stream u b h).base 2).cd
  have cy := ((g.stream u b h).tan 2).cd
  simp only [Nat.cast_ofNat] at x y cs cy
  refine ⟨(s.sub l).congr ?_,(ds.sub dl).congr ?_⟩
  · filter_upwards [cs,x] with _ c x
    filter_upwards [c.eventually (by decide),x.eventually (by decide)] with y c x
    exact op_sub _ c x

  · filter_upwards [g.tan_bias u b h,cs,x,cy,y] with _ e c x p y
    filter_upwards [eventually_eventually_nhds.mpr e,c.eventually (by decide),
      x.eventually (by decide),p.eventually (by decide),y.eventually (by decide)]
      with v e c x p y
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    exact congrArg₂ (· + ·) ((op_eq _ e).trans (op_sub _ p y)) (op_sub _ c x)
end Played
end Drum

/-! ## Audibility in physical coordinates -/

abbrev Audio := Z → Ten ℝ

namespace Drum

variable [Tracks]

def audio (d : Drum a) (u : ℂ) : Hy Audio :=
  fanout (listen u) ∘ d.f

def daudio (d : Drum a) (u : ℂ) : Hy (Cx Audio) :=
  Cx.map {
    toFun := fun v => fanout (listen u) ∘ v
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' c v := by
      funext x
      simp only [Function.comp_apply,Pi.smul_apply, RingHom.id_apply]
      rw [map_smul]
  } d.df

/-- Reading a comoving family in the Eulerian chart. -/
def read (d : Drum a) (b : Bool) (f : ℝ → Audio) : ℝ → Audio :=
  fun s => f s ∘ r.τ.playIn (d.singer b) s

structure Hear (d : Drum a) (b : Bool) (f : ℝ → Audio) (F G : Audio)
    (z : Z) : Prop where
  cd : ContDiffAt ℝ 3 (Function.uncurry (d.read b f)) (0,rewind r.τ z)
  base : d.read b f 0 =ᶠ[𝓝 (rewind r.τ z)] F
  tan : δ (d.read b f) =ᶠ[𝓝 (rewind r.τ z)] G

lemma Hear.sub {d : Drum a} {b} {f f' F F' G G' z}
    (h : d.Hear b f F G z) (h' : d.Hear b f' F' G' z) :
    d.Hear b (f - f') (F - F') (G - G') z where
  cd := h.cd.sub h'.cd
  base := h.base.sub h'.base
  tan := by
    refine EventuallyEq.trans ?_ (h.tan.sub h'.tan)
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      ((h.cd.eventually (by decide)).and (h'.cd.eventually (by decide)))]
      with y ⟨c,c'⟩
    exact ((hasDerivAt_delta (c.differentiableAt (by decide))).sub
      (hasDerivAt_delta (c'.differentiableAt (by decide)))).deriv

namespace Played

variable [Cusp.Engine] [Gear.Climate]
variable {d : Drum a} (g : d.Played)
include g

lemma spins (b t) : r.τ.Spins (d.singer b) 3 0 t :=
  ((g.mix (pole b)).smooth_spin t).of_le (by decide)

lemma pre (b z) : r.τ.playIn (d.singer b) 0 (rewind r.τ z) = z := by
  rw [← r.τ.playOut_zero (d.singer b)]
  exact Take.playIn_out (g.spins b _).ok

lemma post (b x) : rewind r.τ (r.τ.playIn (d.singer b) 0 x) = x := by
  rw [← r.τ.playOut_zero (d.singer b)]
  exact Take.playOut_in (g.spins b _).ok

lemma cont : Continuous (rewind r.τ) :=
  continuous_iff_continuousAt.mpr fun z => by
    rw [← r.τ.playOut_zero (d.singer false)]
    exact (g.spins false (z 0)).out_cd.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)

lemma cd_read {f : ℝ → Audio} {z} (b) (c : ContDiffAt ℝ 3 (Function.uncurry f) (0,z)) :
    ContDiffAt ℝ 3 (Function.uncurry (d.read b f)) (0,rewind r.τ z) :=
  ContDiffAt.comp (g := Function.uncurry f) (0,rewind r.τ z)
    (by simpa only [Function.uncurry, g.pre] using c)
    (contDiffAt_fst.prodMk (g.spins b _).in_cd)

def move (d : Drum a) (b : Bool) (z : Z) :=
  tx 0 (((songTip (d.singer b)).frame (z 0)).X (sp (r.τ.rates.roll 0 z)))

omit g [Cusp.Engine] [Gear.Climate] in
lemma motion (b z) : HasDerivAt (fun s => r.τ.playOut (d.singer b) s z) (move d b z) 0 := by
  have e (s) : r.τ.playOut (d.singer b) s z = rewind r.τ z + s • move d b z := by
    simp only [Take.playOut,Frame.chart,Take.varFrame,rewind,Function.comp_apply,
      Pi.add_apply,Pi.smul_apply,move]
    rw [← tx_smul,← tx_add,mul_zero,add_zero,(Frame.Slot.lin_X _).map_add,
      (Frame.Slot.lin_X _).map_smul]
    rfl
  simpa only [e,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (move d b z)).const_add
    (rewind r.τ z)

lemma moving {f : ℝ → Audio} {b z}
    (c : ContDiffAt ℝ 3 (Function.uncurry (d.read b f)) (0,rewind r.τ z)) :
    δ f z = δ (d.read b f) (rewind r.τ z) +
      fderiv ℝ (d.read b f 0) (rewind r.τ z) (move d b z) := by
  have h := motion (d := d) b z
  have v := delta_apply (f := d.read b f) (by
    rw [Take.playOut_zero]; exact c.differentiableAt (by decide)) h.differentiableAt
  rw [h.deriv,Take.playOut_zero] at v
  refine (v.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (g.spins b _).left]
    with s e
  exact (congrArg (f s) e).symm

lemma silent {f F G b z} (h : d.Hear b f F G z)
    (hF : F =ᶠ[𝓝 (rewind r.τ z)] 0)
    (hG : G =ᶠ[𝓝 (rewind r.τ z)] 0) :
    f 0 =ᶠ[𝓝 z] 0 ∧ δ f =ᶠ[𝓝 z] 0 := by
  have u := h.base.trans hF
  constructor
  · filter_upwards [g.cont.continuousAt.eventually u] with y e
    rwa [read,Function.comp_apply,g.pre] at e
  filter_upwards [g.cont.continuousAt.eventually ((eventually_eventually_nhds.mpr u).and
    (h.tan.trans hG)),(tendsto_const_nhds.prodMk_nhds g.cont.continuousAt).eventually
    (h.cd.eventually (by decide))] with y ⟨a,b⟩ c
  rw [g.moving c,b,EventuallyEq.fderiv_eq a]
  simp

variable {z : Hy Z}

lemma hear_layer [ProbeAPI] (u b) (h : a.Far z) :
    Ev (d.Hear b (d.layer u b) (d.tape u) (d.dtape u (pole b)) z) := by
  filter_upwards [g.layer_cd u b h 3] with _ c
  have j := g.cd_read b c
  have e : d.read b (d.layer u b) 0 = d.tape u := by
    funext x
    rw [read,layer_zero]
    exact congrArg (d.tape u) (g.post b x)
  refine ⟨j, EventuallyEq.of_eq e, ?_⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (j.eventually (by decide))] with x cx
  obtain ⟨y,rfl⟩ : ∃ y, rewind r.τ y = x := ⟨_,g.post b x⟩
  have m := g.moving cx
  rw [layer_tan,e] at m
  exact (add_right_cancel m).symm

omit g [Gear.Climate] [Cusp.Engine] in
lemma read_stream [UIdx] (u b s) :
    d.read b (d.stream u b) s = (fanout (listen u) ∘ d.flow b s) ∘ (d.row b).deck.ζ s := by
  rw [TailDeck.ζ_eq]
  rfl

variable [RetAPI]

lemma zeta_flow (b) (h : a.Far z) :
    Ev (March.Twice (d.flow b) ((d.row b).deck.ζ 0 (rewind r.τ z))) := by
  simp_rw [(g.sharp b).works.ζ_zero]
  exact g.flow_cd b h

lemma hear_stream (u b) (h : a.Far z) :
    Ev (d.Hear b (d.stream u b) (d.audio u) (d.daudio u (pole b)) z) := by
  filter_upwards [(g.stream u b h).cd 3,g.route.launch h,g.zeta_flow b h,
    (g.ray b).ticket,(g.tagged.on_pole b).ticket] with _ c l f t v
  have cd := (g.sharp b).chart_cd (k := 2) l.2.1 f
  have e : ∀ᶠ x in 𝓝 (rewind r.τ z),
      (∀ s, d.read b (d.stream u b) s x = fanout (listen u) ((d.row b).field s x)) ∧
      d.f x = (d.row b).light x ∧ d.df (pole b) x = (d.row b).dlight x := by
    filter_upwards [(g.sharp b).gate_open.eventually_mem l.2.1,
      g.solid.berth_open.eventually_mem l.1,
      (continuous_apply 0).continuousAt.eventually (ge_mem_nhds l.2.2)] with x hx a y
    exact ⟨fun s => by rw [(d.row b).field_gate hx,read_stream]; rfl,
      t _ a y, v _ a y⟩

  refine ⟨g.cd_read b c, ?_,?_⟩
  · filter_upwards [e] with x h
    rw [h.1,audio,Function.comp_apply,h.2.1]
    rfl
  filter_upwards [e,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (cd.eventually (by decide))] with x h c
  have v := (fanout (listen u)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_delta (c.differentiableAt (by decide)))
  change _ = fanout (listen u) (d.df (pole b) x)
  rw [h.2.2]
  exact (v.congr_of_eventuallyEq (.of_forall h.1)).deriv

omit g [Tracks] [Cusp.Engine] [Gear.Climate] [RetAPI] in
private lemma tick {f : ℝ → Z → Z} {x} (c : ContinuousAt (Function.uncurry f) (0,x)) :
    Tendsto (fun s => (s,f s x)) (𝓝 0) (𝓝 (0,f 0 x)) :=
  tendsto_id.prodMk_nhds (c.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))

lemma echo_gutter (u b) (h : a.Far z) :
    let R : Hy Audio := applyLC (Test.l r.τ) (d.audio u)
    let S : Hy Audio := applyLC (Test.l r.τ) (d.daudio u (pole b)) +
      applyLC (Test.dl r.τ (d.singer b)) (d.audio u)
    let W : Hy (ℝ → Audio) := d.read b (d.gutter u b)
    let x : Hy Z := rewind r.τ z
    Ev (W 0 x = r.d (z 0) • R x ∧ δ W x = r.d (z 0) • S x) := by
  intro R S W x
  let L := (d.row b).deck
  let F : Hy (ℝ → Audio) := d.read b (d.stream u b)
  filter_upwards [g.hear_stream u b h,g.zeta_flow b h,g.route.launch h]
    with _ a c l
  have p : L.Point (r.f.inv x) x := (g.sharp b).point l.2.1
  have t := tick p.ζ_cd.continuousAt
  have e : ∀ᶠ s in 𝓝 0, W s x = r.d (z 0) • applyLC (L.euler s) (F s) x := by
    filter_upwards [t.eventually (March.eventually_slice c),
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p.rechart_right]
      with s hc j
    have w : W s x = fanout (listen u) (d.leak b s ((d.row b).deck.ζ s x)) := by
      rw [TailDeck.ζ_eq]
      rfl

    unfold F
    rw [w,leak,March.box,emit_window _ _ hc,read_stream]
    exact j.resid ((fanout (listen u)).contDiff.comp_contDiffAt _ hc)
  have le : L.euler 0 = Test.l r.τ := Rig.euler_base ..
  have a0 (l) : applyLC l (F 0) x = applyLC l (d.audio u) x := op_eq _ a.base
  have a1 (l) : applyLC l (δ F) x = applyLC l (d.daudio u (pole b)) x := op_eq _ a.tan
  constructor
  · rw [e.self_of_nhds,le,a0]
  · have v := dop (u := F) (x := x) (c := L.euler) (Test.dl r.τ (d.singer b)) a.cd
      ((g.sharp b).tune.deuler (g.sharp b).pos l.2.1)
    rw [le,a1,a0] at v
    exact ((v.const_smul (r.d (z 0))).congr_of_eventuallyEq e).deriv

variable [ProbeAPI]

lemma hear_bias (u b) (h : a.Far z) :
    Ev (d.Hear b (d.bias u b) (d.audio u - d.tape u)
      (d.daudio u (pole b) - d.dtape u (pole b)) z) := by
  filter_upwards [g.hear_stream u b h,g.hear_layer u b h] with _ x y using x.sub y

omit g [Gear.Climate] [RetAPI] [ProbeAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Drum.Quiet.audio [UIdx] {x u} (q : d.Quiet u x) :
    d.audio u x = 0 ∧ ∀ w, d.daudio u w x = 0 := by
  constructor
  · rw [Drum.audio,Function.comp_apply,q.wave,map_zero]
  intro w
  change fanout (listen u) (d.df w x) = 0
  rw [q.tag,map_zero]

/-! ## Boost -/

lemma edge (u b) (h : a.Far z) (he : Ev (a.radius / 2 ≤ dist (sp z) r.center)) :
    Ev (d.bias u b 0 =ᶠ[𝓝 z] 0 ∧ δ (d.bias u b) =ᶠ[𝓝 z] 0) := by
  have x := g.route.launch h
  have q := g.quiet_off u (x.mono fun i => i.1.1.1) (g.route.tiny h)
    (x.mono fun i => g.solid.not_red i.1.1) (g.route.edge h he)
  filter_upwards [q,g.hear_bias u b h] with _ q v
  refine g.silent v (q.mono fun _ q => ?_) (q.mono fun _ q => ?_)
  · simp [q.audio.1,q.tape]
  · simp [q.audio.2,q.dtape]

local notation "two" => Boost.two

omit [ProbeAPI] in
private lemma closed_boost {u : Hy Audio} {p q : ℝ} (hp : r.m < p) (hq : p ≤ q)
    (hr : ∀ z : Hy Z, a.Far z → Ev (a.radius / 2 ≤ dist (sp z) r.center) →
      Ev (u =ᶠ[𝓝 z] 0))
    (hu : ∀ z : Hy Z, a.Far z → AllJetAt poly (r.d (z 0) ^ p) u z)
    (hf : ∀ z : Hy Z, a.Far z →
      AllJetAt poly (two d.error p q (r.d (z 0))) (applyLC r.play u) z)
    (h : a.Far z) : AllJetAt poly (two d.error p q (r.d (z 0))) u z := by
  by_cases he : Ev (a.radius / 2 ≤ dist (sp z) r.center)
  · exact AllJetAt.zero.congr (hr z h he)
  refine g.model.boost (.of_forall (March.error_pos _)) hp ?_
    (fun _ h => hf _ (farther h)) hq (fun _ h => hu _ (farther h))
    z ⟨h.time,(ev_not.mpr he).mono fun i =>
      (lt_of_not_ge i).trans (half_lt_self g.route.radius_pos)⟩
  intro y hy e
  exact hr y (farther hy) (e.mono fun e =>
    (e.trans (le_abs_self _)).trans (norm_le_pi_norm (sp y - r.center) 0))

lemma second_base (u b) (h : a.Far z) :
    AllJetAt poly (d.alphaCost (z 0)) (d.bias u b 0) z :=
  g.closed_boost (by unfold Rig.lo; linarith [g.right.alpha]) g.lo_hi
    (fun _ h e => (g.edge u b h e).left)
    (fun _ h => (g.first u b h).base)
    (fun _ h => (g.equation u b h).1) h

/-- Agreement on the box, including variations, to high decay modulo
a tiny low-decay error. -/
theorem second (u b) (h : a.Far z) :
    TJetAt poly (r.tax (z 0)) (d.alphaCost (z 0)) (d.bias u b) z := by
  refine ⟨(g.first u b h).cd,g.second_base u b h,?_⟩
  have shift [UIdx] (t) : r.tax t * d.alphaCost t =
      two d.error (r.lo+r.loss) (r.hi+r.loss) (r.d t) :=
    Boost.two.shift (r.d_pos _)
  simp_rw [shift]
  refine g.closed_boost (by unfold Rig.lo Rig.loss; linarith [g.right.alpha])
    (by gcongr; exact g.lo_hi) (fun _ h e => (g.edge u b h e).right) ?_ ?_ h
  · intro y h
    rw [add_comm]
    simp_rw [Real.rpow_add (r.d_pos _) r.loss r.lo]
    exact (g.first u b h).tan
  · intro y h
    simp_rw [← shift]
    exact ((g.equation u b h).2.sub (Boost.jet_applyLC (g.jet_dplay b h)
      (g.second_base u b h))).congr (.of_forall (.of_forall fun _ => (add_sub_cancel_right _ _).symm))

end Played
end Drum

/-! ## Propagating estimates by linearity and echo -/

/-- Three traces: actual waveform, difference from playback, residual. -/
structure MusicBox where
  f : Audio
  diff : Audio
  res : Audio

/-- Prices for jets in the first two fields (derivative of order k costs
an extra factor of the inverse scale to power k), and for the residual
itself (also tiny). -/
structure Priced (D A B C : Hy ℝ) (m : Hy MusicBox) (x : Hy Z) : Prop where
  f (k : ℕ) : JetAt poly k (A / D^k) m.f x
  diff (k : ℕ) : JetAt poly k (B / D^k) m.diff x
  res : ‖m.res x‖ ≺[poly] C

namespace Priced

variable {D A B C D' A' B' C' : Hy ℝ} {x y : Hy Z} {m n : Hy MusicBox}

lemma change (p : Priced D A B C m x)
    (hf : ∀ k : ℕ, A / D^k ≲[poly] A' / D'^k)
    (hg : ∀ k : ℕ, B / D^k ≲[poly] B' / D'^k)
    (hc : C ≲[poly] C') : Priced D' A' B' C' m x :=
  ⟨fun k => (p.f k).mono (hf k), fun k => (p.diff k).mono (hg k), by ugrow [p.res,hc]⟩

lemma mono (p : Priced D A B C m x)
    (ha : A ≲[poly] A') (hb : B ≲[poly] B') (hc : C ≲[poly] C') :
    Priced D A' B' C' m x :=
  p.change (fun _ => by ugrow [ha]) (fun _ => by ugrow [hb]) hc

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.MusicBox.Shift (m n : MusicBox) (v : Z) :=
  ∀ x, n.f (x + v) = m.f x ∧ n.diff (x + v) = m.diff x ∧ n.res (x + v) = m.res x

lemma shift (p : Priced D A B C m x) {v : Hy Z} (e : Ev (y = x + v))
    (h : Ev (m.Shift n v)) : Priced D A B C n y := by
  have he : Ev (x = -v+y) := e.mono fun e => by rw [e]; abel
  constructor
  · intro k
    refine (((p.f k).congr_point he).comp_add_left (-v)).congr ?_
    filter_upwards [h] with _ h
    exact .of_forall fun z => by simpa [add_comm (-v)] using (h (-v+z)).1
  · intro k
    refine (((p.diff k).congr_point he).comp_add_left (-v)).congr ?_
    filter_upwards [h] with _ h
    exact .of_forall fun z => by simpa [add_comm (-v)] using (h (-v+z)).2.1
  · have : Ev (‖n.res y‖ = ‖m.res x‖) := by
      filter_upwards [h,e] with _ h e
      rw [e,(h _).2.2]
    ugrow [this,p.res]

end Priced

namespace Drum

variable [Tracks] [Cusp.Engine]

def ddiff (d : Drum a) (u : ℂ) : Hy (Cx Audio) :=
  d.daudio u - d.dtape u

def staff (d : Drum a) (u : ℂ) : Hy MusicBox where
  f := d.audio u
  diff := d.audio u - d.tape u
  res := applyLC (Test.l r.τ) (d.audio u)

def arm (d : Drum a) (u : ℂ) : Hy (ℂ → MusicBox) :=
  fun w => {
    f := d.daudio u w
    diff := d.ddiff u w
    res := applyLC (Test.l r.τ) (d.daudio u w) +
      applyLC (Test.dl r.τ (r.o d.v w)) (d.audio u)
  }

def bar (d : Drum a) (u : ℂ) (w : Option ℂ) : Hy MusicBox :=
  w.elim (d.staff u) (d.arm u)

abbrev turn (d : Drum a) (w : ℂ) (k : ℤ) := w * d.v.z ^ k

namespace Played

omit [Tracks] [Cusp.Engine] in
private lemma op_shift {l l' : Z → LC SymIx ℝ} {f g : Audio} {x v}
    (hl : l' (x+v) = l x) (hf : ∀ x, g (x+v) = f x) :
    applyLC l' g (x+v) = applyLC l f x := by
  have p (i) (g : Audio) : pd i (fun x => g (x+v)) = fun x => pd i g (x+v) := by
    funext x; rw [pd,fderiv_comp_add_right]; rfl
  rw [← funext hf]
  unfold applyLC j2 j1 WJ.hess grad; simp only [hl,p]

variable [Gear.Climate] {d : Drum a} (g : d.Played)
include g

lemma echo_audio (u) : Ev (∀ k, Function.Periodic (d.audio u) (r.f.step k)) :=
  (g.ray false).echo.mono fun e k x => congrArg (fanout (listen u)) (e k x)

lemma echo_daudio (u) :
    Ev (∀ k w x, d.daudio u w (x + r.f.step k) = d.daudio u (d.turn w k) x) :=
  g.tagged.twist.mono fun e k w x => congrArg (fanout (listen u)) (e k w x)

lemma echo_staff [Cusp.EmitAPI] (u) :
    Ev (∀ k, (d.staff u).Shift (d.staff u) (r.f.step k)) := by
  filter_upwards [g.echo_audio u] with _ e k x
  exact ⟨e k x,congrArg₂ (· - ·) (e k x) (g.tape_shift u k x),
    op_shift (g.solid.background.echo_l k x) (e k)⟩

section

variable [RegularityAPI] [LawAPI]

lemma echo_variation : Test.EchoVariation r.s r.M d.v.z (r.o d.v) :=
  Test.echoVariation g.vocal g.right.singleton 0

lemma echo_arm [Cusp.EmitAPI] (u) :
    Ev (∀ k w, (d.arm u (d.turn w k)).Shift (d.arm u w) (r.f.step k)) := by
  filter_upwards [g.echo_audio u,g.echo_daudio u] with _ e v k w x
  exact ⟨v k w x, congrArg₂ (· - ·) (v k w x) (g.tape_twist u w k x),
    congrArg₂ (· + ·) (op_shift (g.solid.background.echo_l k x) (v k w))
      (op_shift (g.echo_variation.twist_dl g.solid.background w x k) (e k))⟩

lemma arm_res [UIdx] (u x) (c : ∀ b, ContDiffAt ℝ 2 (d.daudio u (pole b)) x) (w) :
    (d.arm u w).res x = w.re • (d.arm u (pole false)).res x -
      w.im • (d.arm u (pole true)).res x := by
  let L : Cx (Z → LC SymIx ℝ) := g.echo_variation.linear_dl.mk' _
  change applyLC _ _ x + applyLC (L w) _ x = _
  have h (s : ℝ) b : ContDiffAt ℝ 2 (s • d.daudio u (pole b)) x := (c b).const_smul s
  rw [pole_span L w,pole_span _ w,
    op_sub _ (h _ _) (h _ _),op_smul,op_smul]
  have e (f) : applyLC (w.re • L (pole false) - w.im • L (pole true)) f x =
      w.re • applyLC (L (pole false)) f x - w.im • applyLC (L (pole true)) f x := by
    simp only [applyLC,← LC.residL_apply,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul]
    rfl
  rw [e, sub_add_sub_comm, ← smul_add, ← smul_add]; rfl

lemma arm_price {u} {x : Hy Z} {D A B C q : Hy ℝ}
    (p : ∀ b, Priced D A B C (d.arm u (pole b)) x)
    (hq : Ev (q ≠ 0)) (w : Hy ℂ) (hw : ‖w‖ ≲[poly] q) :
    Priced D (q*A) (q*B) (q*C) (d.arm u w) x := by
  have hr : w.re ≲[poly] q :=
    .trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm w).trans (le_abs_self _)))) hw
  have hi : w.im ≲[poly] q :=
    .trans (.of_abs_le (.of_forall ((Complex.abs_im_le_norm w).trans (le_abs_self _)))) hw
  constructor
  · intro k
    simp_rw [mul_div_assoc]
    exact (((p false).f k).const_smul hr |>.sub (((p true).f k).const_smul hi)).congr
      (.of_forall (EventuallyEq.of_eq (pole_span (d.daudio u) w)))
  · intro k
    simp_rw [mul_div_assoc]
    exact (((p false).diff k).const_smul hr |>.sub (((p true).diff k).const_smul hi)).congr
      (.of_forall (EventuallyEq.of_eq (pole_span (d.ddiff u) w)))
  · let R : Hy (ℂ → Ten ℝ) := fun w => (d.arm u w).res x
    have : ‖R w‖ ≲[poly] |w.re| * ‖R (pole false)‖ + |w.im| * ‖R (pole true)‖ := by
      refine .of_le (.of_forall (norm_nonneg _)) ?_
      have c : Ev (∀ b, ContDiffAt ℝ 2 (d.daudio u (pole b)) x) :=
        eventually_all.mpr fun b => ((p b).f 2).cd

      filter_upwards [c] with _ c
      unfold R
      rw [g.arm_res _ _ c w]
      refine (norm_sub_le ..).trans ?_
      rw [norm_smul,norm_smul]
      rfl
    unfold R at this
    ugrow [this,(p false).res,(p true).res,hr,hi,hq]

lemma bar_price [Cusp.EmitAPI] {u} {x y : Hy Z} {D A B C q : Hy ℝ}
    (s : Priced D A B C (d.staff u) x)
    (p : ∀ b, Priced D A B C (d.arm u (pole b)) x)
    (k : Hy ℤ) (e : Ev (y = x + r.f.step k))
    (hq : 1 ≲[poly] q) (hw : ‖d.v.z ^ k‖ ≲[poly] q) (w : Option ℂ) :
    Priced D (q*A) (q*B) (q*C) (d.bar u w) y := by
  cases w with
  | none =>
    refine (s.shift e ((g.echo_staff u).mono fun e => e k)).mono ?_ ?_ ?_ <;> ugrow [hq]
  | some w =>
    have b : ‖d.turn w k‖ ≲[poly] q := by simp only [turn,norm_mul]; ugrow [hw]
    exact (g.arm_price p (by ugrow [hq]) _ b).shift e
      ((g.echo_arm u).mono fun e => e k w)

end
/-! ## Prices in the past -/

variable {z : Hy Z}

lemma tiny : d.error ≺[poly] 1 := March.error_tiny (g.sharp false).ready.near

lemma charge (h : a.Far z) : 1 ≲[poly] r.tax (z 0) / r.d (z 0) := by
  have p : Ev (0 < r.d (z 0)) := .of_forall (r.d_pos _)
  have t : 1 ≲[poly] r.tax (z 0) := by
    simpa only [Real.rpow_zero] using g.pow_le h (show r.loss ≤ 0 from by
      unfold Rig.loss; linarith [g.right.alpha])
  have e : r.d (z 0) ≺ 1 := (g.far h).tiny
  ugrow [p,t,e]

variable [RetAPI]

lemma price_res (u b) (h : a.Far z) :
    let x : Hy Z := rewind r.τ z
    let C : Hy ℝ := r.tax (z 0) / r.d (z 0) * r.bulk (z 0) / r.d (z 0)
    ‖(d.staff u).res x‖ ≺[poly] C ∧
      ‖(d.arm u (pole b)).res x‖ ≺[poly] C := by
  have j := (g.gutter u b h).mono_w (g.wage h)
  have f : r.fee (z 0) ≲[poly] 1 := by
    simpa only [Real.rpow_zero] using g.pow_le h
      (show 0 ≤ 0.4*e.θ.α by linarith [g.right.alpha])
  have j := j.mono (show _ ≲[poly] d.error * r.bulk (z 0) by ugrow [f])
  obtain ⟨a,t⟩ := (g.mix (pole b)).read_physical (g.far h) poly.base_le (g.slope h) j 0

  simp only [pow_zero,div_one] at a t
  have p := g.echo_gutter u b h
  intro x C
  have e : Ev (0 < r.d (z 0)) := .of_forall (r.d_pos _)
  have n : Ev (0 < r.bulk (z 0)) := .of_forall (Real.rpow_pos_of_pos (r.d_pos _) _)
  have l : r.d (z 0) * ‖(d.staff u).res x‖ ≲[poly] d.error * r.bulk (z 0) := by
    refine (Budget.Bound.of_ev_eq ?_).trans a.val
    filter_upwards [p] with _ p
    exact (congrArg norm p.1 |>.trans
      ((norm_smul ..).trans (by rw [Real.norm_of_nonneg (r.d_pos _).le]; rfl))).symm
  have m : r.d (z 0) * ‖(d.arm u (pole b)).res x‖ ≲[poly]
      r.tax (z 0) / r.d (z 0) * (d.error * r.bulk (z 0)) := by
    refine (Budget.Bound.of_ev_eq ?_).trans t.val
    filter_upwards [p] with _ p
    exact (congrArg norm p.2 |>.trans
      ((norm_smul ..).trans (by rw [Real.norm_of_nonneg (r.d_pos _).le]; rfl))).symm
  unfold C
  constructor
  · ugrow [l,g.charge h,e,n,g.tiny]
  · ugrow [m,g.charge h,e,n,g.tiny]

omit [RetAPI] in
lemma read_pair (h : a.Far z) {L : Hy ℝ} {f : Hy (ℝ → Audio)} {F G : Hy Audio}
    {b} (hf : TJetAt poly (r.tax (z 0)) L f z)
    (e : Ev (d.Hear b f F G z)) (k : ℕ) :
    let C : Hy ℝ := r.tax (z 0) / r.d (z 0) * L / r.d (z 0) ^ k
    JetAt poly k C F (rewind r.τ z) ∧ JetAt poly k C G (rewind r.τ z) := by
  obtain ⟨j,v⟩ := (g.mix (pole b)).read_physical (g.far h) poly.base_le (g.slope h) hf k
  refine ⟨(j.congr (e.mono fun i => i.base.symm)).mono ?_,
    v.congr (e.mono fun i => i.tan.symm)⟩
  change L / r.d (z 0)^k ≲[poly] r.tax (z 0) / r.d (z 0) * L / r.d (z 0) ^ k
  ugrow [g.charge h]

variable [ProbeAPI]

lemma raw (u b) (h : a.Far z) :
    let D : Hy ℝ := r.d (z 0)
    let Q : Hy ℝ := r.tax (z 0) / D
    let A : Hy ℝ := Q * r.bulk (z 0)
    let B : Hy ℝ := Q * d.alphaCost (z 0)
    Priced D A B (A/D) (d.staff u) (rewind r.τ z) ∧
      Priced D A B (A/D) (d.arm u (pole b)) (rewind r.τ z) := by
  have f := g.read_pair h ((g.stream u b h).mono_w (g.wage h)) (g.hear_stream u b h)
  have j := g.read_pair h (g.second u b h) (g.hear_bias u b h)

  obtain ⟨l,m⟩ := g.price_res u b h
  exact ⟨⟨fun k => (f k).1, fun k => (j k).1,l⟩,
    ⟨fun k => (f k).2, fun k => (j k).2,m⟩⟩

end Played
end Drum

def minPower (θ : Turf) : ℝ := 0.99 * θ.S
def maxPower (θ : Turf) : ℝ := θ.S + 2000

/-- Good through the tip with scale at the echo. -/
def Sound (θ : Turf) (ε D : Hy ℝ) (m : Hy MusicBox) (x : Hy Z) : Prop :=
  Priced D (D ^ minPower θ) (Boost.two ε (minPower θ) (maxPower θ) D) 1 m x

namespace Drum.Played

variable [Tracks] [Cusp.Engine] [Gear.Climate]
variable {d : Drum a} (g : d.Played) {z : Hy Z}
include g

omit [Tracks] [Cusp.Engine] [Gear.Climate] g in
lemma slope_small (d : Drum a) {t : Hy ℝ} (h : t ≲ 1) : r.slope d.v t ≲ 1 := by
  obtain ⟨M,e⟩ := bound_one_iff.mp h
  obtain ⟨s,e⟩ := exists_near_of_norm_le (x := t) e
  have c : Continuous (r.slope d.v) := (continuous_const.mul continuous_id').rexp
  obtain ⟨C,_,e⟩ := (e.map c.continuousAt).bounded
  exact bound_one_iff.mpr ⟨C,e.mono le_of_lt⟩

lemma turn_bound (h : a.Far z) (k : Hy ℤ) (ht : z 0 + k * r.τ.P ≲ 1) :
    ‖d.v.z ^ k‖ ≲[poly] r.d (z 0) ^ (-(e.θ.B : ℝ)) := by
  have eq [UIdx] (t s : ℝ) : r.slope d.v s =
      r.slope d.v (t+s) * r.d t ^ (-d.v.ν) := by
    rw [Real.rpow_neg (r.d_pos _).le, ← r.slope_pow]
    simp only [Rig.slope,mul_add,Real.exp_add]
    rw [mul_comm (Real.exp (_*t)), mul_inv_cancel_right₀ (Real.exp_pos _).ne']
  have b := (poly.of_bound (slope_small d ht)).mul (g.pow_le h (neg_le_neg g.right.max_ν))
  simp only [← eq,one_mul] at b
  simp only [g.right.step]
  exact b

variable [RegularityAPI] [LawAPI] [RetAPI] [Cusp.EmitAPI] [ProbeAPI]

lemma far_sound (u w) (h : a.Far z)
    (k : Hy ℤ) {x : Hy Z} (hx : Ev (x = rewind r.τ z + r.f.step k))
    (ht : x 0 ≲ 1) :
    Sound e.θ d.error (r.d (z 0)) (d.bar u w) x := by
  let c := -(e.θ.B : ℝ)
  let p := c + (r.loss - 1)
  have sq [UIdx] (t y : ℝ) :
      r.d t ^ c * (r.tax t / r.d t * y) = r.d t ^ p * y := by
    rw [← mul_assoc]
    unfold p
    rw [Real.rpow_add (r.d_pos _),Real.rpow_sub (r.d_pos _),Real.rpow_one]
  have hw := g.turn_bound h k ((Bound.of_ev_eq (hx.mono fun e => by rw [e]; rfl)).trans ht)
  have hq : 1 ≲[poly] r.d (z 0) ^ c := by
    simpa only [Real.rpow_zero] using g.pow_le h (show c ≤ 0 by unfold c; simp)
  have m := (abs_le.mp g.m).1
  refine (g.bar_price (g.raw u false h).1 (fun b => (g.raw u b h).2) k hx hq hw w).mono ?_ ?_ ?_
  · simp only [sq,Rig.bulk,← Real.rpow_add (r.d_pos _)]
    refine g.pow_le h ?_
    change _ ≤ p + r.m
    unfold minPower p c Rig.loss
    upar at g.right.turf.tower [m]

  · simp only [sq,alphaCost,Boost.two.shift (r.d_pos _)]
    refine .of_le (.of_forall (Boost.two.pos (March.error_pos _) (r.d_pos _)).le) ?_
    filter_upwards [((near_zero_iff.mpr (g.far h).tiny).mem (ge_mem_nhds zero_lt_one))]
      with _ e
    refine Boost.two.mono (March.error_pos _) ⟨r.d_pos _,e⟩ ?_ ?_
    · unfold minPower p c Rig.loss Rig.lo; upar at g.right.turf.tower [m]
    · unfold maxPower p c Rig.loss Rig.hi; upar at g.right.turf.tower
  · have eq [UIdx] (t : ℝ) :
        r.d t ^ c * (r.tax t / r.d t * r.bulk t / r.d t) =
        r.d t ^ (p + r.m - 1) := by
      rw [← mul_div_assoc,sq,Real.rpow_sub (r.d_pos _),Real.rpow_add (r.d_pos _) p r.m,Real.rpow_one]
    simp only [eq]
    simpa only [Real.rpow_zero] using g.pow_le h (show 0 ≤ p+r.m-1 by
      unfold p c Rig.loss; upar at g.right.turf.tower [m])

end Drum.Played

/-! ## Ordinary points -/

namespace Drum

variable [Tracks]

structure Even (d : Drum a) (x : Z) : Prop where
  zone : x ∈ r.zone
  color : r.τ.view.coord x ≠ 0
  calm : Calm x d.f (emit r.C.l d.f)
  tag (b) : Calm x (d.df (pole b)) (emit r.C.l (d.df (pole b)) +
    emit (Test.dl r.τ (d.singer b)) d.f)

namespace Played

variable [Cusp.Engine] [Gear.Climate]
  {d : Drum a} (g : d.Played)
  {x : Z}
include g

lemma even (hx : x ∈ r.zone) (hc : r.τ.view.coord x ≠ 0) :
    ∃ k : ℤ, d.Even (x - r.f.step k) := by
  by_cases h : x ∈ r.f.tree a.belt
  · obtain ⟨k,hk⟩ := h
    have p := g.route.berth hx k hk
    exact ⟨k,g.solid.zone_sub hx k,g.solid.not_red p.1,(g.ray false).calm p,
      fun b => (g.tagged.on_pole b).calm p⟩
  have zero {f : Hy Wave} (s : Ev (Function.support f ⊆ a.toFlare.support)) :
      Germ x f 0 :=
    ⟨_, g.route.off (g.solid.zone_field hx) hc h,
      s.mono fun s _ hy => not_ne_iff.mp (fun n => hy (s n).2)⟩
  refine ⟨0,?_⟩
  rw [Fleet.step_zero, sub_zero]
  have z := zero (g.ray false).support
  refine ⟨hx,hc,Calm.zero.congr z ?_,fun b => ?_⟩
  · simpa only [emit_nil] using z.waves _

  · have u := zero (g.tagged.on_pole b).support
    refine Calm.zero.congr u ?_
    simpa only [emit_nil,add_zero] using
      (u.waves r.C.l).add (z.waves (Test.dl r.τ (d.singer b)))

lemma fades (u w) (hx : x ∈ r.zone) (hc : r.τ.view.coord x ≠ 0) :
    Fades (d.bar u w).f x := by
  obtain ⟨k,h⟩ := g.even hx hc
  rw [sub_eq_add_neg] at h
  cases w with
  | none =>
    have f : Fades (d.audio u) _ := h.calm.fades.map (fanout (listen u))
    refine (f.shift _).congr univ_mem ?_
    exact (g.echo_audio u).mono fun e _ _ => ((e k).neg _).symm
  | some w =>
    have f (b) : Fades (d.daudio u (pole b)) _ := (h.tag b).fades.map (fanout (listen u))
    have F (w : ℂ) : Fades (d.daudio u w) (x + -r.f.step k) := by
      simp only [pole_span (w := w)]
      exact ((f _).smul (Modest.const _)).sub ((f _).smul (Modest.const _))
    refine ((F (d.turn w k)).shift _).congr univ_mem ?_
    filter_upwards [g.echo_daudio u] with _ e y _
    simpa using! e k w (y + -r.f.step k)

variable {y : Hy Z}

omit g [Tracks] [Cusp.Engine] [Gear.Climate] in
private lemma cheap {m : Hy MusicBox} {R : Hy Wave} (L : Ten ℂ →L[ℝ] Ten ℝ)
    (f : AllJetAt poly 1 m.f y) (d : AllJetAt poly 1 m.diff y)
    (q : Quick R y) (e : Ev (L (R y) = m.res y)) :
    Priced 1 1 1 1 m y where
  f k := by simp only [one_pow,div_one]; exact f k
  diff k := by simp only [one_pow,div_one]; exact d k
  res := by
    have b : ‖m.res y‖ ≲ ‖L‖ * ‖R y‖ :=
      .of_le (.of_forall (norm_nonneg _)) (e.mono fun e => by rw [← e]; exact L.le_opNorm _)
    have a := (q 0).2
    simp only [jnorm_zero] at a
    ugrow [b,a]

lemma coord_local (hc : r.τ.view.coord x ≠ 0) (hy : Near (𝓝 x) y) :
    ‖r.τ.view.coord y‖ ≐ 1 := by
  have e := hy.map g.solid.coord.continuousAt
  constructor
  · obtain ⟨C,_,p⟩ := e.bounded
    refine bound_one_iff.mpr ⟨C,p.mono ?_⟩
    intro _ p; simpa using p.le
  · by_contra b
    exact (norm_ne_zero_iff.mpr hc) (e.norm.unique (near_zero_iff.mpr b))

variable [ProbeAPI]

lemma local_price (u b) (h : d.Even x) (hy : Near (𝓝 x) y) :
    Priced 1 1 1 1 (d.staff u) y ∧ Priced 1 1 1 1 (d.arm u (pole b)) y := by
  let L : Ten ℂ →L[ℝ] Ten ℝ := fanout (listen u)

  have j := h.calm.regular y hy
  have k := (h.tag b).regular y hy
  have z := (hy.open g.solid.zone_open h.zone).mono g.solid.radius
  have c := poly.of_bound (g.coord_local h.color hy).2
  have v := (g.estimates u).away y z c
  have w := (g.destimates u (pole b)).away y z c
  obtain ⟨C,_,n⟩ := (hy.map (continuous_apply (0 : Fin 4)).continuousAt).bounded
  have t : y 0 ≲ 1 := bound_one_iff.mpr ⟨C,n.mono le_of_lt⟩
  have s := w.mono (poly.of_bound (slope_small d t))
  refine ⟨cheap L (j.map L) ((j.map L).sub v) (h.calm.quick y hy) ?_,
    cheap L (k.map L) ((k.map L).sub s) ((h.tag b).quick y hy) ?_⟩
  · filter_upwards [(j 2).cd] with _ c
    exact emit_window (listen u) _ c
  · filter_upwards [(j 2).cd,(k 2).cd] with _ c d
    rw [Pi.add_apply,map_add]
    exact congrArg₂ (· + ·) (emit_window (listen u) _ d) (emit_window (listen u) _ c)

lemma ordinary [RegularityAPI] [LawAPI] [Cusp.EmitAPI] (u w)
    (hx : x ∈ r.zone) (hc : r.τ.view.coord x ≠ 0) (hy : Near (𝓝 x) y) :
    Sound e.θ d.error 1 (d.bar u w) y := by
  obtain ⟨k,h⟩ := g.even hx hc
  have p (b) := g.local_price u b h (hy.sub (.const _))
  have q := g.bar_price (p false).1 (fun b => (p b).2) k
    (.of_forall (sub_add_cancel y (r.f.step k)).symm) .rfl (.const _) w
  simp only [mul_one] at q
  simp only [Sound,Boost.two,Real.one_rpow,mul_one]
  exact q.mono .rfl (.of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_right (March.error_pos _).le))) .rfl

end Played

variable [Cusp.Engine]

lemma Quiet.bar [UIdx] {d : Drum a} {u x} (q : d.Quiet u x) (w : Option ℂ) :
    (d.bar u w).f x = 0 ∧ (d.bar u w).diff x = 0 := by
  cases w with
  | none => exact ⟨q.audio.1,sub_eq_zero.mpr (q.audio.1.trans q.tape.symm)⟩
  | some w => exact ⟨q.audio.2 _,sub_eq_zero.mpr ((q.audio.2 _).trans (q.dtape _).symm)⟩

/-- Residual is zero for silent waveform and silent base, as measured
by 2-jets. -/
lemma res_zero [UIdx] {d : Drum a} {u x w}
    (h : j2 (d.bar u w).f x = 0)
    (b : j2 (d.bar u none).f x = 0) : (d.bar u w).res x = 0 := by
  cases w <;> simp [bar,staff,arm,applyLC,← LC.residL_apply] at *

  · simp [h]
  · simp [h,b]

lemma sound_quiet {d : Drum a} {u} {x : Hy Z}
    (q : Ev (∀ᶠ y in 𝓝 x, d.Quiet u y)) (w) (D : Hy ℝ) :
    Sound e.θ d.error D (d.bar u w) x := by
  constructor
  · exact fun _ => JetAt.zero.congr (q.mono fun e => e.mono fun _ q => (q.bar w).1)
  · exact fun _ => JetAt.zero.congr (q.mono fun e => e.mono fun _ q => (q.bar w).2)
  · have e : Ev (‖(d.bar u w).res x‖ = 0) := by
      filter_upwards [q] with _ q
      have z (w) : j2 (d.bar u w).f x = 0 := by
        have j : (d.bar u w).f =ᶠ[𝓝 x] 0 := q.mono fun _ q => (q.bar w).1
        exact Prod.ext (Prod.ext j.self_of_nhds
          (funext fun _ => j.pd_eq.trans pd_zero))
          (funext fun i => funext fun k => (j.pds_eq (l := [i,k])).trans pds_zero)
      exact norm_eq_zero.mpr (res_zero (z _) (z _))
    ugrow [e]

end Drum

def Rig.β (r : Rig e) := min (r.τ.rates.α 0) (r.τ.rates.α 1)

structure Scale (β : ℝ) (p D : Hy ℝ) : Prop where
  range : Ev (D ∈ Ioc 0 1)
  lower : D ≲ p
  upper : p ≲ D ^ β

namespace Drum.Played

variable [Tracks] [Cusp.Engine] [Gear.Climate]
  {d : Drum a} (g : d.Played)
include g

lemma angle : r.β ∈ Ioc 0 1 :=
  ⟨lt_min (g.studio.weights.α 0).1 (g.studio.weights.α 1).1,
    (min_le_left ..).trans (g.studio.weights.α 0).2.le⟩

lemma scale {z : Hy Z} (h : a.Far z) (k : Hy ℤ)
    {y : Hy Z} (e : Ev (y = rewind r.τ z + r.f.step k)) :
    Scale r.β ‖r.τ.view.coord y‖ (r.d (z 0)) := by
  have w := g.studio.weights
  let D : Hy ℝ := r.d (z 0)
  let q := r.τ.rates.weight
  have p (i) : q i ∈ Icc r.β 1 := by
    refine Fin.cases ⟨g.angle.2, le_rfl⟩ (fun j => ⟨?_,(w.α j).2.le⟩) i
    fin_cases j
    · exact min_le_left ..
    · exact min_le_right ..
  have a : Ev (D ∈ Ioc 0 1) :=
    ((near_zero_iff.mpr (g.far h).tiny).mem (ge_mem_nhds zero_lt_one)).mono
      fun i => ⟨r.d_pos _,i⟩

  have e' : Ev (∀ i, ‖r.τ.view.coord y i‖ = D ^ q i * ‖sp z i‖) := by
    filter_upwards [e] with _ e i
    have j := scale_d w 0 (z 0)
    rw [sub_zero] at j
    rw [e,g.solid.coord_step,g.solid.coord_rewind,← j,Pi.mul_apply,
      norm_mul]
    exact congrArg (· * _) (Real.norm_of_nonneg (Real.rpow_nonneg (r.d_pos _).le (q i)))
  have hi : Ev (‖r.τ.view.coord y‖ ≤ D ^ r.β * ‖sp z‖) := by
    filter_upwards [a,e'] with _ a e
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg a.1.le _) (norm_nonneg _))).mpr
      fun i => ?_
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge a.1 a.2 (p i).1)
      (norm_le_pi_norm _ i) (norm_nonneg _) (Real.rpow_nonneg a.1.le _)
  obtain ⟨x,_,b,n,_⟩ := g.route.page_limit h
  have x : x ≠ 0 := fun e => g.solid.paged.angle b (by rw [e]; rfl)
  obtain ⟨i,b⟩ := Function.ne_iff.mp x
  have u : 1 ≲ ‖sp z i‖ := by
    by_contra l
    exact (norm_ne_zero_iff.mpr b) ((n.apply i).norm.unique (near_zero_iff.mpr l))
  have l : D * ‖sp z i‖ ≲ ‖r.τ.view.coord y‖ := by
    refine .of_le (a.mono fun a => mul_nonneg a.1.le (norm_nonneg _)) ?_
    filter_upwards [a,e'] with _ a e
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [e]

    gcongr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge a.1 a.2 (p i).2
  change Scale _ _ D
  refine ⟨a,by ugrow [l,u],(Bound.of_le (.of_forall (norm_nonneg _)) hi).trans ?_⟩
  ugrow [(g.far h).bound]

/-- The spool estimate, on the halo of the zone away from actual
tip points (but including points arbitrarily close). -/
theorem recording [RegularityAPI] [LawAPI] [RetAPI] [Cusp.EmitAPI] [ProbeAPI]
    (u w) {x} (hx : x ∈ r.zone) {y : Hy Z} (hy : Near (𝓝 x) y)
    (h : Ev (r.τ.view.coord y ≠ 0)) :
    ∃ D : Hy ℝ, Scale r.β ‖r.τ.view.coord y‖ D ∧
      Sound e.θ d.error D (d.bar u w) y := by
  by_cases c : r.τ.view.coord x ≠ 0
  · obtain ⟨p,q⟩ := g.coord_local c hy
    exact ⟨1,⟨.of_forall (by simp),q,by simpa only [Real.one_rpow]⟩,g.ordinary u w hx c hy⟩
  have t : Near (𝓝 0) ‖r.τ.view.coord y‖ := by
    simpa only [not_ne_iff.mp c,norm_zero] using (hy.map g.solid.coord.continuousAt).norm
  have b := near_zero_iff.mp t
  by_cases j : Ev (y ∈ r.f.tree a.belt)
  · obtain ⟨z,k,p,e⟩ := g.route.capture b j
    obtain ⟨C,_,h⟩ := (hy.apply 0).bounded
    exact ⟨_,g.scale p k e,g.far_sound u w p k e
      (bound_one_iff.mpr ⟨C,h.mono le_of_lt⟩)⟩
  refine ⟨‖r.τ.view.coord y‖,?_,sound_quiet (g.quiet_off u (hy.open g.solid.zone_open hx)
    b h (ev_not.mpr j)) w _⟩

  have p : Ev (‖r.τ.view.coord y‖ ∈ Ioc 0 1) := by
    filter_upwards [h,t.mem (ge_mem_nhds zero_lt_one)]
      with _ h q using ⟨norm_pos_iff.mpr h,q⟩
  refine ⟨p,.rfl,.of_le (.of_forall (norm_nonneg _)) ?_⟩
  filter_upwards [p] with _ p
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge p.1 p.2 g.angle.2

end Drum.Played

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
