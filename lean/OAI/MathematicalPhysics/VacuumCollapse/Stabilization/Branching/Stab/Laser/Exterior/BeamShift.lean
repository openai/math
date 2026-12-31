module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamFlute
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamLeading
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Stress
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Seeding and pressure shifts in the exterior

## Seeding a burst of radiation

For the leading wave:

* `flick`: modulate an exact incoming lift (`Stock`) by the
  seed bump. By the indicial gain of the lift over the model we can
  store this in the raw format. The seam match is exact.
* By transport on the outgoing side (the `gust` construction),
  we also match the outgoing seed.
* The global wave is pure first harmonic, circular; we can
  propagate from seam data using `Key.LaneAPI`.

### How the gains enter

Though ultimately we want independent variations of an effective
matrix, nothing in the actual laser match needs matrix operations.
Power and matrix (`Pot`) are simply fed in among the real knobs
(`Cue`); `Base.level` gives each interaction cell its own gain,
a real amplitude, linear in these parameters.

* In an interior cell this is just an ordinary overall scale. But
  there is a **single** exterior across all cells; no locality or
  superposition of entire nonlinear laser tilings is assumed.
* At the end of this file, `Frond.tint`: scale the seeds independently.
  No patching off the eikonal lanes is needed; support and pure
  circularity persist including at gain zero, and exterior transport
  of the leading term is still linear **in all gains together**
  (`paint`). Thus parameter regularity at this level is free
  (the `Sprig`).
* The shift player also uses this **already gained** leading term.
  See `GlobalK.Game`: in the pinned matching game the pressure
  exchange tests against gain times seed, not the ungained seed.
  And `GlobalK.Run` for the joint protocol producing higher
  corrections on this same parameter space. In particular this
  extension doesn't require solving separate matching or stability
  problems at each power or gain matrix.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Board
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
variable {θ : Turf}

section

/-- Signal injected by a seam bump. -/
def tweet (b : Label → ℝ) (p : Label × ℝ) : V 2 :=
  b p.1 • carrier 1 circlePair p.2

lemma tweet_mus (b) (l) : Musical 1 1 (fun t => tweet b (l,t)) :=
  (Musical.carrier_packet (k := 1) (n := 1) one_ne_zero (by norm_num) circlePair).const_smul (b l)

variable {B : Board θ} {i : Fin B.count} {s : Half} {T : ℝ} {β : Budget} {v : Show θ} {j : Beam}

private lemma tweet_cost {b : Hy (Label → ℝ)} (h : Runs β univ 1 b) :
    Runs β univ 1 (tweet b) := by
  intro p _
  have t := trig_carrier 1 circlePair
  have d := bell_jet (β := β) t.contDiff t.periodic p.2
  exact ((JetRoute.fst.pull (h p.1 (.of_forall trivial))).smul (JetRoute.snd.pull d)).mono
    (.of_ev_eq (.of_forall (one_mul _)))

/-- Seed edge, for our specific wick and leading budget. -/
abbrev Petal (B : Board θ) (i : Fin B.count) :=
  Polar.SeedEdge B.key i B.ω.slim (B.wick i)

namespace Globe

variable (G : B.Globe) {a : Hy (Half → WaveFn)} {b : Hy (Label → ℝ)}
include G

lemma petal_trim (h : B.Petal i a b) {c : ℝ} (hc : 0 < c) :
    Ev (∀ l, c ≤ B.fleet.size l → b l = 0) := by
  refine ev_forall.mpr fun l => ev_imp.mpr fun hl => ?_
  by_contra hn
  obtain ⟨_, hl, hf⟩ := (hl.and
    (G.label_tiny.mp (h.bump_support l (ev_not.mpr hn)) c hc)).exists
  exact hf.not_ge hl

private lemma petal_std {f : Label → ℝ}
    (cd : ContDiff ℝ ∞ f) (e : ∀ l, 12 ≤ B.fleet.size l → f l = 0) :
    RunStd univ 1 f := by
  intro l _
  by_cases hl : Ev (B.fleet.size l ≤ 12)
  · exact AllJetAt.of_compact G.labels_compact (fun _ _ => cd.contDiffAt) hl
  exact AllJetAt.zero.congr ((ev_not.mpr hl).mono fun hn =>
    (((B.fleet.cd_size (m := ∞)).continuous.tendsto l).eventually
      (lt_mem_nhds (not_le.mp hn))).mono fun _ h => e _ h.le)

lemma signal (h : B.Petal i a b) : B.SignalBit false 1 1 B.ω.slim 1 (tweet b) where
  stamp := by
    refine ⟨tweet_cost (fun l _ => h.bump_tame.jets l), ?_⟩
    filter_upwards [h.bump_tame.cd, G.petal_trim h (c := 12) (by norm_num)] with _ c e
      using tweet_cost (G.petal_std c e)
  support _ hc := (G.petal_trim h hc).mono fun e l hl t => by simp [tweet, e l hl]
  mute := .of_forall (by simp)
  musical := .of_forall fun _ => tweet_mus ..

end Globe

/-! ## Incoming wave: full and stored -/

def flick (B : Board θ) (i : Fin B.count) (b : Label → ℝ) : WaveFn :=
  fun w => (B.line i).L 0 w.1 *ᵥ tweet b (Label.unpack w.1,w.2)

def gapL (B : Board θ) (i : Fin B.count) (y) :=
  (B.line i).L 0 y - B.lamp (B.fleet.map i y) • (B.line i).J 0 (y 0)

def flickGap (B : Board θ) (i : Fin B.count) (b : Label → ℝ) : WaveFn :=
  fun w => B.gapL i w.1 *ᵥ tweet b (Label.unpack w.1,w.2)

lemma flick_mus (B : Board θ) (i b y) :
    Musical 1 1 (fun t => B.flick i b (y,t)) :=
  (tweet_mus b (Label.unpack y)).clm (mulVecB ((B.line i).L 0 y))

namespace Stock
open SmoothBranching.Micro.Extensions

variable (G : B.Stock)
include G

variable {y : Hy Sp}

lemma lamp_tip (hy : Ev (y ∈ B.sleeve i .back 12)) (d : B.rayD y ≺ 1) :
    Ev (B.lamp ∘ B.fleet.map i =ᶠ[𝓝 y] fun _ => 1) := by
  have hd := (G.rayD_iff_coord hy (.of_forall (B.deploy_zero ..))).mp d
  have b : Ev (B.fleet.map i y ∈ B.band) := by
    by_contra hn
    exact G.large_flat ((hy.and (ev_not.mpr hn)).mono fun ⟨hy, hn⟩ =>
      ⟨⟨hy.2.2, hn⟩, (G.map_mem hy).2.1⟩) hd
  filter_upwards [hy,b] with _ hy b
  exact (G.map_cd hy).continuousAt.eventually
    (G.lamp_on (subset_closure (B.band_subset b)))

variable [RetAPI]

lemma gap_cost (hy : Ev (y ∈ B.sleeve i .back 12)) :
    AllJetAt β (B.rayFee 1 B.beamRemainder y) (B.gapL i) y := by
  simp only [rayFee, fee, fare_one, one_mul]
  refine AllJetAt.mono_budget ?_ β.base_le
  have h := G.good i
  have tr := hy.mono fun hy => G.tray hy
  have e : Ev ((B.line i).M (y 0) = (B.rayD y) ^ B.tag.r.m) :=
    .of_forall (by
      intro; rw [rayD_eq, ← Real.exp_mul, TailRun.M]
      change Real.exp (B.tag.r.m * B.tag.r.κ * _) = _
      ring_nf)
  by_cases d : B.rayD y ≺ 1
  · refine ((h.L_sub tr).base.mono ?_).congr ((G.lamp_tip hy d).mono fun g =>
      g.mono fun z hz => by rw [gapL, show B.lamp (B.fleet.map i z) = 1 from hz, one_smul])
    have eq : Ev ((B.line i).η (y 0) * (B.line i).M (y 0) =
        (B.rayD y) ^ (B.tag.r.m + 0.4 * θ.α)) := by
      filter_upwards [e] with _ e
      rw [e, rayD_eq, TailRun.η, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      change Real.exp (0.4 * θ.α * B.tag.r.κ * _ + _) = _
      ring_nf
    refine .trans (.of_ev_eq eq) (Budget.bound_base.mpr (rpow_reduce
      (G.rayD_bound hy) (.of_forall (B.rayD_pos _)) ?_))
    have p := B.beamGain_pos
    unfold beamRemainder
    unfold beamGain at *
    linarith
  · have j := ((G.lamp_sleeve hy).smul (h.jet_J_time tr).base)
    simp only [one_mul] at j
    refine ((h.jet_L tr).base.sub j).mono (.trans (.of_ev_eq e) ?_)
    have s : B.rayD y ≐ 1 := ⟨G.rayD_bound hy, not_not.mp d⟩
    have p : Ev (0 < B.rayD y) := .of_forall (B.rayD_pos _)
    have k (r : ℝ) : B.rayD y ^ r ≐ 1 := by
      simpa using rpow_same s p (.of_forall one_pos) (.const r)
    exact Budget.bound_base.mpr (.trans (k _).1 (k _).2)

lemma flick_cost {b : Hy (Label → ℝ)} (h : Runs β univ 1 (tweet b)) :
    Runs β (padded (B.sleeve i .back 12)) (B.rayFeeA 1 B.beamRemainder) (B.flickGap i b) := by
  intro p hp
  have j := (JetRoute.fst (y := p.2)).pull (G.gap_cost (y := p.1) (β := β) hp)
  have k := ((Globe.route_unpack p.1).withRight p.2).pull (h _ (.of_forall trivial))
  exact (j.bilinear mulVecB k).mono (.of_ev_eq (.of_forall (mul_one _)))

lemma flick_bit {a : Hy (Half → WaveFn)} {b : Hy (Label → ℝ)} (h : B.Petal i a b) :
    B.AmpBit 1 1 B.ω.slim 1 i .back (B.flickGap i b) where
  sleeve := ⟨G.flick_cost (G.signal h).stamp.hi,
    (G.signal h).stamp.lo.mono fun d => G.flick_cost d⟩
  support c hc := ((G.signal h).support c hc).mono fun d y _ hl t => by
    simp [flickGap, d _ hl]
  musical := .of_forall fun y _ => (tweet_mus b (Label.unpack y)).clm (mulVecB (B.gapL i y))

lemma flick_blob {b : Label → ℝ} (c : ContDiff ℝ ∞ b)
    {p} (hp : p ∈ padded (B.sleeve i .back 12)) :
    ContDiffAt ℝ ∞ (B.flick i b) p := by
  have c' := (c.comp (Label.cd_unpack.comp contDiff_fst)).smul
    ((trig_carrier 1 circlePair).contDiff.comp (contDiff_snd (E := Sp)))
  exact (mulVecB.contDiff.comp_contDiffAt p ((G.L_cd hp).comp p contDiffAt_fst)).clm_apply
    c'.contDiffAt

lemma flick_bore (b) : B.Bore i .back 0 (B.flick i b) := by
  let d (l : Label) (t) := deriv (fun t => tweet b (l,t)) t
  refine ⟨fun p => (B.line i).L 0 p.1 *ᵥ d (Label.unpack p.1) p.2, ?_, ?_⟩
  · intro y _ t
    exact (mulVecB ((B.line i).L 0 y)).hasFDerivAt.comp_hasDerivAt t
      (((tweet_mus b (Label.unpack y)).trig.contDiff (r := ∞)).differentiable (by decide) t).hasDerivAt
  · intro l r hr t
    have der := hasDerivAt_tx_left ((G.L_cd hr).differentiableAt (by decide))
    rw [show tx r (tx l.1 l.2) = l.pack r from rfl] at der
    rw [G.L_eq hr, Fleet.map_pack] at der
    simp only [Label.unpack_pack, Pi.zero_apply, Matrix.mulVec_mulVec]
    simpa only [Matrix.mulVec_zero] using! der.cmat_vec (hasDerivAt_const r (d l t))

end Stock

section
variable {ι κ : Type} [Fintype κ]
lemma carrier_cmul (M : Matrix ι κ ℝ) (A : κ → ℂ) (t) :
    carrier 1 (cmul M A) t = M *ᵥ carrier 1 A t := by
  rw [carrier_re, ← map_smul (cmul _), reVec_cmul, carrier_re, Matrix.mulVec_smul]

lemma solo {f : ℝ → κ → ℝ} (h : Musical 1 1 f) (t) :
    f t = carrier 1 (harmon 1 f) t := by
  simpa only [show Finset.Ioc 0 ((1:ℕ) : ℤ) = {1} by decide, Finset.sum_singleton]
    using (h.trig.sum_carrier h.mean t).symm

end

lemma flick_carrier (B : Board θ) (i b y) :
    (fun t => B.flick i b (y,t)) =
      carrier 1 (b (Label.unpack y) • B.wickOn i y) := by
  funext t
  simp only [flick, wickOn, tweet, Matrix.mulVec_smul, carrier_smul, carrier_cmul]

lemma flick_harmon (B : Board θ) (i b y) :
    firstHarmonic (B.flick i b) y = b (Label.unpack y) • B.wickOn i y := by
  rw [firstHarmonic, flick_carrier, harmon_carrier_self]
  exact one_ne_zero

lemma Globe.flick_seam (G : B.Globe) {a : Hy (Half → WaveFn)} {b : Hy (Label → ℝ)}
    (h : B.Petal i a b) (hT : B.key.Range T) :
    Ev (∀ l, B.fleet.size l < 10 → ∀ t,
      B.flick i b (B.ringlet i .back l,t) = a .back (B.key.seam i .back l,t)) := by
  filter_upwards [h.seam, h.pure .back hT] with _ e m
  intro l hl t
  have z := solo (m _ (G.seam_lane (s := .back) hT (by norm_num) hl).1) t
  rw [e l (hl.trans (by norm_num))] at z
  refine (congrFun (B.flick_carrier i b _) t).trans (Eq.trans ?_ z.symm)
  simp [ringlet, wick]

/-! ## Propagation on the outgoing sleeve -/

lemma harmon_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] {f : ℝ → κ → ℝ}
    (h : Continuous f) (M : Matrix ι κ ℝ) :
    harmon 1 (fun t => M *ᵥ f t) = cmul M (harmon 1 f) := by
  have p (L : ℂ →L[ℝ] ℝ) :
      L ∘ harmon 1 (fun t => M *ᵥ f t) = L ∘ cmul M (harmon 1 f) := by
    rw [map_cmul]
    have hc : Continuous (fun t => M *ᵥ f t) := (mulVecB M).continuous.comp h
    simp only [Function.comp_def, ← harmon_part _ hc, ← harmon_part _ h,
      ← Matrix.mulVec_smul]
    exact circleMean_clm (mulVecB M) ((L.continuous.comp (continuous_oscK _)).smul h)
  exact vec_ext (p Complex.reCLM) (p Complex.imCLM)

lemma circle_scale {u k A} (h : circular u k A) (r : ℝ) :
    circular u k (r • A) := by
  simpa using h.smul r

def latch (B : Board θ) (i) (y) :=
  B.key.seam i .out (Label.unpack y)

lemma gust_harmon (B : Board θ) (i y) (m : WaveFn)
    (c : Continuous (fun t => m (B.latch i y,t))) :
    firstHarmonic (B.gust i m) y =
      cmul (B.reelF i y) (firstHarmonic m (B.latch i y)) :=
  harmon_mulVec c (B.reelF i y)

namespace Globe

variable (G : B.Globe)
include G

lemma reel_amp (l) (A) :
    B.key.Amplitude i l (B.arc i .out l)
      (fun t => cmul (B.reelF i (l.pack t)) A) := by
  intro t ht
  let L := ((ContinuousLinearMap.apply ℂ (Ten ℂ) A).restrictScalars ℝ).comp cmulL
  dsimp only
  rw [← cmul_mul]
  exact (L.hasFDerivAt.comp_hasDerivAt t (G.reel_deriv ht)).hasDerivWithinAt

lemma reel_propagate [Key.LaneAPI] {y}
    (hy : y ∈ B.sleeve i .out 12) (A D : Ten ℂ) :
    let x := B.latch i y
    let w := B.fleet.map i y
    let r := B.fleet.flux i w / B.fleet.flux i x
    let L := cmul (B.reelF i y)
    lorOK (B.key.base x) (B.fleet.k x) A →
    lorOK (B.key.base x) (B.fleet.k x) D →
      lorOK (B.key.base w) (B.fleet.k w) (L A) ∧
      lorOK (B.key.base w) (B.fleet.k w) (L D) ∧
      pairTT (B.key.base w) (L A) (L D) = r • pairTT (B.key.base x) A D ∧
      intensity (B.key.base w) (L A) (L D) = r * intensity (B.key.base x) A D := by
  have hp : ∀ t ∈ B.arc i .out (Label.unpack y),
      B.fleet.Pass i .out (Label.unpack y) t ∧
      B.fleet.place i (Label.unpack y) t ∈ B.D :=
    fun t ht => ⟨by simpa using ht.2.1, by simpa using ht.2.2.1⟩
  have q := Key.LaneAPI.propagate G.core G.arc_conn hp
    (G.reel_amp _ A) (G.reel_amp _ D) (G.arc_seam hy.1) (arc_self hy)
  have e : B.reelF i ((Label.unpack y).pack (B.fleet.seam i .out)) = 1 := by
    simp [reelF, Micro.ampAlong_self]
  simp only [Label.pack_unpack, e, cmul_one] at q
  exact q

lemma reel_circle [Key.LaneAPI] {y} (hy : y ∈ B.sleeve i .out 12) {A}
    (c : circular (B.key.base (B.latch i y)) (B.fleet.k (B.latch i y)) A) :
    circular (B.key.base (B.fleet.map i y)) (B.fleet.k (B.fleet.map i y))
      (cmul (B.reelF i y) A) := by
  obtain ⟨a, -, b, -⟩ := G.reel_propagate hy A A c.1 c.1
  exact ⟨a, b.trans (by rw [c.2, smul_zero])⟩

end Globe

/-! ## Assembling a pure wave -/

/-- Prepared leading wave, at ordinary level. -/
structure Unison (B : Board θ) (φ : Scalar) (a : WaveFn) : Prop where
  echo : Repeats 1 (tx B.P 0, 0) (padded B.E) (fun _ => a)
  lit : B.BeamLit 1 a
  cd : ∀ p ∈ padded B.E, ContDiffAt ℝ ∞ a p
  wave : ∀ p ∈ padded B.E, B.key.W φ a p = 0
  musical : ∀ x ∈ B.E, Musical 1 1 (fun t => a (x,t))
  circle : ∀ x ∈ B.E, circular (B.key.base x) (grad φ x) (firstHarmonic a x)
  out {i y} : y ∈ B.sleeve i .out 12 → ∀ t, a (B.fleet.map i y,t) = B.gust i a (y,t)

/-- Goals for each patch. -/
structure Speck (B : Board θ) (i) (s) (p : WaveFn) : Prop where
  cd : ∀ w ∈ padded (B.sleeve i s 12), ContDiffAt ℝ ∞ p w
  bore : B.Bore i s 0 p
  musical : ∀ y ∈ B.sleeve i s 12, Musical 1 1 (fun t => p (y,t))
  circle : ∀ y ∈ B.sleeve i s 12, circular (B.key.base (B.fleet.map i y))
    (B.fleet.k (B.fleet.map i y)) (firstHarmonic p y)

namespace Portico

variable (G : B.Portico v j)
include G

lemma φ_per : Function.Periodic (grad j.φ) (tx B.P 0) :=
  fun _ => congrArg Prod.fst (G.cov_per _)

lemma φ_null {x} (hx : x ∈ B.rays 10) :
    quadChar (Reduced.body (B.key.base x)) (grad j.φ x) = 0 := by
  rw [G.phi_grad hx]
  exact G.core.null_lane hx.1.1 hx.2.1

private lemma sample {p : B.Swatches} (h : ∀ i s, B.Speck i s (p i s))
    {a} (e : ∀ i s, EqOn (B.lay i a) (p i s) (padded (B.sleeve i s 12)))
    (per : Repeats 1 (tx B.P 0, 0) (padded B.E) (fun _ => a)) (lit : B.BeamLit 1 a)
    {x} (hx : x ∈ B.E) :
    (∀ t, ContDiffAt ℝ ∞ a (x,t)) ∧
      Musical 1 1 (fun t => a (x,t)) ∧
      circular (B.key.base x) (grad j.φ x) (firstHarmonic a x) := by
  by_cases hn : x ∉ B.rays 10
  · refine ⟨fun t => contDiffAt_const.congr_of_eventuallyEq (G.dark_germ lit hx hn t), ?_⟩
    have z (t) : a (x,t) = 0 := (G.dark_germ lit hx hn t).eq_of_nhds
    simp only [firstHarmonic, z, harmon_zero]
    exact ⟨.zero, .zero⟩
  obtain ⟨i,s,k,y,hy,rfl⟩ := G.address (not_not.mp hn)
  have eq (u) (hu : u ∈ B.sleeve i s 12) (t) : a (B.deploy i k u,t) = p i s (u,t) := by
    have hp := per.zsmul one_ne_zero (fun p => G.E_per p.1) k (B.fleet.map i u,t) hu.2.2
    rw [one_zpow, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at hp
    rw [deploy, G.step_zsmul]
    exact (turns_one.mp hp false).trans (e i s (x := (u,t)) hu)
  have hy' : y ∈ B.sleeve i s 12 := sleeve_le (by norm_num) hy
  constructor
  · intro t
    have c := G.gather_cd hy k
    have hz : B.gather k (B.deploy i k y) ∈ B.sleeve i s 12 :=
      (G.gather_deploy hy k).symm ▸ hy'
    refine (((h i s).cd (_,t) hz).comp (_,t)
      ((c.comp (B.deploy i k y,t) contDiffAt_fst).prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
    have n := c.continuousAt.eventually (G.isOpen_sleeve.eventually_mem hz)
    filter_upwards [(continuous_fst.tendsto (_,t)).eventually
      (n.and (G.germ_deploy_gather hy k))] with ⟨x,t⟩ ⟨hu,he⟩
    exact (congrArg (fun v => a (v,t)) he.symm).trans (eq _ hu t)
  · simp only [firstHarmonic, eq y hy']
    rw [deploy, G.step_zsmul, G.base_per.zsmul k, G.φ_per.zsmul k, G.phi_grad (G.map_mem hy)]
    exact ⟨(h i s).musical y hy', (h i s).circle y hy'⟩

lemma unison {p : B.Swatches} (h : ∀ i s, B.Speck i s (p i s))
    {a} (e : ∀ i s, EqOn (B.lay i a) (p i s) (padded (B.sleeve i s 12)))
    (per : Repeats 1 (tx B.P 0, 0) (padded B.E) (fun _ => a)) (lit : B.BeamLit 1 a)
    (o : ∀ i, ∃ m, p i .out = B.gust i m) :
    B.Unison j.φ a := by
  have f := fun x => sample G h e per lit (x := x)
  have c := fun (p : Pad) hp => (f p.1 hp).1 p.2
  refine ⟨per, lit, c, ?_, fun x hx => (f x hx).2.1, fun x hx => (f x hx).2.2, ?_⟩
  · have u := G.bores (f := 0) one_ne_zero Repeats.zero per (fun _ _ _ _ _ => rfl)
      (fun _ => lit) (fun _ => c) (fun _ i s => by
        rw [Pi.zero_apply, ink_zero]
        exact (h i s).bore.congr (fun _ _ => rfl) (e i s).symm)
    exact fun p hp => (u false p hp).trans (neg_zero)
  · intro i y hy t
    obtain ⟨m, em⟩ := o i
    have eh := e i .out
    rw [em] at eh
    have seam := eh (x := (B.ringlet i .out (Label.unpack y),t)) (G.arc_seam hy.1)
    simp only [lay, ringlet_map, gust_seam] at seam
    refine (eh (x := (y,t)) hy).trans ?_
    simp only [gust, seam]

lemma leading_unison [Reduced.ReducedAPI] {a : Hy WaveFn} (h : Ev (B.Unison j.φ a))
    {seed : Fin B.count → Hy WaveFn}
    (e : ∀ {T}, B.key.Range T → ∀ i, Ev (EqOn a (seed i) (padded (B.key.overlap i T)))) :
    B.LeadingWave j.φ seed a where
  edge := e
  wave := h.mono Unison.wave
  frequency := h.mono fun h x hx => ⟨h.circle x hx, solo (h.musical x hx)⟩
  quad := by
    filter_upwards [h] with _ h
    intro x hx
    by_cases r : x ∈ B.rays 10
    · exact ⟨_, fun t => wave_fastQuad (G.core.base_good hx.1) (G.φ_null r) _
        (h.circle x hx) (solo (h.musical x hx)) t ((h.cd _ hx).differentiableAt (by decide))⟩
    exact ⟨_, fun t => by rw [jFast_congr (G.dark_germ h.lit hx r t), jFast_zero]⟩

end Portico

/-! ## Putting it together -/

structure Frond (B : Board θ) where
  halves : Hy (Fin B.count → Half → WaveFn)
  bump : Hy (Fin B.count → Label → ℝ)

def Frond.seed (d : B.Frond) (i : Fin B.count) : Hy WaveFn :=
  d.halves i .back + d.halves i .out

def Frond.Good (d : B.Frond) : Prop :=
  ∀ i, B.Petal i (d.halves i) (d.bump i)

def Frond.patch (d : B.Frond) : Hy B.Swatches :=
  fun i =>
    fun
    | .back => B.flick i (d.bump i)
    | .out => B.gust i (d.halves i .out)

def Frond.rem (d : B.Frond) : Hy B.Swatches :=
  fun i =>
    fun
    | .back => B.flickGap i (d.bump i)
    | .out => d.patch i .out

def Frond.amp (d : B.Frond) : Hy (AmpRaw B.count) :=
  (B.weave 1 (fun _ => d.rem) false, fun i => tweet (d.bump i))

namespace Stock

variable (G : B.Stock)
include G

lemma tip_per : Function.Periodic B.τ.tip.J B.P := by
  have e (t) : B.τ.tip.tip (t + B.P) = B.τ.tip.tip t + tx B.P 0 := by
    change (B.frame _).pt _ = (B.frame _).pt _ + _
    simp [Frame.Slot.pt, G.frame_per _, ← tx_add]
  intro t
  refine congrArg Cusp.View.J (Prod.ext rfl (Prod.ext (G.slots_per t) ?_))
  change B.key.base (B.τ.tip.tip _) = B.key.base (B.τ.tip.tip _)
  rw [e, G.base_per _]

lemma frond_patch (d : B.Frond) {l : Lilt θ} (hl : B.Level l)
    [UIdx] :
    EqOn (B.lay i (B.carrierFilm l d.amp)) (d.patch i s) (padded (B.sleeve i s 12)) := by
  rintro ⟨y,t⟩ hy
  dsimp only [lay]
  rw [carrierFilm_apply, Pi.add_apply, leading_apply, hl]
  simp only [Frond.amp, G.weave_map _ _ hy]
  cases s with
  | out =>
    rw [G.chimeIn_map_out _ hy, Matrix.mulVec_zero, add_zero]
    rfl
  | back =>
    rw [G.chimeIn_map_back _ hy, Fleet.map_time]
    simp only [Frond.patch, Frond.rem, flick, flickGap, gapL]
    have j : (B.line i).J 0 (y 0) = B.τ.tip.J (y 0) * B.tag.r.msg (y 0) :=
      congrFun (B.deck i).J_zero _
    rw [j, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      sub_add_cancel]

lemma one_allowed : B.Allowed false 1 := by
  have hp : 0 < B.τ.γ := mul_pos (by unfold Turf.α; positivity) G.κ_pos
  refine ⟨fun _ => .of_forall (norm_one), .const _, .of_forall ?_⟩
  intro
  rw [norm_one, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) G.P_pos.le

variable [Key.LaneAPI] [RetAPI] {d : B.Frond} (h : d.Good)
include h

lemma patch_spec (i s) :
    B.AmpBit 1 1 B.ω.slim 1 i s (d.rem i s) ∧
      Ev (B.Speck i s (d.patch i s)) := by
  cases s
  case back =>
    refine ⟨G.flick_bit (h i), (h i).bump_tame.cd.mono fun c =>
      ⟨fun _ hp => G.flick_blob c hp, G.flick_bore _, fun y _ => flick_mus .., ?_⟩⟩
    intro y hy
    simp only [Frond.patch]
    rw [flick_harmon]
    exact circle_scale (G.wickOn_spec hy).1 _
  case out =>
    have hT : B.key.Range B.key.low :=
      ⟨le_rfl, mul_lt_mul_of_pos_right (by norm_num) G.fleet_core.L_pos⟩
    have m := (h i).pure .out hT
    obtain ⟨b,e⟩ := G.gust_spec G.one_allowed hT ((h i).reg .out hT) m
    refine ⟨b, ?_⟩
    filter_upwards [b.sleeve.cd, e, b.musical, m, (h i).equation .out hT] with _ c e mu m eqn
    refine ⟨c,e,mu,?_⟩
    intro y hy
    obtain ⟨hx, l, on, -⟩ := G.seam_lane (i := i) (s := .out) hT (by norm_num) hy.1
    simp only [Frond.patch]
    rw [B.gust_harmon _ y _ (m _ hx).trig.continuous]
    exact G.reel_circle hy (eqn _ hx l on).1

lemma sow :
    (B.ampRaw false 1).Ok B.ω.slim 1 (fun _ => d.amp) ∧ Ev (SongRange 1 1 d.amp) := by
  obtain ⟨ok,r⟩ := G.weave_ok (v := fun _ => d.rem) (f := fun _ i => tweet (d.bump i))
    (.of_forall one_ne_zero) (fun _ i s => (G.patch_spec h i s).1) (fun _ i => G.signal (h i))
  exact ⟨ampRaw_dup ok false, r false⟩

end Stock

namespace Portico

variable [Key.LaneAPI] [RetAPI] (G : B.Portico v j) {d : B.Frond} (h : d.Good)
variable {l : Lilt θ} (hl : B.Level l)
include G h

section
include hl

lemma pureWave : Ev (B.Unison j.φ (B.carrierFilm l d.amp)) := by
  obtain ⟨a,e,-⟩ := amp_ok.mp (G.sow h).1
  have jp : Function.Periodic (B.stem l).J B.P := by rw [hl]; exact G.tip_per
  filter_upwards [(a false).rule, e,
    eventually_all.mpr (fun i => eventually_all.mpr fun s => (G.patch_spec h i s).2)]
    with _ a e patches
  exact G.unison patches (fun _ _ => G.frond_patch d hl)
    (G.carrierFilm_repeats (a := fun _ => d.amp) jp (fun _ => a) e)
    (fun _ => G.carrierFilm_zero l a.duty)
    (fun i => ⟨d.halves i .out, rfl⟩)

lemma pureReed : B.Reed B.ω.slim 1 (B.carrierFilm l d.amp) where
  cd := (G.pureWave h hl).mono Unison.cd
  musical := ⟨1, (G.pureWave h hl).mono Unison.musical⟩
  edge hT i := (G.amp_edge (i := i) G.one_allowed hT (G.sow h).1 false).congr
    ((G.core.overlap_open i hT).preimage continuous_fst)
    (.of_forall fun hx => B.carrierFilm_off (G.lamp_off (G.edge_off hT hx)) ..)
  support hw := ((amp_ok.mp (G.sow h).1).2.2 false _ hw).mono fun a _ => G.carrierFilm_zero l a

lemma pureEdge (hT : B.key.Range T) (i) :
    Ev (EqOn (B.carrierFilm l d.amp) (d.seed i) (padded (B.key.overlap i T))) := by
  refine (G.pureReed h hl).matching hT G (b := fun s => d.halves i s)
    (fun s => (h i).reg s hT) ?_ ?_
  · intro s
    filter_upwards [G.pureWave h hl, (h i).equation s hT] with _ u e
    rintro ⟨x,t⟩ ⟨hx, r, on, -⟩
    exact (u.wave (x,t) (G.edge_inside hT hx)).trans ((e x hx r on).2 t).2.symm
  · intro s
    filter_upwards [G.flick_seam (h i) hT] with _ e
    intro r hr t
    have k := G.frond_patch d hl (x := (B.ringlet i s r, t))
      (G.arc_seam (hr.trans (by norm_num)))
    simp only [lay, ringlet_map] at k
    rw [k]
    cases s with
    | back => exact e r hr t
    | out => exact gust_seam ..

end

theorem burst [Reduced.ReducedAPI] : B.Burst j.φ d.seed d.amp where
  ok := (G.sow h).1
  mirror := (G.sow h).2.mono fun h => by simpa using h.mirror
  tuned := (G.sow h).2.mono SongRange.tuned
  leading hl := G.leading_unison (G.pureWave h hl) (G.pureEdge h hl)

end Portico
end

/-!
# Pressure shifts and the beam solvers

For a wave shift at given strength, take the interior response
and continue it outside as a homogeneous solution (`puff`).
By TT propagation, the pressure constraint received on the edge
implies that the wave–wave mean cross term in the exterior
precisely accounts for the force contribution from the broadcast.
Handle the log dependence polynomially.

Includes the concluding solver assembly (`BeamSolverAPI`).
-/

open EAlg.Reduced Branching.Stab.Port SmoothBranching.Stab.Port Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control

variable {B : Board θ} {j : Beam} {v : Show θ} {T : ℝ}

namespace Portico

variable (G : B.Portico v j)
include G

lemma cross_echo {a} (u : B.Unison j.φ a) {z : ℂ} {b : Duo WaveFn}
    (e : Repeats z (tx B.P 0, 0) (padded B.E) b)
    (c : ∀ k, ∀ p ∈ padded B.E, ContDiffAt ℝ ∞ (b k) p) :
    Repeats z (tx B.P 0) B.E (fun k => B.crossMean j.φ a (b k)) := by
  intro x hx
  unfold crossMean circleMean
  have ct {f : WaveFn} (cf : ∀ p ∈ padded B.E, ContDiffAt ℝ ∞ f p) :
      Continuous (fun t => jFast f (x,t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (reads_jFast.cd (m := 0) ((cf (x,t) hx).of_le (by decide))).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
  refine Turns.smul (Turns.intervalIntegral (fun t _ => ?_) (fun k =>
    ((ContinuousLinearMap.continuous _ |>.comp (ct u.cd)).clm_apply
      (ct (c k))).intervalIntegrable ..)) _
  have s := G.repeat_fast e c (x,t) hx
  have h := repeats_one_diag.mp (G.repeat_fast u.echo fun _ => u.cd) (x,t) hx
  rw [Prod.mk_add_mk, add_zero] at s h
  simp only [h, G.base_per _, G.param_per _, G.φ_per _]
  exact s.clm _

lemma cross_dark {a} (u : B.Unison j.φ a) {x} (hx : x ∈ B.E) (hn : x ∉ B.rays 10) (b) :
    B.crossMean j.φ a b x = 0 := by
  unfold crossMean
  simp only [fun t => jFast_congr (G.dark_germ u.lit hx hn t), jFast_zero, map_zero,
    _root_.zero_apply]
  exact circleMean_zero

end Portico

/-! ## A principle for pressure propagation -/

/-- Condition supplied from the wave messages. -/
structure Plume (B : Board θ) (T : ℝ) (a b : WaveFn) (Z : Fin B.count → Density) : Prop where
  cd : ∀ p ∈ padded B.E, ContDiffAt ℝ ∞ b p
  per : ∀ x ∈ B.E, Function.Periodic (fun t => b (x,t)) (2 * π)
  back {i y} : y ∈ B.sleeve i .back 10 → ∀ t, b (B.fleet.map i y,t) = 0
  out {i y} : y ∈ B.sleeve i .out 10 → ∀ t, b (B.fleet.map i y,t) = B.gust i b (y,t)
  pressure (i) : B.key.Pressure i T a (Z i) b

/-- Condition supplied by broadcast. -/
structure Vent (B : Board θ) (Z : Fin B.count → Density) (f : MeanFn) : Prop where
  off {x} : x ∈ B.E → (∀ i k l, ¬ B.fleet.Echo i k .out l x) → f x = 0
  out {x i l} : x ∈ B.E → B.fleet.On i .out l x → f x = -B.key.emission i (Z i) x
  trim {l} : 10 ≤ B.fleet.size l → ∀ i, Z i l = 0

namespace Portico

variable (G : B.Portico v j)
include G

variable {a} (u : B.Unison j.φ a)
include u
section

variable {i : Fin B.count} {y : Sp}
variable {b Z} (p : B.Plume T a b Z)
include p

lemma hits [ReducedAPI] {x} (hx : x ∈ B.rays 10)
    (lor : lorOK (B.key.base x) (B.fleet.k x) (firstHarmonic b x)) :
    B.crossMean j.φ a b x =
      -intensity (B.key.base x) (firstHarmonic a x) (firstHarmonic b x) •
        emit (B.key.base x) (B.fleet.k x) := by
  have e := G.phi_grad hx
  change _ = B.fleet.k x at e
  rw [← e] at lor ⊢
  exact wave_cross (G.core.base_good hx.1.1) (G.φ_null hx) _ (u.circle x hx.1).1
    (solo (u.musical x hx.1)) lor (fun _ => (u.cd _ hx.1).of_le (by decide))
    (fun _ => (p.cd _ hx.1).of_le (by decide)) (p.per x hx.1)

omit G u p in
private lemma carry {m : WaveFn} (c : ∀ x ∈ padded B.E, ContDiffAt ℝ ∞ m x)
    (hx : B.latch i y ∈ B.E)
    (h : ∀ t, m (B.fleet.map i y,t) = B.gust i m (y,t)) :
    firstHarmonic m (B.fleet.map i y) = cmul (B.reelF i y) (firstHarmonic m (B.latch i y)) :=
  (congrArg (harmon 1) (funext h)).trans (B.gust_harmon _ _ _
    (continuous_iff_continuousAt.mpr fun t => (c (_,t) hx).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)))

lemma fly [Key.LaneAPI] (hT : B.key.Range T) (hy : y ∈ B.sleeve i .out 10) :
    let w := B.fleet.map i y
    lorOK (B.key.base w) (B.fleet.k w) (firstHarmonic b w) ∧
    intensity (B.key.base w) (firstHarmonic a w) (firstHarmonic b w) =
      B.fleet.flux i w * Z i (Label.unpack y) := by
  dsimp only
  have hy' : y ∈ B.sleeve i .out 12 := sleeve_le (by norm_num) hy
  have hx : B.latch i y ∈ B.rays 10 :=
    G.edge_lane hT (G.seam_lane hT (by norm_num) hy.1)
  have on : B.fleet.On i .out (Label.unpack y) (B.latch i y) :=
    G.core.seam_on i _ (hy.1.trans (by norm_num))
  obtain ⟨lor,press⟩ := p.pressure i (B.latch i y) (G.seam_lane hT (by norm_num) hy.1).1
    _ on hy.1
  have c := (u.circle _ hx.1).1
  rw [G.phi_grad hx] at c
  obtain ⟨-, f, -, e⟩ := G.reel_propagate hy' _ _ c lor
  change _ = B.fleet.flux i _ * _ at press
  rw [carry p.cd hx.1 (p.out hy), carry u.cd hx.1 (u.out hy'), e, press, ← mul_assoc,
    div_mul_cancel₀ _ (G.fleet_core.flux_pos G.fleet_core.smoothD on hx.1.1).ne']
  exact ⟨f, rfl⟩

lemma cross_sleeve [ReducedAPI] [Key.LaneAPI] (hT : B.key.Range T)
    {f} (vf : B.Vent Z f) {s} (hy : y ∈ B.sleeve i s 16) :
    B.crossMean j.φ a b (B.fleet.map i y) = f (B.fleet.map i y) := by
  have hx := hy.2.2
  have on : B.fleet.On i s (Label.unpack y) (B.fleet.map i y) := hy.2.1.on
  have tiny : B.fleet.map i y ∈ B.rays 10 ↔ B.fleet.size (Label.unpack y) < 10 := by
    rw [← G.fleet_core.on_label on]
    exact ⟨fun h => h.2.2, fun e => ⟨hx, on.lanes, e⟩⟩
  cases s
  case back =>
    rw [vf.off hx (fun _ _ _ e => by cases (G.fleet_core.unique on.echo e).2.2.1)]
    by_cases hr : B.fleet.map i y ∈ B.rays 10
    · have z : firstHarmonic b (B.fleet.map i y) = 0 :=
        (congrArg (harmon 1) (funext (p.back ⟨tiny.mp hr,hy.2⟩))).trans (harmon_zero _)
      rw [G.hits u p hr (by rw [z]; exact .zero), z, intensity_zero_right,
        neg_zero, zero_smul]
    exact G.cross_dark u hx hr b
  case out =>
    rw [vf.out hx on, G.core.emission_on _ on]
    by_cases hr : B.fleet.map i y ∈ B.rays 10
    · obtain ⟨lor,e⟩ := G.fly u p hT ⟨tiny.mp hr,hy.2⟩
      rw [G.hits u p hr lor, e, neg_smul]
      rfl
    rw [G.cross_dark u hx hr, vf.trim (not_lt.mp (mt tiny.mpr hr)), mul_zero, zero_smul,
      neg_zero]

end

lemma stress [ReducedAPI] [Key.LaneAPI] (hT : B.key.Range T) {z : ℂ} (hz : z ≠ 0)
    {b : Duo WaveFn} {Z : Duo (Fin B.count → Density)} (p : ∀ k, B.Plume T a (b k) (Z k))
    (eb : Repeats z (tx B.P 0, 0) (padded B.E) b)
    {f} (vf : ∀ k, B.Vent (Z k) (f k))
    (ef : Repeats z (tx B.P 0) B.E f) :
    ∀ k, EqOn (B.crossMean j.φ a (b k)) (f k) B.E := by
  intro k x hx
  by_cases hl : x ∈ B.fleet.lanes
  · have r : x ∈ B.rays 16 := ⟨hx,hl,B.fleet.label_small hl⟩
    exact G.echo_eq hz
      ((G.cross_echo u eb fun k => (p k).cd).mono inter_subset_left)
      (ef.mono inter_subset_left)
      (fun k _ _ _ hy => G.cross_sleeve u (p k) hT (vf k) hy) k x r
  rw [G.cross_dark u hx (fun hr => hl hr.2.1), (vf k).off hx (fun _ _ _ e => hl e.lanes)]

end Portico

/-! ## Getting the forcing condition -/

variable {z : Hy ℂ}

namespace Globe

variable (G : B.Globe)
include G

lemma twined_echo {F} (hf : B.key.Twined z F) :
    Ev (Repeats z (tx B.P 0) B.E (fun k => (F (probe k)).uncurry)) := by
  have e : probe = Duo.key := by funext k; cases k <;> rfl
  filter_upwards [hf.shift] with _ s
  rw [e]
  intro x _ k
  have h := s (Duo.key k) (x 0)
  rw [show B.key.fleet.P = B.P from G.period] at h
  simp only [Ground.uncurry, sp_add, sp_tx, add_zero, Pi.add_apply]
  change F _ (_ + B.P) _ = _
  rw [h]
  conv_lhs => rw [← Duo.cx_ofCx F]
  rfl

end Globe

lemma channel_vent {δ r : Hy ℝ} (hd : δ ≺ 1) (hr : r ≺ 1)
    {dev h F y a p Z} (c : B.key.Channel v δ r dev h F y a p Z) :
    Ev (B.Vent (fun i => Z i) (F.uncurry - a.force.uncurry)) := by
  filter_upwards [c.force_off, eventually_all.mpr c.force_on,
    eventually_all.mpr (fun i => (c.visit i).emits.support),
    B.duty_label_size hd hr (show (0:ℝ)<10 by norm_num)]
    with _ off on sup sz
  exact ⟨fun hx hn => sub_eq_zero.mpr (off _ hx hn).symm,
    fun hx hl => (neg_sub _ _).symm.trans (congrArg Neg.neg (on _ _ hx _ hl)),
    fun hn i => of_not_not (fun h => hn.not_gt (sz _ (sup i h)))⟩

/-! ## Getting the wave condition -/

lemma pressure_eq {i a b a' b' Z}
    (p : B.key.Pressure i T a Z b)
    (ea : EqOn a' a (padded (B.key.overlap i T)))
    (eb : EqOn b' b (padded (B.key.overlap i T))) :
    B.key.Pressure i T a' Z b' := by
  intro x hx l on hl
  have e : firstHarmonic a' x = firstHarmonic a x :=
    congrArg (harmon 1) (funext fun t => ea (x := (x,t)) hx)
  have d : firstHarmonic b' x = firstHarmonic b x :=
    congrArg (harmon 1) (funext fun t => eb (x := (x,t)) hx)
  rw [e,d]
  exact p x hx l on hl

lemma Globe.puff_out (G : B.Globe) {i y} (hy : y ∈ B.sleeve i .out 12) (w z k t) :
    B.puff z w k (B.fleet.map i y,t) = B.gust i (B.puff z w k) (y,t) := by
  rw [G.puff_map w hy, puffPiece]
  have hx : B.ringlet i .out (Label.unpack y) ∈ B.sleeve i .out 12 := G.arc_seam hy.1
  have e := G.puff_map w hx z k t
  rw [ringlet_map, puffPiece] at e
  rw [gust_seam] at e
  simp only [gust, e]

namespace Portico

variable (G : B.Portico v j)
include G

lemma puff_plume {a : Hy WaveFn} {seed : Fin B.count → Hy WaveFn}
    {Z : Bool → Fin B.count → Hy Density}
    {w : Hy (Slot B.key → WaveFn)}
    (h : B.Blast j z 1 0 (B.puff z w))
    (ea : ∀ i, Ev (EqOn a (seed i) (padded (B.key.overlap i T))))
    (eb : B.OnEdge T (B.puff z w) (fun q => w q))
    (p : ∀ q, Ev (B.key.Pressure q.1 T (seed q.1) (Z q.2 q.1) (w q))) (k) :
    Ev (B.Plume T a (B.puff z w k) (fun i => Z k i)) := by
  obtain ⟨_,m⟩ := (h.reed k).musical
  filter_upwards [(h.reed k).cd, m,
    eventually_all.mpr ea, eventually_all.mpr eb, eventually_all.mpr p]
    with _ c m ea eb p
  exact ⟨c, fun x hx => (m x hx).trig.periodic,
    fun hy => G.puff_map w (sleeve_le (by norm_num) hy) z k,
    fun hy => G.puff_out (sleeve_le (by norm_num) hy) w z k,
    fun i => pressure_eq (p (i,k)) (ea i) (eb (i,k))⟩

end Portico

/-! ## Dependence on log -/

lemma puff_poly {w : ℝ → Slot B.key → WaveFn} {d}
    (h : ∀ q, P1 d (fun r => w r q)) (z) :
    P1 d (fun r => B.puff z (w r)) := by
  have piece (k i s y t) : P1 d (fun r => B.puffPiece (w r) k i s (y,t)) := by
    cases s with
    | back => exact P1.zero
    | out =>
      exact ((h (i,k)).apply (B.key.seam i .out (Label.unpack y),t)).map
        (Matrix.mulVecLin (B.reelF i y))
  refine P1.pi fun k => P1.pi ?_
  rintro ⟨x,t⟩
  simp only [puff, weave, stitch]
  split
  · simp only [zMix_def, spread, Pi.sub_apply, Pi.smul_apply]
    exact ((piece ..).const_smul _).sub ((piece ..).const_smul _)
  · exact P1.zero

def response (B : Board θ) (z : Hy ℂ) (w : Slot B.key → Hy (ℝ → WaveFn)) :
    Hy (ℝ → Duo WaveFn) :=
  fun r => B.puff z (fun q => w q r)

lemma response_poly {w : Slot B.key → Hy (ℝ → WaveFn)}
    (h : ∀ q, ∃ d, Ev (P1 d (w q)))
    (e : ∀ r : ℝ, B.OnEdge T (B.response z w r) (fun q => w q r)) :
    (∃ d, Ev (P1 d (B.response z w))) ∧
      ∀ q, Ev (∀ r, EqOn (B.response z w r q.2) (w q r) (padded (B.key.overlap q.1 T))) := by
  choose m hm using h
  obtain ⟨d,hmax⟩ := (finite_range m).bddAbove
  have hw : Ev (∀ q, P1 d (w q)) :=
    eventually_all.mpr fun q => (hm q).mono fun h => h.mono (hmax ⟨q,rfl⟩)
  have hp : Ev (P1 d (B.response z w)) :=
    hw.mono fun h => puff_poly (w := fun r q => w q r) h z
  refine ⟨⟨d,hp⟩, fun q => ?_⟩
  filter_upwards [hw,hp,eventually_all.mpr (fun i : Fin (d+1) => e i.val q)] with _ hw hp e
  intro r x hx
  exact congrFun (((hp.apply q.2).apply x).ext ((hw q).apply x)
    (fun i hi => e ⟨i,Nat.lt_succ_of_le hi⟩ hx)) r

/-! ## Shift answer theorem -/

namespace Portico

variable (G : B.Portico v j) [Key.LaneAPI] [ReducedAPI]
include G

lemma reply (hz : B.Allowed true z) (hT : B.key.Range T) {a : Hy WaveFn}
    {seed : Fin B.count → Hy WaveFn}
    (u : Ev (B.Unison j.φ a))
    (ea : ∀ i, Ev (EqOn a (seed i) (padded (B.key.overlap i T))))
    {f : Duo (Hy MeanFn)}
    {Z : Bool → Fin B.count → Hy Density}
    (vf : ∀ k, Ev (B.Vent (fun i => Z k i) (f k)))
    (ef : Ev (Repeats z (tx B.P 0) B.E (fun k => f k)))
    {w : Slot B.key → Hy (ℝ → WaveFn)}
    (em : ∀ q, B.key.Emits q.1 T (seed q.1) (Z q.2 q.1) (w q)) :
    B.ShiftReply j.φ z T a w f (B.response z w) := by
  have shot (r : ℝ) :
      B.Blast j z 1 0 (B.response z w r) ∧
      B.OnEdge T (B.response z w r) (fun q => w q r) :=
    G.deliver (w := fun q => w q r) hz hT (fun q => (em q).wave r)
  obtain ⟨hp,he⟩ := response_poly (fun q => (em q).poly) (fun r => (shot r).2)
  refine ⟨hp,he,fun r => (shot r).1.shout,
    fun r k => (shot r).1.wave.mono fun h y hy => (h k y hy).trans (neg_zero), ?_⟩
  intro r k
  obtain ⟨b,e⟩ := shot r
  have g := G.puff_plume (w := fun q => w q r) (Z := Z) b ea e
    (fun q => (em q).pressure r)
  filter_upwards [u, hz.freq_nonzero, eventually_all.mpr g,
    (amp_ok.mp (b.shout.ok true)).2.1, eventually_all.mpr vf, ef]
    with _ u hz p eb vf ef
  exact G.stress u hT hz (Z := fun k i => Z k i) (f := fun k => f k) p eb vf ef k

variable [RetAPI] [Tracks]

theorem shift {d : B.Frond} (good : d.Good) :
    B.ShiftPlayer v j.φ d.seed d.amp := by
  intro l z T δ r dev h F y song p Z w hl hz hT hd hr hf b em
  refine ⟨_, G.reply hz hT (G.pureWave good hl) (G.pureEdge good hl hT)
    (Z := Z) (fun k => channel_vent hd hr (b.channel k)) ?_ em⟩
  filter_upwards [G.twined_echo hf, G.twined_echo b.force] with _ e e'
  exact e.sub e'

theorem beams {d : B.Frond} (good : d.Good) : B.Beams v j.φ d.seed d.amp :=
  ⟨G.phase, G.wave, G.burst good, G.shift good⟩

end Portico

/-! ## Independent gains -/

namespace Frond

/-- Nodewise gain on interior seeds. -/
def tint (d : B.Frond) (g : Hy (Fin B.count → ℝ)) : B.Frond where
  halves i := g i • d.halves i
  bump i := g i • d.bump i

lemma twitch (b) (r : ℝ) (x) : tweet (r • b) x = r • tweet b x := by
  simp [tweet,mul_smul]

lemma tinted (d : B.Frond) (g : Hy (Fin B.count → ℝ)) [UIdx] (i s x) :
    (d.tint g).rem i s x = g i • d.rem i s x := by
  cases s <;>
    simp only [rem,tint,patch,gust,flickGap,Pi.smul_apply,twitch,Matrix.mulVec_smul]

/-- The woven amplitude (including signal) depends linearly on all gains. -/
def paint (d : B.Frond) [UIdx] : (Fin B.count → ℝ) →ₗ[ℝ] AmpRaw B.count where
  toFun g := (d.tint g).amp
  map_add' g h := by
    refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
    · simp only [Prod.fst_add, Pi.add_apply,amp,weave,stitch]
      split
      · simp [zMix_def,Duo.key,spread,tinted,add_smul]
      · simp
    · simp [amp,tint,twitch,← add_smul]
  map_smul' r g := by
    refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
    · simp only [RingHom.id_apply,Prod.smul_fst, Pi.smul_apply,amp,weave,stitch]
      split
      · simp [zMix_def,Duo.key,spread,tinted,mul_smul]
      · simp
    · simp [amp,tint,twitch,mul_smul]

private lemma scale_bound {β : Budget} {U : Set (Sp × ℝ)} {f : Hy WaveFn}
    (h : BoundedOn β U f) {a : Hy ℝ} (ha : a ≲[β] 1) : BoundedOn β U (a • f) where
  jet x hx := ((h.jet x hx).const_smul ha).mono (.of_ev_eq (.of_forall (one_mul _)))
  smooth := h.smooth.mono fun d x hx => contDiffAt_const.smul (d x hx)
  bounded := by
    filter_upwards [h.bounded, h.smooth] with i b m j
    obtain ⟨C, hC⟩ := b j
    refine ⟨‖a‖*C, fun x hx => ?_⟩
    have d : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    rw [jnorm_const_smul _ ((m _ hx).of_le d)]
    exact mul_le_mul_of_nonneg_left (hC _ hx) (norm_nonneg _)

private lemma scale_petal {i : Fin B.count} {a : Hy ℝ} {v : Hy (Half → WaveFn)}
    {b : Hy (Label → ℝ)} (h : B.Petal i v b) (ha : a ≲[B.ω.slim] 1) :
    B.Petal i (a • v) (a • b) where
  bump_tame := ⟨h.bump_tame.cd.mono fun d => contDiff_const.smul d, fun x =>
    ((h.bump_tame.jets x).const_smul ha).mono (.of_ev_eq (.of_forall (one_mul _)))⟩
  bump_support l hl :=
    h.bump_support l (hl.mono fun hx => right_ne_zero_of_smul (show a • b l ≠ 0 from hx))
  seam := h.seam.mono fun j l hl => by
    simp only [Pi.smul_apply, harmon_smul, j l hl, smul_smul, smul_eq_mul]
  reg s _ hd := by
    let w := h.reg s hd
    refine ⟨scale_bound w.regular ha, ?_, fun z hz hn =>
      w.support _ hz (hn.mono fun hx => right_ne_zero_of_smul (show a • v s z ≠ 0 from hx))⟩
    obtain ⟨m,r⟩ := w.musical
    exact ⟨m,r.mono fun r x hx => (r x hx).const_smul _⟩
  pure s _ hd := (h.pure s hd).mono fun r x hx => (r x hx).const_smul _
  equation s _ hd := (h.equation s hd).mono fun j x hx l o => by
    obtain ⟨c,k⟩ := j x hx l o
    refine ⟨?_,fun t => ?_⟩
    · simp only [Pi.smul_apply,harmon_smul]
      exact circle_scale c _
    obtain ⟨t',e⟩ := k t
    constructor
    · rw [← LC.transportL_apply] at t'
      change (B.key.lc x).transport _ (j1 (a • fun y => v s (y,t)) x) = 0
      have j1_scale (f : MeanFn) : j1 (a • f) x = a • j1 f x :=
        Prod.ext rfl (funext fun _ => pd_const_smul _)
      rw [← LC.transportL_apply,j1_scale,map_smul,t',smul_zero]
    · rw [Key.W, ← LC.transportL_apply] at e ⊢
      rw [Pi.smul_apply, jFast_smul, Prod.smul_snd, Prod.smul_fst, map_smul,e,smul_zero]

lemma good_tint {d : B.Frond} (h : d.Good) {g : Hy (Fin B.count → ℝ)}
    (hg : ∀ i, g i ≲[B.ω.slim] 1) :
    (d.tint g).Good :=
  fun i => scale_petal (h i) (hg i)

end Frond

end Board
end

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open SmoothBranching.Ultra Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Ray.Layout

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Bouquet]

def frond (e : Cal.Env) : (board e).Frond where
  halves := fun i => Bouquet.halves e i
  bump := fun i => Bouquet.bump e i

def tintLevel (e : Cal.Env) (i : Fin (Base.count e)) : Cue e →L[ℝ] ℝ :=
  (Base.level e i).comp (ContinuousLinearMap.fst ..)

@[instance_reducible] def provideSprig : Sprig :=
  ⟨fun e => (frond e).paint ∘ₗ LinearMap.pi (fun i => (tintLevel e i).toLinearMap)⟩

variable [Requested] [Wick] [Ignite] [BouquetAPI]

lemma frond_good {e} (he : Requested.valid e) : (frond e).Good := by
  intro i
  have h := (BouquetAPI.good he i).edge
  rw [Ignite.match_wick] at h
  exact h

variable [Suit] [GlobeAPI] [Key.LaneAPI] [Reduced.ReducedAPI] [RetAPI] [Tracks]

theorem provideBeamSolverAPI :
    @BeamSolverAPI _ _ _ _ _ _ _ _ _ provideSprig _ := by
  let := provideSprig
  refine ⟨?_⟩
  intro e he p hp
  let g : Hy (Fin (Base.count e) → ℝ) := fun i => tintLevel e i p
  have hg (i) : g i ≲[(board e).ω.slim] 1 := by
    have l : ‖g i‖ ≲[(board e).ω.slim] 1 :=
      ((JAt.id (s := True) (x := @p) ((board e).ω.slim.of_bound hp)).map (tintLevel e i)).val
    ugrow [l]
  have seed : ((frond e).tint g).seed = fun i [UIdx] => Base.level e i p.1 • Bouquet.seed e i := by
    funext i j
    exact (smul_add (g i) (Bouquet.halves e i .back) (Bouquet.halves e i .out)).symm
  have beams := (GlobeAPI.portico he).beams (Board.Frond.good_tint (frond_good he) hg)
  rw [seed] at beams
  exact beams

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Exterior.provideSprig
  Stabilization.Branching.Stab.Laser.Exterior.provideBeamSolverAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
