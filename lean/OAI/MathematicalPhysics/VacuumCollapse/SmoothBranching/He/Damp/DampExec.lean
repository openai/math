module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp.DampDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import Mathlib.Tactic.ScopedNS

/-!
# Operator estimates for detuning (Hc8.1)

Provider of `DampAPI`. From right to left, transport is order one,
spatial multiplications (and the mean-removal term) are bounded on
all levels, and savings or variation estimates come at the high-pass
step. For localization in the smooth class we exploit the Fourier
formula **after** multiplying by the inner pad. Localization at
distributional order here only needs the exact support properties.
Temporal cube estimates are especially simple: only the outer
scalar pulse varies in time.

Here we also verify the finite-execution claim for deploying the
detuning operator during verification. See `Good.single_box`: the
mean and coefficients are integrated in physical space; a finite
sum gives the frequency correction. In the `Comp` calculus this
gives the detuning step by `Armed.step`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions

open Ground Micro _root_.Filter
open scoped Topology _root_.ContDiff
open scoped FastInstances

variable {P : ℝ} {d : Damp}

local notation "Lat" => Λ 3

/-! ## High pass bounds -/

lemma gain_high (q : ℝ) {p : ℝ} (hp' : 0 ≤ p) (k : ℝ) :
    Bd (sob (q+p)) (sob q) (high k) (|k⁻¹| ^ p) := by
  apply bd_diagOp (by positivity)
  intro l
  rw [sob_apply, sob_apply, Complex.norm_real, Real.norm_eq_abs]
  set b := brk (freq l)
  have hb : 0 < b := brk_pos _
  change b ^ q * |Real.smoothTransition (b / k - 1)| ≤ _
  rcases le_total (b/k) 1 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), abs_zero, mul_zero]
    positivity
  rw [div_eq_mul_inv] at h
  have he : 1 ≤ b * |k⁻¹| := h.trans (by gcongr; exact le_abs_self _)
  rw [Real.rpow_add hb, mul_left_comm (|k⁻¹| ^ p), mul_comm (|k⁻¹| ^ p),
    ← Real.mul_rpow hb.le (abs_nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_mul_of_nonneg_left ((Real.smoothTransition.le_one _).trans
    (Real.one_le_rpow he hp')) (by positivity)

open Real.smoothTransition in
lemma trans_lip :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x-y| := by
  obtain ⟨k, hk⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let f (x : ℝ) := min 1 (max 0 x)
  have fr x : f x ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  have e x : Real.smoothTransition (f x) = Real.smoothTransition x := by
    unfold f
    rcases le_total x 0 with h|h
    · rw [max_eq_left h, min_eq_right zero_le_one, zero_of_nonpos h, zero_of_nonpos le_rfl]
    rw [max_eq_right h]
    rcases le_total x 1 with g|g
    · rw [min_eq_right g]
    rw [min_eq_left g, one_of_one_le g, one_of_one_le le_rfl]
  have hf : LipschitzWith 1 f := by
    simpa [f] using (LipschitzWith.const 1).min ((LipschitzWith.const 0).max LipschitzWith.id)
  refine ⟨k+1, by positivity, fun x y => ?_⟩
  rw [← e x, ← e y, ← Real.dist_eq, ← Real.dist_eq]
  apply (hk.dist_le_mul _ (fr x) _ (fr y)).trans
  gcongr
  · exact le_add_of_nonneg_right zero_le_one
  · simpa using hf.dist_le_mul x y

/-- Common form for a cutoff estimate or difference estimate. -/
def Saving (r q : ℝ) (cost : ℝ → ℝ → ℝ) (slots : ℝ → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k l, slots k l →
    Bd (sob r) (sob q) (high k - high l) (C * cost k l)

lemma gain (q : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Saving (q+p) q (fun k _ => |k⁻¹| ^ p) (fun _ l => l = 0) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rintro k _ rfl
  rw [high_off, sub_zero, one_mul]
  exact gain_high q hp k

lemma save_sub (q : ℝ) :
    Saving (q+1) q (fun k l => |k⁻¹-l⁻¹|) (fun _ _ => True) := by
  obtain ⟨C, hc, h⟩ := trans_lip
  refine ⟨C, hc, fun k l _ => ?_⟩
  rw [high, high, ← map_sub]
  apply bd_diagOp (by positivity)
  intro i
  rw [sob_apply, sob_apply, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hp, hp]
  set b := brk (freq i)
  have hb : 0 < b := brk_pos _
  refine (mul_le_mul_of_nonneg_left (h _ _) (by positivity)).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_right, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul,
    abs_of_pos hb, Real.rpow_add hb, Real.rpow_one]
  ring

/-! ## Multipliers and Fourier bounds -/

structure Ink (f : SpEl ℝ) : Prop where
  per : TPer f
  cd : ContDiff ℝ ∞ f

abbrev ic (f : SpEl ℝ) : SpEl ℂ := fun x => f x

variable {f : SpEl ℝ}

lemma Ink.cdC (h : Ink f) (m : ℕ) : ContDiff ℝ m (ic f) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp h.cd _)

lemma Ink.perC (h : Ink f) : TPer (ic f) := h.per.map _

lemma Ink.op (h : Ink f) (q : ℝ) : Maps (sob q) (sob q) (mulOp (ic f)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |q|
  exact maps_mulOp_sob h.perC (h.cdC m) hm.le

lemma Good.padInk (hd : d.Good P) : Ink d.pad := ⟨hd.pc, hd.cc⟩

lemma Good.velInk (hd : d.Good P) (i) : Ink (fun x => d.vel x i) :=
  ⟨hd.pv.map (· i), contDiff_pi.mp hd.cv i⟩

lemma Good.mt (hd : d.Good P) (r : ℝ) :
    Maps (sob (r+1)) (sob r) d.transport := by
  rw [sob_add]
  exact Maps.sum fun i _ => ((hd.velInk i).op r).comp (bd_diffOp _ i).maps

lemma Good.mm (hd : d.Good P) (q : ℝ) : Maps (sob q) (sob q) d.m := hd.padInk.op q

lemma Good.ms (hd : d.Good P) (r : ℝ) : Maps (sob r) (sob r) d.s :=
  ((hd.mm r).smul _).sub ((hd.mm r).comp ((bd_projOp _ _).maps.comp (hd.mm r)))

lemma positive {w z : Wt Lat} {T} (h : Maps w z T) : ∃ c > 0, Bd w z T c :=
  let ⟨c, h⟩ := h
  ⟨c+1, add_pos_of_nonneg_of_pos h.nonneg zero_lt_one,
    h.mono (le_add_of_nonneg_right zero_le_one)⟩

variable {r q : ℝ} {cost : ℝ → ℝ → ℝ} {slots : ℝ → ℝ → Prop}

def PairBound (d : Damp) (r q k l C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {x y ρ}, Ball (sob (r+1)) x ρ → Ball (sob r) y ρ →
    Ball (sob q) ((d.velocity k - d.velocity l) (d.transport x + y)) (C * ρ)

lemma Saving.pair (h : Saving r q cost slots) (hd : d.Good P) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l, slots k l → PairBound d r q k l (C * cost k l) := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨A, hA, a⟩ := positive (hd.mt r)
  obtain ⟨B, hB, b⟩ := positive (hd.ms r)
  obtain ⟨M, hM, m⟩ := positive (hd.mm q)
  refine ⟨M * H * B * (A + 1), by positivity, fun k l e => ⟨?_, ?_⟩⟩
  · have hc := nonneg_of_mul_nonneg_right (h k l e).nonneg hH
    positivity
  · intro x y ρ hx hy
    have z := m.ap ((h k l e).ap (b.ap ((a.ap hx).add hy)))
    rw [LinearMap.sub_apply, map_sub] at z
    rw [velocity, velocity]
    exact z.mono (le_of_eq (by ring))

lemma Saving.fourier (h : Saving r q cost slots) (hd : d.Good P) (I : Type) [Fintype I] :
    ∃ C : ℝ, 0 < C ∧ ∀ k l, slots k l →
      Bd (waveWt (r+1)) (vsob q) (d.load (I := I) k - d.load l) (C * cost k l) := by
  obtain ⟨C, hc, h⟩ := h.pair hd
  refine ⟨(Fintype.card I + 1 : ℝ) * C, by positivity, fun k l e => ?_⟩
  rw [mul_assoc _ C]
  have pos := (h k l e).1
  refine ⟨by positivity, fun {z ρ} hz => ?_⟩
  rw [mul_assoc]
  refine (Ball.of_pr (a := fun _ => C * cost k l * ρ) ?_).mono ?_
  · intro i
    rw [LinearMap.sub_apply, map_sub, load_pr, load_pr]
    have hy := hz.wave_bpr_true.pr i
    rw [add_sub_cancel_right] at hy
    exact (h k l e).2 (hz.wave_bpr_false.pr i) hy
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg pos hz.nonneg)

lemma estF (hd : d.Good P) (I : Type) [Fintype I] (s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      Bd (waveWt s) (vsob (s-1-p)) (d.load (I := I) k) (C * |k⁻¹| ^ p) := by
  simpa only [sub_add_cancel, forall_eq, load_off, sub_zero] using
    (gain (s-1-p) hp).fourier hd I

/-! ## Physical estimates

A bound on an array operator gives the corresponding bound
with real-dual Sobolev norms.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : SpOp E}

lemma Sound.eval (hs : d.Sound S) (L : E →L[ℝ] ℝ) (k) (u v : SpEl E) (x) :
    L (S k (u, v) x) = d.single k (L ∘ u, L ∘ v) x :=
  hs.map d.scalar L.toLinearMap k u v x

lemma single_coeff (d : Damp) (k) (u v : SpEl ℝ) (x) :
    (d.single k (u, v) x : ℂ) =
      synth (d.velocity k (d.transport (analyze (ic u)) + analyze (ic v))) x :=
  congrFun ((d.single_ofReal k u v).trans (d.singleC_eq ..)) x

lemma Sound.off (hs : d.Sound S) : S 0 = 0 := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  funext x
  apply real_dual_ext
  intro L
  rw [hs.eval, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  apply Complex.ofReal_injective
  rw [single_coeff, velocity_off]
  simp

lemma dual_ball {r} {f : SpEl E} {w} (hr : 0 ≤ r)
    (h : ∀ L : E →L[ℝ] ℝ, TorBall w (L ∘ f) (‖L‖ * r)) :
    TorBall w f r := by
  let b := Module.finBasis ℝ E
  let L i := LinearMap.toContinuousLinearMap (b.coord i)
  have hb := TorBall.of_basis (f := f) b (fun i => h (L i))
  exact ⟨hb.per, hb.continuous, hr, fun l => (h l).analyze_real⟩

abbrev SpatialOp (r q : ℝ) (S : Pair E →ₗ[ℝ] SpEl E) (c : ℝ) : Prop :=
  ((torGauge (sob (r+1))).prod (torGauge (sob r))).op (torGauge (sob q)) S c

lemma PairBound.spatial {k l c} (h : PairBound d r q k l c)
    (hq : 3/2 < q) (hs : d.Sound S) :
    SpatialOp r q (S k - S l) c := by
  refine ⟨h.1, ?_⟩
  rintro ⟨u, v⟩ ρ ⟨hu, hv⟩
  change TorBall _ u _ at hu
  change TorBall _ v _ at hv
  apply dual_ball (mul_nonneg h.1 hu.nonneg)
  intro L
  apply (torBall_isometry_iff Complex.ofRealLI).mp
  rw [mul_left_comm]
  have hb := (h.2 (hu.bound L) (hv.bound L)).tor_synth (by simpa using hq)
  refine (congrArg (fun f => TorBall (sob q) f _) ?_).mp hb
  funext x
  simp only [Function.comp_apply, LinearMap.sub_apply, Pi.sub_apply, map_sub, hs.eval]
  exact congrArg₂ (· - ·) (d.single_coeff _ _ _ _).symm (d.single_coeff _ _ _ _).symm

lemma Saving.spatial (h : Saving r q cost slots) (hq : 3/2 < q)
    (hd : d.Good P) (hs : d.Sound S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l, slots k l → SpatialOp r q (S k - S l) (C * cost k l) :=
  let ⟨C, hc, h⟩ := h.pair hd
  ⟨C, hc, fun k l e => (h k l e).spatial hq hs⟩

lemma spatial_gain (hd : d.Good P) (hs : d.Sound S) (hq : 3/2 < q) {p} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, SpatialOp (q+p) q (S k) (C * |k⁻¹| ^ p) := by
  simpa only [forall_eq, hs.off, sub_zero] using (gain q hp).spatial hq hd hs

lemma cont (hd : d.Good P) (hs : d.Sound S) (k) {T} {u v : Ground E}
    (cu : ContinuousOn u T) (cv : ContinuousOn v T)
    {r r'} (hu : ∀ t ∈ T, TorBall (sob 5) (u t) r)
    (hv : ∀ t ∈ T, TorBall (sob 4) (v t) r') :
    ContinuousOn (d.run k S (u, v)) T ∧
    ContinuousOn (d.run k S (u, v)).uncurry {z | z 0 ∈ T} := by
  obtain ⟨C, hc, h⟩ := spatial_gain hd hs (q := 3) (by norm_num) (p := 0) le_rfl
  specialize h k
  rw [Real.rpow_zero, mul_one, add_zero] at h
  let s t := S k (u t, v t)
  have j {ι : Type} {l : Filter ι} {τ : ι → ℝ} {t} (m : t ∈ T)
      (ht : Tendsto τ l (𝓝[T] t)) {x : ι → V 3} {x₀} (hx : Tendsto x l (𝓝 x₀)) :
      Tendsto (fun i => d.run k S (u, v) (τ i) (x i)) l (𝓝 (d.run k S (u, v) t x₀)) := by
    have hm : ∀ᶠ i in l, τ i ∈ T := ht self_mem_nhdsWithin
    have tu := tor_tendsto_sob (t := 3+1) (by norm_num) (by norm_num) ((cu _ m).tendsto.comp ht)
      (hm.mono fun _ => hu _)
    have tv := tor_tendsto_sob (t := 3) (by norm_num) (by norm_num) ((cv _ m).tendsto.comp ht)
      (hm.mono fun _ => hv _)
    have ts : (torGauge (sob 3)).Tendsto (s ∘ τ) l (s t) := by
      intro ε he
      filter_upwards [tu _ (div_pos he hc), tv _ (div_pos he hc)] with i hi hi'
      change TorBall _ (S k (u (τ i), v (τ i)) - S k (u t, v t)) ε
      rw [← map_sub, ← mul_div_cancel₀ ε hc.ne']
      exact h.2 ⟨hi, hi'⟩
    have cs : Continuous (s t) := by
      have z : TorBall (sob 3) (s t) (C * max r r') := h.2 ⟨
        ((hu _ m).wmono (sob_mono (by norm_num))).mono (le_max_left ..),
        ((hv _ m).wmono (sob_mono (by norm_num))).mono (le_max_right ..)⟩
      exact z.continuous
    have tu := tor_uniform_of_gauge (fits_one_sob (by norm_num)) ts
    simp only [run_apply, Pi.smul_apply]
    exact ((hd.cp.continuous.tendsto t).comp (ht.mono_right nhdsWithin_le_nhds)).smul
      (tu.tendsto_comp cs.continuousAt hx)
  refine ⟨fun t ht => tendsto_pi_nhds.mpr (fun x => j ht tendsto_id tendsto_const_nhds), ?_⟩
  intro z hz
  have c : Continuous (sp : V 4 → V 3) := continuous_pi fun _ => continuous_apply _
  apply j hz _ c.continuousWithinAt
  exact (continuous_apply _).continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)

/-! ## The inner pad -/

@[expose] public def ride (d : Damp) (u v : SpEl ℝ) (x : V 3) : ℝ :=
  (∑ i, d.vel x i * pd i u x) + v x

@[expose] public def cart (d : Damp) (u v : SpEl ℝ) : SpEl ℝ :=
  fun x => d.pad x * d.ride u v x

/-- Remove the weighted mean from the padded quantity. -/
@[expose] public def hush (d : Damp) (f : SpEl ℝ) (x : V 3) : ℝ :=
  d.mass * f x - d.pad x * ∫ y, f y ∂tvol

variable {u v : SpEl ℝ}

def mic : SpEl ℝ →ₗ[ℝ] Arr Lat :=
  (analyze.restrictScalars ℝ).comp (Complex.ofRealLI.toLinearMap.compLeft _)

lemma mic_pad {g} (h : Ink f) (c : Continuous g) :
    mic (f * g) = mulOp (ic f) (mic g) := by
  change analyze (ic (f * g)) = mulOp _ (analyze (ic g))
  rw [mulOp_analyze (g := ic g) (memLp_tvol (h.cdC 0).continuous _)
    (memLp_tvol (Complex.continuous_ofReal.comp c) _)]
  exact congrArg analyze (funext fun _ => Complex.ofReal_mul ..)

lemma mic_pd (hu : TPer u) (cu : ContDiff ℝ 1 u) (i) :
    mic (pd i u) = diffOp i (mic u) := by
  change analyze (ic (pd i u)) = diffOp i (analyze (ic u))
  rw [← analyze_pd (g := ic u) (hu.map _) (Complex.ofRealCLM.contDiff.comp cu)]
  exact congrArg analyze (funext fun _ => (pd_clm_comp Complex.ofRealCLM
    (cu.differentiable (by simp) _)).symm)

lemma cont_pd' (cu : ContDiff ℝ 1 u) (i : Fin 3) : Continuous (pd i u) :=
  (cu.pd i (m := 0) (by simp)).continuous

lemma cont_ride (hd : d.Good P) (cu : ContDiff ℝ 1 u) (cv : Continuous v) :
    Continuous (d.ride u v) :=
  (continuous_finsetSum _ (fun i _ => (hd.velInk i).cd.continuous.mul (cont_pd' cu i))).add cv

lemma cont_cart (hd : d.Good P) (cu : ContDiff ℝ 1 u) (cv : Continuous v) :
    Continuous (d.cart u v) := hd.cc.continuous.mul (cont_ride hd cu cv)

lemma per_cart (hd : d.Good P) (hu : TPer u) (hv : TPer v) : TPer (d.cart u v) := by
  intro x l
  simp only [cart, ride, hd.pc x l, hd.pv x l, hu.pd _ x l, hv x l]

lemma mic_ride (hd : d.Good P) (hu : TPer u) (cu : ContDiff ℝ 1 u) :
    mic (d.ride u v) = d.transport (mic u) + mic v := by
  have e : d.ride u v = (∑ i, (fun x => d.vel x i) * pd i u) + v :=
    funext fun _ => by rw [Pi.add_apply, Finset.sum_apply]; rfl
  rw [e, map_add, map_sum, transport, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mic_pad (hd.velInk i) (cont_pd' cu i), mic_pd hu cu]
  rfl

def gate (d : Damp) : Op Lat Lat := (d.mass : ℂ) • LinearMap.id - d.m ∘ₗ projOp {0}

lemma mic_const (c : Continuous f) :
    mic (fun _ => ∫ y, f y ∂tvol) = projOp {0} (mic f) := by
  classical
  funext l
  change analyze (fun _ => Complex.ofReal (∫ y, f y ∂tvol)) l = projOp {0} (analyze (ic f)) l
  rw [analyze_const, projOp_apply, unit_apply, analyze_eq
    (integrable_tvol (f := ic f) (Complex.continuous_ofReal.comp c))]
  by_cases h : l = 0 <;> simp [h, ic]
  exact integral_complex_ofReal.symm

lemma mic_hush (hd : d.Good P) (c : Continuous f) :
    mic (d.hush f) = d.gate (mic f) := by
  change mic (d.mass • f - d.pad * fun _ => ∫ y, f y ∂tvol) = _
  rw [map_sub, map_smul, mic_pad hd.padInk continuous_const, mic_const c, gate,
    LinearMap.sub_apply, LinearMap.smul_apply, Complex.coe_smul]
  rfl

lemma s_gate (d : Damp) : d.s = d.gate ∘ₗ d.m := rfl

lemma single_cart (hd : d.Good P) (k) (hu : TPer u) (cu : ContDiff ℝ 1 u)
    (cv : Continuous v) (x) :
    (d.single k (u, v) x : ℂ) =
      synth (d.m (high k (d.gate (mic (d.cart u v))))) x := by
  have e : mic (d.cart u v) = d.m (mic (d.ride u v)) := mic_pad hd.padInk (cont_ride hd cu cv)
  rw [single_coeff, velocity, s_gate, e, mic_ride hd hu cu]
  rfl

lemma single_hush (hd : d.Good P) (k) (hu : TPer u) (cu : ContDiff ℝ 1 u)
    (cv : Continuous v) (x) :
    (d.single k (u, v) x : ℂ) =
      synth (d.m (high k (mic (d.hush (d.cart u v))))) x := by
  rw [single_cart hd k hu cu cv, mic_hush hd (cont_cart hd cu cv)]

lemma maps_high (k r) : Maps (sob r) (sob r) (high k) := by
  simpa only [add_zero] using (gain_high r (p := 0) le_rfl k).maps

lemma synth_pad (hd : d.Good P) {a : Arr Lat} (ha : Fits (sob q) a)
    (hq : (3 : ℝ)/2 < q) (x) :
    synth (d.m a) x = d.pad x * synth a x := by
  obtain ⟨n, hn⟩ := exists_nat_gt q
  exact congrFun (ha.synth_mulOp (by simpa using hq) hd.padInk.perC (hd.padInk.cdC n) hn.le) x

lemma finite_high {k} {g : SpEl ℂ} (cg : Continuous g) (pg : TPer g)
    (ha : Fits (sob 2) (analyze g)) (box : Finset Lat)
    (hbox : ∀ l, l ∉ box → hp k (freq l) = 1) (x) :
    synth (high k (analyze g)) x =
      g x - ∑ l ∈ box, osc l x * ((1 - hp k (freq l) : ℂ) * analyze g l) := by
  let a := analyze g - high k (analyze g)
  have val l : a l = (1 - hp k (freq l) : ℂ) * analyze g l := by
    rw [sub_mul, one_mul]
    rfl
  have B : (3 : ℕ) / (2 : ℝ) < 2 := by norm_num
  have ha' : Summable a := (ha.sub ((maps_high k _).ap ha)).summable_sob B
  rw [show high k (analyze g) = analyze g - a from (sub_sub_cancel _ _).symm,
    map_sub, synth_analyze pg cg (ha.summable_sob B), Pi.sub_apply, synth_eq ha',
    tsum_eq_sum (s := box)]
  · simp only [val]
  · intro l hl
    simp [val, hbox l hl]

@[expose] public def sample (f : SpEl ℝ) (l : Λ 3) : ℂ :=
  ∫ y, osc (-l) y * (f y : ℂ) ∂tvol

/-- Finite formula for the scalar step when the high pass
is the identity outside a box. -/
public lemma Good.single_box (hd : d.Good P) {k}
    (hu : TPer u) (hv : TPer v) (cu : ContDiff ℝ 1 u) (cv : Continuous v)
    (ch : ContDiff ℝ 2 (d.hush (d.cart u v)))
    (box : Finset (Λ 3)) (hbox : ∀ l, l ∉ box → hp k (freq l) = 1) (x) :
    let f := d.hush (d.cart u v)
    (d.single k (u, v) x : ℂ) = d.pad x *
      (f x - ∑ l ∈ box, osc l x * ((1 - hp k (freq l) : ℂ) * sample f l)) := by
  intro f
  have pf : TPer (ic f) := by
    intro z l
    simp only [ic, f, hush, per_cart hd hu hv z l, hd.pc z l]
  have cf : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (ic f) := by
    norm_num; exact Complex.ofRealCLM.contDiff.comp ch
  have a : Fits (sob 2) (analyze (ic f)) := fits_analyze_sob pf cf (by norm_num)
  have e : mic (d.hush (d.cart u v)) = analyze (ic f) := rfl
  have c : analyze (ic f) = sample f := funext (analyze_eq (integrable_tvol cf.continuous))
  rw [single_hush hd k hu cu cv, e, synth_pad hd ((maps_high ..).ap a) (by norm_num),
    finite_high cf.continuous pf a box hbox, c]

lemma cart_hush_zero (hd : d.Good P) {a b}
    (ea : Set.EqOn u (fun _ => a) (Function.support d.pad))
    (eb : Set.EqOn v (fun _ => b) (Function.support d.pad)) :
    d.hush (d.cart u v) = 0 := by
  have e : d.cart u v = fun x => d.pad x * b := by
    funext x
    by_cases hx : d.pad x = 0
    · simp only [cart, hx, zero_mul]
    have eq : u =ᶠ[𝓝 x] fun _ => a :=
      (hd.cc.continuous.continuousAt.eventually_ne hx).mono fun _ hz => ea hz
    simp [cart, ride, eq.pd_eq, pd_const, eb hx]
  rw [e]
  funext x
  rw [hush, MeasureTheory.integral_mul_const, mass, Pi.zero_apply]
  ring

lemma kills (hd : d.Good P) (hs : d.Sound S) (k) {u v : SpEl E}
    (hu : TPer u) (cu : ContDiff ℝ 1 u) (cv : Continuous v)
    {a b} (ea : Set.EqOn u (fun _ => a) (Function.support d.pad))
    (eb : Set.EqOn v (fun _ => b) (Function.support d.pad)) :
    S k (u, v) = 0 := by
  funext x
  apply real_dual_ext
  intro L
  apply Complex.ofReal_injective
  have hul : TPer (L ∘ u) := hu.map L
  rw [hs.eval, single_hush hd k hul (L.contDiff.comp cu) (L.continuous.comp cv),
    cart_hush_zero hd (u := L ∘ u) (v := L ∘ v) ea.comp_left eb.comp_left]
  simp

lemma supp (hd : d.Good P) (hs : d.Sound S) (k) {u v : SpEl E} {r r'}
    (hu : TorBall (sob 5) u r) (hv : TorBall (sob 4) v r') {x} (hx : d.pad x = 0) :
    S k (u, v) x = 0 := by
  apply real_dual_ext
  intro L
  apply Complex.ofReal_injective
  let a := analyze (ic (L ∘ u))
  let b := analyze (ic (L ∘ v))
  have ha : Fits (sob (4+1)) a := by norm_num; exact (hu.bound L).fits
  have hb : Fits (sob 4) b := (hv.bound L).fits
  have h := (maps_high k _).ap ((hd.ms _).ap (((hd.mt _).ap ha).add hb))
  rw [hs.eval, single_coeff, velocity, LinearMap.comp_apply, LinearMap.comp_apply,
    synth_pad hd h (by norm_num), hx]
  simp

/-! ## Local high-pass suppression -/

def At (n : ℕ) (x : V 3) (f : SpEl ℝ) (ε : ℝ) : Prop :=
  ContDiffAt ℝ n f x ∧ jnorm n f x ≤ ε

lemma Ink.local_bound (h : Ink f) (n : ℕ) :
    ∃ B > 0, ∀ x, At n x f B := by
  have c := contDiff_infty.mp h.cd n
  obtain ⟨C, hc⟩ := h.per.exists_jnorm c
  exact ⟨max 1 C, by positivity, fun x => ⟨c.contDiffAt, (hc x).trans (le_max_right ..)⟩⟩

lemma At.mul {n x ε η} (hu : At n x u ε) (hv : At n x v η) :
    At n x (fun y => u y * v y) (2^n * ε * η) :=
  ⟨hu.1.mul hv.1, (jnorm_mul hu.1 hv.1).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hu.2 (by positivity)) hv.2
    (jnorm_nonneg ..) (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans hu.2)))⟩

lemma At.sum {n x} {w : Fin 3 → SpEl ℝ} {r : Fin 3 → ℝ} (h : ∀ i, At n x (w i) (r i)) :
    At n x (fun y => ∑ i, w i y) (∑ i, r i) := by
  refine ⟨ContDiffAt.sum (fun i _ => (h i).1), ?_⟩
  rw [show (fun y => ∑ i, w i y) = ∑ i, w i from funext fun y => (Finset.sum_apply ..).symm]
  exact (jnorm_sum (fun i _ => (h i).1)).trans (Finset.sum_le_sum fun i _ => (h i).2)

lemma At.add {n x ε η} (hu : At n x u ε) (hv : At n x v η) :
    At n x (fun y => u y + v y) (ε + η) :=
  ⟨hu.1.add hv.1, (jnorm_add hu.1 hv.1).trans (add_le_add hu.2 hv.2)⟩

def Trim (d : Damp) (n : ℕ) (u : SpEl ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ tsupport d.pad, At n x u ε

lemma cart_bound (hd : d.Good P) (n : ℕ) :
    ∃ C > 0, ∀ {u v ε}, 0 ≤ ε → TPer u → TPer v →
      Trim d (n+1) u ε → Trim d (n+1) v ε →
      Ball (sob n) (mic (d.cart u v)) (C * ε) := by
  obtain ⟨A, hA, a⟩ := hd.padInk.local_bound n
  choose B hB b using fun i => (hd.velInk i).local_bound n
  let D := ∑ i, 2^n * B i
  let C := 2^n * A * (D+1)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hB i).le
  have hC : 0 < C := by unfold C; positivity
  refine ⟨((3 : ℕ) + 1 : ℝ)^n * C, by positivity,
    fun {u v ε} he hu hv tu tv => ?_⟩
  have hx (x) : At n x (d.cart u v) (C * ε) := by
    by_cases h : x ∈ tsupport d.pad
    · have u' (i) : At n x (pd i u) ε := by
        have c := (tu x h).1
        rw [Nat.cast_add, Nat.cast_one] at c
        exact ⟨c.pd i le_rfl, (jnorm_pd c i).trans (tu x h).2⟩
      have v' : At n x v ε :=
        ⟨(tv x h).1.of_le (by exact_mod_cast Nat.le_succ n),
          (jnorm_mono (Nat.le_succ n)).trans (tv x h).2⟩
      rw [show C * ε = 2^n * A * ((∑ i, 2^n * B i * ε) + ε) by
        rw [← Finset.sum_mul]; unfold C D; ring]
      exact (a x).mul ((At.sum (fun i => (b i x).mul (u' i))).add v')
    · have e : d.cart u v =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
        rw [cart, hy, Pi.zero_apply, zero_mul]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq e, ?_⟩
      rw [jnorm_congr e, jnorm_const, norm_zero]
      positivity
  rw [mul_assoc]
  exact (torBall_of_jnorm (per_cart hd hu hv)
    (contDiff_iff_contDiffAt.mpr (fun x => (hx x).1)) (fun x => (hx x).2)).analyze_real

omit [FiniteDimensional ℝ E] in
lemma trim_of {n} {u : SpEl E} {ε : ℝ}
    (hu : ∀ x ∈ tsupport d.pad, ContDiffAt ℝ (n : ℕ) u x ∧ jnorm n u x ≤ ε)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : Trim d n (L ∘ u) ε :=
  fun x hx => ⟨L.contDiff.contDiffAt.comp _ (hu x hx).1,
    (jnorm_clm_comp_of_le_one L (hu x hx).1 hL).trans (hu x hx).2⟩

lemma decay (hd : d.Good P) (hs : d.Sound S) (n : ℕ) (hn : 10 ≤ n) :
    ∃ C > 0, ∀ (k) (_ : 1 ≤ k) {u v} (_ : TPer u) (_ : TPer v)
      (_ : ContDiff ℝ 1 u) (_ : Continuous v) {ε : ℝ} (_ : 0 ≤ ε),
      (∀ x ∈ tsupport d.pad, ContDiffAt ℝ n u x ∧ jnorm n u x ≤ ε) →
      (∀ x ∈ tsupport d.pad, ContDiffAt ℝ n v x ∧ jnorm n v x ≤ ε) →
      ∀ x, ‖S k (u, v) x‖ ≤ C * k ^ (6-(n:ℝ)) * ε := by
  obtain _|n := n
  · omega
  have gate' : Maps (sob n) (sob n) d.gate :=
    (Maps.id.smul _).sub ((hd.mm _).comp (bd_projOp _ _).maps)
  obtain ⟨A, hA, a⟩ := cart_bound hd n
  obtain ⟨B, hB, b⟩ := positive gate'
  obtain ⟨D, hD, h⟩ := positive (hd.mm 5)
  refine ⟨max 1 (embedC 3 5) * D * B * A, by positivity,
    fun k hk u v hu hv cu cv ε he tu tv x => real_dual_norm fun L hL => ?_⟩
  have hul : TPer (L ∘ u) := hu.map _
  rw [hs.eval, ← Complex.norm_real, single_cart hd k hul (L.contDiff.comp cu)
    (L.continuous.comp cv)]
  have hb := a he hul (v := L ∘ v) (hv.map _) (trim_of tu L hL) (trim_of tv L hL)
  have kp : 0 ≤ k := zero_le_one.trans hk
  have hh := gain_high 5 (p := (n : ℝ) - 5)
    (sub_nonneg.mpr (by exact_mod_cast show 5 ≤ n by omega)) k
  rw [add_sub_cancel, abs_inv, abs_of_nonneg kp, Real.inv_rpow kp, ← Real.rpow_neg kp,
    show -((n:ℝ) - 5) = 6-((n+1:ℕ):ℝ) by push_cast; ring] at hh
  have five : ((3 : ℕ) : ℝ) / 2 < 5 := by norm_num
  refine (((h.ap (hh.ap (b.ap hb))).tor_synth five).norm_le_sob five x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-! ## Distributional support -/

open _root_.Set

lemma Ink.gone (h : Ink f) {O U} {a : Arr Lat} (ha : Gone O a)
    (ho : tsupport f ∩ U ⊆ O ∨ EqOn f 0 U) :
    Gone U (mulOp (ic f) a) := by
  obtain ⟨r, hr⟩ := ha.distr
  refine ⟨⟨r, (h.op r).ap hr⟩, fun {b} hb hs => ?_⟩
  have p : star (ic f) = ic f := funext fun _ => Complex.conj_ofReal _
  rw [(h.op r).pair_mulOp (by rw [← sob_neg]; exact hb _) hr, p]
  apply ha.test (fun q => (h.op q).ap (hb q))
  rw [(hb 3).synth_mulOp (by norm_num) h.perC (h.cdC 3) (by norm_num)]
  rcases ho with g|g
  · have i : tsupport (ic f) = tsupport f := by
      simp [tsupport, Function.support, ic]
    exact fun _ hx => g ⟨i ▸ tsupport_mul_subset_left hx, hs (tsupport_mul_subset_right hx)⟩
  · have e : ic f * synth b = 0 := by
      funext x
      by_cases hx : synth b x = 0
      · simp [hx]
      simp [ic, g (hs (subset_tsupport _ hx))]
    rw [e]
    simp

section
variable [ParaAPI]

lemma gone_transport (hd : d.Good P) {O} {a : Arr Lat} (ha : Gone O a) :
    Gone O (d.transport a) := by
  rw [transport, LinearMap.sum_apply]
  exact Gone.sum fun i _ => (hd.velInk i).gone (ha.diff i) (.inl inter_subset_right)

lemma load_kills (hd : d.Good P) {I : Type} (k) {O} {z : FSeq 3 (Bool × I)}
    (hz : Vanish O z) (hO : tsupport d.pad ⊆ O) : d.load k z = 0 := by
  funext ⟨l, i⟩
  change pr i (d.load k z) l = 0
  let a := d.transport (pr (false, i) z) + pr (true, i) z
  have ha : Gone O a := (gone_transport hd (hz _)).add (hz _)
  have hh : d.m a = 0 :=
    (hd.padInk.gone ha (.inl (inter_subset_left.trans hO))).eq_zero
  rw [load_pr, velocity, s_gate]
  unfold a at hh
  simp only [LinearMap.comp_apply, hh, map_zero, Pi.zero_apply]

lemma load_vanish (hd : d.Good P) {I : Type} (k) {O} {s : ℝ} {z : FSeq 3 (Bool × I)}
    (hz : Fits (waveWt s) z) (hO : EqOn d.pad 0 O) : Vanish O (d.load k z) := by
  intro i
  obtain ⟨hx, hy⟩ := fits_wave_iff.mp hz
  have hx' := hx.pr i
  rw [← sub_add_cancel s 1] at hx'
  have ha := ((hd.mt (s-1)).ap hx').add (hy.pr i)
  have hb := (maps_high k _).ap ((hd.ms _).ap ha)
  rw [load_pr, velocity]
  exact hd.padInk.gone (Distr.gone_empty ⟨_, hb⟩) (.inr hO)

end

/-! ## Pulse and spacetime -/

lemma pulse_cube (hd : d.Good P) (hp : 0 < P) (j : ℕ) :
    ∃ C > 0, (Gauge.ofNorm.cube j univ) d.pulse C := by
  have c := contDiff_infty.mp hd.cp j
  have per : Function.Periodic (jnorm j d.pulse) P := by
    intro t
    rw [← jnorm_comp_add_right, show (fun t => d.pulse (t+P)) = d.pulse from funext hd.pp]
  obtain ⟨C, h⟩ : BddAbove (range (jnorm j d.pulse)) := by
    rw [← per.image_Icc hp 0]
    exact (isCompact_Icc.image c.continuous_jnorm).bddAbove
  refine ⟨max 1 C, by positivity, ?_⟩
  rw [Gauge.cube_ofNorm_iff, Ultra.axBound_iff_of_contDiffOn zero_lt_one zero_lt_one
    (convex_univ) (.inl isOpen_univ) c.contDiffOn]
  refine ⟨by positivity, fun i hi t _ => ?_⟩
  rw [iteratedFDerivWithin_univ, one_pow, div_one]
  exact (iteratedFDeriv_le_jnorm hi).trans ((h (mem_range_self _)).trans (le_max_right ..))

lemma fest [ParaAPI] (hd : d.Good P) (hp : 0 < P) (I : Type) [Fintype I] : d.FEst I where
  gain := estF hd I
  sub s := by
    simpa only [show s-2+1+1 = s by ring, forall_true_left] using
      (save_sub (s-2)).fourier hd I
  rhs s := by
    obtain ⟨C, hc, h⟩ := estF hd I s (p := 0) le_rfl
    simp only [sub_zero, Real.rpow_zero, mul_one] at h
    obtain ⟨A, hA, a⟩ := pulse_cube hd hp 0
    refine ⟨A * C, mul_pos hA hc, fun k t => ?_⟩
    rw [rhs_eq]
    apply ((h k).rsmul _).mono
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right (Gauge.cube_apply a (mem_univ t)) hc.le
  kills := load_kills hd
  vanish := load_vanish hd
  local_rhs {k O} t {z} hz hO := by
    rw [rhs_eq, LinearMap.smul_apply]
    apply Vanish.rsmul
    by_cases hk : k = 0
    · rw [hk, load_off, LinearMap.zero_apply]; exact .zero
    rcases hO hk with h|h
    · rw [load_kills hd k hz h]; exact .zero
    obtain ⟨q, hq⟩ := hz.vdistr
    exact load_vanish hd k (hq.wmono (waveWt_le_vsob q))
      (fun _ hx => by
        by_contra hn
        exact disjoint_left.mp h (subset_tsupport _ hn) hx)

omit [FiniteDimensional ℝ E] in
lemma pulse_ws (hd : d.Good P) (hp : 0 < P) (q : ℝ) (j : ℕ) :
    ∃ A > 0, ∀ {T} {u : Ground E} {r}, WS q j T u r →
      WS q j T (fun t => d.pulse t • u t) (A*r) := by
  obtain ⟨C,hC,h⟩ := pulse_cube hd hp j
  refine ⟨2^j * C, by positivity, ?_⟩
  intro T _ _ hu
  rw [mul_assoc]
  exact (torGauge_valid _).cube_smul (Gauge.cube_mono h (subset_univ T)) hu

lemma Saving.ws (h : Saving r q cost slots) (hq : 3/2 < q)
    (hd : d.Good P) (ha : 0 < P) (hs : d.Sound S) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l, slots k l → ∀ {T u v ρ},
      WS (r+1) j T u ρ → WS r j T v ρ →
      WS q j T (d.run k S (u, v) - d.run l S (u, v)) (C * cost k l * ρ) := by
  obtain ⟨A, hA, a⟩ := pulse_ws (E := E) hd ha q j
  obtain ⟨C, hC, c⟩ := h.spatial hq hd hs
  refine ⟨A*C, mul_pos hA hC, fun k l e T u v ρ hu hv => ?_⟩
  rw [show d.run k S (u, v) - d.run l S (u, v) =
      (fun t => d.pulse t • (S k - S l) (u t, v t)) from
    funext fun t => by rw [Pi.sub_apply, run_apply, run_apply, ← smul_sub]; rfl]
  rw [mul_assoc A, mul_assoc A]
  exact a (Gauge.cube_map _ (c k l e) (Gauge.cube_prod_iff.mpr ⟨hu, hv⟩))

lemma est (hd : d.Good P) (ha : 0 < P) (hs : d.Sound S) : d.Est S where
  gain hq hp := by
    obtain ⟨C, hc, h⟩ := spatial_gain hd hs (lt_of_lt_of_le (by norm_num) hq) hp
    exact ⟨C, hc, fun k _ _ _ hu hv => (h k).2 ⟨hu, hv⟩⟩
  sub {q} hq := by
    obtain ⟨C, hc, h⟩ := (save_sub q).spatial (lt_of_lt_of_le (by norm_num) hq) hd hs
    rw [show q+2=q+1+1 by ring]
    exact ⟨C, hc, fun k l _ _ _ hu hv => (h k l trivial).2 ⟨hu, hv⟩⟩
  kills k _ _ hu _ := kills hd hs k hu
  supp := supp hd hs
  local_decay := decay hd hs
  continuous := cont hd hs
  ws_gain {q _} hq hp j := by
    have e (u v) : d.run 0 S (u, v) = 0 :=
      funext fun t => by rw [run_apply, hs.off, LinearMap.zero_apply, smul_zero, Pi.zero_apply]
    simpa only [forall_eq, e, sub_zero] using (gain q hp).ws
      (lt_of_lt_of_le (by norm_num) hq) hd ha hs j
  ws_sub {q} hq j := by
    simpa only [add_assoc q, one_add_one_eq_two, forall_true_left] using
      (save_sub q).ws (lt_of_lt_of_le (by norm_num) hq) hd ha hs j

public lemma makeDampAPI [ParaAPI] : DampAPI := ⟨fest, fun hd hp => est hd hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Damp.makeDampAPI

end

/-! ## Computing detuning -/

open scoped FilterAll Ultra.Grow

open Feas Ultra Micro

variable {p : Plan} {W : Work}

/-- Deployment with simple beat data standard at the program level. -/
public structure Armed (p : Plan) (W : Work) (d : Hy Damp) (P : Hy ℝ) : Prop where
  sd : Std p.stage d
  sp : Std p.stage P
  simple : Ev (d.Simple P)
  good : Ev (d.Good P)
  ne : Ev (P ≠ 0)
  comp : Comp p W P

variable {d : Hy Damp} {P : Hy ℝ}

public lemma Armed.mono (h : Armed p W d P) {U} (i : U ⊒[p] W) :
    Armed p U d P :=
  { h with comp := h.comp.mono i }

structure Card where
  n : ℕ
  s : ℕ → Spot
  m : ℕ
  k : ℕ

def Card.read (c : Card) (P : ℝ) : Damp where
  pulse t := c.k * beat P c.m t
  pad x := ∑ i ∈ Finset.range c.n, (c.s i).pad x
  vel x := ∑ i ∈ Finset.range c.n, (c.s i).vel x

lemma Armed.card (h : Armed p W d P) :
    ∃ c : Hy Card, Std p.stage c ∧ Ev (c.read P = d) := by
  have e (d : Damp) (P) : ∃ c : Card, d.Simple P → c.read P = d := by
    let z : Spot := ⟨0, 0, 0⟩
    by_cases h : d.Simple P
    · obtain ⟨n, m, k, s, rfl⟩ := h
      refine ⟨⟨n, (fun i => if hi : i < n then s ⟨i, hi⟩ else z), m, k⟩, fun _ => ?_⟩
      simp [Card.read, install, ← Fin.sum_univ_eq_sum_range]
    · exact ⟨⟨0, (fun _ => z), 0, 0⟩, fun hh => (h hh).elim⟩
  choose f hf using e
  exact ⟨f d P, h.sd.map₂ h.sp f, h.simple.mono (fun hh => hf d P hh)⟩

lemma sep_comp {x : Var ℝ} (hx : Comp p W x) : Comp p W (sep x) :=
  (Comp.real_pi.mul hx).sin.pow _

lemma ofQ_comp {q : Hy (Fin 3 → ℚ)} (hq : Std p.stage q) : Comp p W (ofQ q) :=
  Comp.pi_fixed fun i => Comp.rat_std (hq.map (· i))

lemma height_comp {s : Hy Spot} (hs : Std p.stage s)
    {x : Var (V 3)} (hx : Comp p W x) : Comp p W (s.height x) := by
  have ch : Comp p W (chord (x - ofQ s.q)) := Comp.sum_univ _
    fun i => sep_comp ((hx.sub (ofQ_comp (hs.map Spot.q))).app i)
  exact Comp.ofNat.sub ((Comp.nat_std (hs.map Spot.m)).mul ch)

public lemma Armed.pulse (h : Armed p W d P)
    {t : Var ℝ} (ht : Comp p W t) : Comp p W (d.pulse t) := by
  obtain ⟨c, hc, e⟩ := h.card
  have ht' := ht.div h.comp (fun [_] _ => by
    have s : P⁻¹ ≲[p.poly] 1 := (h.sp.map Inv.inv).level_bound.mono p.stage_le_poly
    ugrow [s, h.ne])
  have half : Comp p W (1/2 : Var ℝ) := by
    simpa using Comp.rat (P := p) (W := W) (1/2)
  have beat : Comp p W (beat P c.m t) :=
    (Comp.ofNat.sub
      ((Comp.nat_std (hc.map Card.m)).mul (sep_comp (ht'.sub half)))).smoothTransition
  have m : Comp p W ((c.read P).pulse t) := (Comp.nat_std (hc.map Card.k)).mul beat
  exact m.congr (here_all congrArg (fun d => Damp.pulse d t) ¡e)

lemma card_std {c : Hy Card} (hc : Std p.stage c)
    {i : Hy ℕ} (hi : Ev (i < c.n)) : Std p.stage (c.s i) :=
  hc.map₂ ((hc.map Card.n).of_le (hi.mono fun h => h.le)) Card.s

public lemma Armed.pad (h : Armed p W d P)
    {x : Var (V 3)} (hx : Comp p W x) : Comp p W (d.pad x) := by
  obtain ⟨c, hc, e⟩ := h.card
  have m : Comp p W ((c.read P).pad x) :=
    Comp.sum_range_std (hc.map Card.n) (f := fun i => (c.s i).pad x)
      (fun _ hi => (height_comp (card_std hc hi) hx).smoothTransition)
  exact m.congr (here_all congrArg (fun d => Damp.pad d x) ¡e)

public lemma Armed.vel (h : Armed p W d P)
    {x : Var (V 3)} (hx : Comp p W x) : Comp p W (d.vel x) := by
  obtain ⟨c, hc, e⟩ := h.card
  have m : Comp p W ((c.read P).vel x) :=
    Comp.sum_range_std (hc.map Card.n) (f := fun i => (c.s i).vel x)
      (fun _ hi => ((height_comp (card_std hc hi) hx).add .one).smoothTransition.smul
        (ofQ_comp ((card_std hc hi).map Spot.v)))
  exact m.congr (here_all congrArg (fun d => Damp.vel d x) ¡e)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]

/-- Feasible samples everywhere with globally moderate spatial jets. -/
public structure Seen (p : Plan) (W : Work) (n : ℕ) (f : Var (SpEl E)) : Prop where
  jet : ∀ [Point], Active W → ∀ x : Hy (V 3), JetAt p.poly n 1 f x
  eval : ∀ ⦃U⦄, U ⊒[p] W → ∀ x : Var (V 3), Comp p U x → Comp p U (f x)

namespace Seen

variable {n : ℕ} {f : Var (SpEl E)}

public lemma mono (h : Seen p W n f) {U} (i : U ⊒[p] W) : Seen p U n f where
  jet a := h.jet (a.up i)
  eval _ j := h.eval (j.trans i)

public lemma down (h : Seen p W n f) {m} (hm : m ≤ n) : Seen p W m f :=
  ⟨fun a x => (h.jet a x).of_le (.of_forall hm), h.eval⟩

lemma mean [CoordSpace E] (h : Seen p W 1 f) :
    Comp p W (∫ x, f x ∂tvol) :=
  Comp.integral_box_jet .zero (Comp.pi_fixed fun _ => .one) (here_all zero_le_one)
    f (fun a x _ => h.jet a x) (fun _ j x hx _ => h.eval j x hx)

lemma cd (h : Seen p W n f) : Here W (ContDiff ℝ n f) := by
  refine Here.of fun a => ?_
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (h.jet a x).cd

variable {u v : Var (SpEl ℝ)}

lemma add (h : Seen p W n u) (g : Seen p W n v) :
    Seen p W n (fun x => u x + v x) :=
  ⟨fun a x => (h.jet a x).add (g.jet a x),
    fun _ i x hx => (h.eval i x hx).add (g.eval i x hx)⟩

lemma sub (h : Seen p W n u) (g : Seen p W n v) :
    Seen p W n (fun x => u x - v x) :=
  ⟨fun a x => (h.jet a x).sub (g.jet a x),
    fun _ i x hx => (h.eval i x hx).sub (g.eval i x hx)⟩

lemma const {x : Var ℝ} (c : Comp p W x) : Seen p W n (fun _ => x) :=
  ⟨fun a _ => .const (by ugrow [c.bound a]), fun _ i _ _ => c.mono i⟩

lemma mul (h : Seen p W n u) (g : Seen p W n v) :
    Seen p W n (fun x => u x * v x) where
  jet a x := by simpa only [mul_one] using
    (h.jet a x).mul (g.jet a x) (p.powers (.const _))
  eval _ i x hx := (h.eval i x hx).mul (g.eval i x hx)

lemma sum {g : Var (Fin 3 → SpEl ℝ)} (h : ∀ i, Seen p W n (g i)) :
    Seen p W n (fun x => ∑ i, g i x) where
  jet a x := JetAt.sum (fun i _ => (h i).jet a x)
  eval _ j x hx := Comp.sum_univ _ (fun i => (h i).eval j x hx)

lemma app {I : Type} [Fintype I] {u : Var (SpEl (I → ℝ))}
    (h : Seen p W n u) (i) : Seen p W n (fun x => u x i) where
  jet a x := (h.jet a x).apply i
  eval _ j x hx := (h.eval j x hx).app i

lemma diff (h : Seen p W 3 u) (i) : Seen p W 2 (pd i u) where
  jet a x := (h.jet a x).pd i
  eval U j x hx := by
    have e : Comp p U (Pi.single i 1 : Var (V 3)) :=
      Comp.pi_fixed fun l => by
        by_cases hl : l = i
        · subst l; simp only [Pi.single_eq_same]; exact .one
        · simp only [Pi.single_eq_of_ne hl]; exact .zero
    exact Comp.fderiv (x := x) u e
      (fun a _ _ => (h.down (by decide)).jet (a.up j) _)
      (fun _ hy _ => h.eval j _ (hx.add hy))

end Seen

lemma ink_jet [Point] {f : Hy (SpEl ℝ)} (s : Std p.stage f) (h : Ev (Ink f))
    (n : ℕ) (x : Hy (V 3)) : JetAt p.poly n 1 f x := by
  have e (g : SpEl ℝ) : ∃ C, Ink g → ∀ y, At n y g C := by
    by_cases h : Ink g
    · obtain ⟨C, _, hc⟩ := h.local_bound n
      exact ⟨C, fun _ => hc⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose c hc using e
  exact .of_bound ((s.map c).level_bound.mono p.stage_le_poly)
    (h.mono fun h => hc _ h x)

lemma Armed.padded (h : Armed p W d P) : Seen p W 2 d.pad where
  jet _ x := ink_jet (h.sd.map Damp.pad) (h.good.mono fun h => h.padInk) 2 x
  eval _ j _ hx := (h.mono j).pad hx

lemma Armed.speed (h : Armed p W d P) (i) : Seen p W 2 (fun x => d.vel x i) where
  jet _ x := ink_jet (h.sd.map fun d x => d.vel x i)
    (h.good.mono fun h => h.velInk i) 2 x
  eval _ j _ hx := ((h.mono j).vel hx).app i

lemma Armed.carted (h : Armed p W d P) {u v : Var (SpEl ℝ)}
    (hu : Seen p W 3 u) (hv : Seen p W 3 v) :
    Seen p W 2 (d.cart u v) :=
  h.padded.mul ((Seen.sum fun i => (h.speed i).mul (hu.diff i)).add (hv.down (by decide)))

lemma Armed.quiet (h : Armed p W d P) {f : Var (SpEl ℝ)}
    (hf : Seen p W 2 f) : Seen p W 2 (d.hush f) :=
  ((Seen.const (h.padded.down (by decide) |>.mean)).mul hf).sub
    (h.padded.mul (.const (hf.down (by decide) |>.mean)))

/-! ## Computing a finite synthesis -/

lemma seen_osc {l : Var (Λ 3)} (hf : Comp p W (freq l)) :
    Seen p W 1 (osc l) where
  eval U i x hx := by
    have a : Comp p U (freq l ⬝ᵥ x) :=
      Comp.sum_univ _ fun j => ((hf.mono i).app j).mul (hx.app j)
    exact a.exp_I.congr (here_all congrArg Complex.exp (mul_comm ..))
  jet a x := by
    refine .of_pds (.of_forall (contDiff_osc _).contDiffAt) (fun v hv => ?_) (p.powers (.const _))
    have e (l : Λ 3) (x) (v) (h : List.length v ≤ 1) :
        ‖pds v (osc l) x‖ ≤ 1 + ‖freq l‖ := by
      match v with
      | [] => simp
      | [i] =>
        simpa [pds_cons, pd_osc] using (norm_le_pi_norm (freq l) i).trans
          (le_add_of_nonneg_left zero_le_one)
      | _::_::_ => simp at h
    have he := hv.mono (fun h => e l x v h)
    ugrow [he, hf.norm.bound a]

lemma sample_comp {l : Var (Λ 3)} (hf : Comp p W (freq l))
    {g : Var (SpEl ℝ)} (h : Seen p W 1 g) : Comp p W (sample g l) := by
  have o := seen_osc (l := -l) (hf.neg.congr (here_all (freq_neg l).symm))
  refine Seen.mean (f := fun x => osc (-l) x * g x) ⟨fun a x => ?_, ?_⟩
  · have t : JetAt p.poly 1 1 (fun y => (g y : ℂ)) x := (h.jet a x).map Complex.ofRealCLM
    simpa only [mul_one] using (o.jet a x).mul t (p.powers (.const _))
  · exact fun _ i x hx => (o.eval i x hx).mul_complex (h.eval i x hx).ofReal

lemma hp_comp {ξ : Var (V 3)} (hf : Comp p W ξ) {k : Var ℝ}
    (hk : Comp p W k) (h : Here W (1 ≤ k)) : Comp p W (hp k ξ) := by
  have hs : Comp p W (∑ i, ξ i ^ 2) := Comp.sum_univ _ fun i => (hf.app i).pow 2
  have b : Comp p W (brk ξ) := (Comp.one.add hs).sqrt
  exact ((b.div hk (fun [_] a => by ugrow [h.ev a])).sub .one).smoothTransition

def pack : ℤ × ℤ × ℤ ↪ Λ 3 where
  toFun z := ![z.1, z.2.1, z.2.2]
  inj' _ _ e := Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2))

def bin (n : ℤ) : Finset (Λ 3) :=
  let a := Finset.Icc (-n) n
  (a ×ˢ (a ×ˢ a)).map pack

lemma sum_bin (n : ℤ) (f : Λ 3 → ℂ) :
    ∑ l ∈ bin n, f l =
      ∑ i ∈ Finset.Icc (-n) n, ∑ j ∈ Finset.Icc (-n) n, ∑ k ∈ Finset.Icc (-n) n,
        f (pack (i, j, k)) := by
  simp [bin, Finset.sum_product]

lemma bin_high {k : ℝ} (hk : 1 ≤ k) {n : ℤ} (hn : 2*k ≤ n)
    (l) (hl : l ∉ bin n) : hp k (freq l) = 1 := by
  suffices h : 2*k ≤ brk (freq l) by
    apply Real.smoothTransition.one_of_one_le
    rwa [le_sub_iff_add_le, le_div_iff₀ (by positivity), one_add_one_eq_two]
  contrapose! hl
  have hr (i) : l i ∈ Finset.Icc (-n) n := by
    have b : |freq l i| ≤ n :=
      (norm_le_pi_norm (freq l) i).trans ((norm_le_brk _).trans (hl.le.trans hn))
    rw [freq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at b
    have z : |(l i : ℝ)| ≤ n :=
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.two_le_pi])).trans b
    exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp z)
  refine Finset.mem_map.mpr ⟨(l 0, l 1, l 2),
    Finset.mem_product.mpr ⟨hr _, Finset.mem_product.mpr ⟨hr _, hr _⟩⟩, ?_⟩
  funext i; fin_cases i <;> rfl

lemma pack_comp {i j k : Var ℤ}
    (a : Comp p W (i : Var ℝ)) (b : Comp p W (j : Var ℝ)) (c : Comp p W (k : Var ℝ)) :
    Comp p W (freq (pack (i, j, k))) := by
  refine Comp.pi_fixed fun r => (Comp.ofNat.mul Comp.real_pi).mul ?_
  fin_cases r
  · exact a
  · exact b
  · exact c

lemma bin_comp {n : Var ℤ} (hn : Comp p W (n : Var ℝ))
    (f : Var (Λ 3 → ℂ))
    (h : ∀ {U}, U ⊒[p] W → ∀ l : Var (Λ 3), Comp p U (freq l) → Comp p U (f l)) :
    Comp p W (∑ l ∈ bin n, f l) := by
  have hn' : Comp p W (Int.cast (-n) : Var ℝ) := by simpa only [Int.cast_neg] using hn.neg
  simp only [sum_bin]
  refine Comp.sum_int_Icc hn' hn _ fun _ i _ a _ => ?_
  refine Comp.sum_int_Icc (hn'.mono i) (hn.mono i) _ fun _ j _ b _ => ?_
  refine Comp.sum_int_Icc (hn'.mono (j.trans i)) (hn.mono (j.trans i)) _ fun _ k _ c _ => ?_
  exact h (k.trans (j.trans i)) _ (pack_comp (a.mono (k.trans j)) (b.mono k) c)

lemma single_comp (h : Armed p W d P)
    {u v : Var (SpEl ℝ)} (hu : Seen p W 3 u) (hv : Seen p W 3 v)
    (pu : Here W (TPer u)) (pv : Here W (TPer v))
    {k : Var ℝ} (hk : Comp p W k) (h1 : Here W (1 ≤ k))
    {x : Var (V 3)} (hx : Comp p W x) :
    Comp p W (d.single k (u, v) x) := by
  let f : Var (SpEl ℝ) := d.hush (d.cart u v)
  have hf : Seen p W 2 f := h.quiet (h.carted hu hv)
  obtain ⟨n, hn, e⟩ := ((Comp.ofNat (n := 2) |>.mul hk).add Comp.one).round_int 1 (by norm_num)
  let term : Var (Λ 3 → ℂ) :=
    fun l => osc l x * ((1 - hp k (freq l) : ℂ) * sample f l)
  have hm : Comp p W (∑ l ∈ bin n, term l) := by
    refine bin_comp hn term fun i _ hl => ?_
    have o := (seen_osc hl).eval .rfl _ (hx.mono i)
    have b := hp_comp hl (hk.mono i) (h1.mono i)
    have s := sample_comp hl ((hf.mono i).down (by decide))
    exact o.mul_complex ((Comp.one_complex.sub b.ofReal).mul_complex s)
  have rhs := (h.pad hx).ofReal.mul_complex (((hf.eval .rfl _ hx).ofReal).sub hm)
  have hstep : Comp p W (Complex.ofReal (d.single k (u, v) x)) := by
    exact rhs.congr (here_all by
      have cu := (¿hu.cd)
      have cv := (¿hv.cd)
      have cf := (¿hf.cd)
      norm_num at cu cv cf
      have nh : 2*k ≤ n := by
        have a : 2 * k + 1 - n < 1 := (abs_lt.mp ¿e).2
        linarith only [a]
      exact ((¡h.good).single_box ¿pu ¿pv (cu.of_le (by decide)) cv.continuous cf _
        (bin_high ¿h1 nh) x).symm)
  exact hstep.re

/-- Computability of detuning a displacement–velocity pair from
sample access, in the positive high-pass regime. -/
public lemma Armed.step (h : Armed p W d P)
    {I : Type} [Fintype I] {u v : Var (V 3 → I → ℝ)}
    (hu : Seen p W 3 u) (hv : Seen p W 3 v)
    (pu : Here W (TPer u)) (pv : Here W (TPer v))
    {k : Var ℝ} (hk : Comp p W k) (h1 : Here W (1 ≤ k))
    {x : Var (V 3)} (hx : Comp p W x) :
    Comp p W (d.step k (u, v) x) := by
  refine Comp.pi_fixed fun i => ?_
  simp only [step_eval]
  exact single_comp h (hu.app i) (hv.app i)
    (here_all (¿pu).map (· i)) (here_all (¿pv).map (· i)) hk h1 hx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
