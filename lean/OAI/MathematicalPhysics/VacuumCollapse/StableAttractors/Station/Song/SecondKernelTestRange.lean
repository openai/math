module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song.SecondKernelChannel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringClean
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Fourier test range

Passing from individual NSA aimed tests to a genuine open set of
frequencies disjoint from classical wavefront set, uniformly for the
receiver families. We only need the NSA tests at *characteristic*
frequencies, where the local WKB construction works.

Attention to quantifiers is required. Our aimed tests may have to allow
arbitrarily small support neighborhoods and thus cannot a priori
contradict accumulation of higher and higher order singularities. We
therefore work inside an open patch of admissible launches; prove the
local contradiction at each such characteristic launch separately,
for each fixed order; then shrink that patch once to obtain simultaneous
control to all orders.

See also `Channel` for the passage estimates and `StringClean` for
the wavefront tools. Conclusion here: `Channel.no_front`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song

set_option autoImplicit false

noncomputable section

open scoped Dominance

open scoped Accelerate FastAdditive

open Set Filter Topology Kernel Veil Weak ER Gauge

variable {c : Source.Config} {s : Station c}
variable {A : Type} {T : A → Port → TenF → ℝ} {D : Set Pt} {V : Set Port}

/-! ## Compact globalization at fixed order -/

@[expose] public def tone (i : IdS) (φ : Pt → ℝ) (ξ : Pt) (k t : ℝ) : TenF :=
  fun x => Pi.single i (waveTest φ (k • ξ) t x)

section
variable (i : IdS) (ξ : Pt) (k t : ℝ) {φ : Pt → ℝ}

lemma tone_mul (b : ℝ) : tone i (b • φ) ξ k t = b • tone i φ ξ k t := by
  ext
  simp [tone, Pi.single_apply, waveTest, mul_assoc]

lemma tone_sum {ι : Type} (s : Finset ι) (φ : ι → Pt → ℝ) :
    tone i (∑ j ∈ s, φ j) ξ k t = ∑ j ∈ s, tone i (φ j) ξ k t := by
  ext x l
  by_cases h : l = i <;>
    simp [tone, h, waveTest, Finset.sum_mul]

public lemma tone_test (hφ : Test D φ) : Test D (tone i φ ξ k t) := by
  have h : Test D (waveTest φ (k • ξ) t) := by
    refine hφ.mul (fun x _ => ?_)
    simp only [← Axes.dotL_apply]
    exact ((Axes.dotL Pt (k • ξ)).contDiff.add contDiff_const).cos.contDiffAt
  exact h.clm (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)

end

def Here (T : A → Port → TenF → ℝ) (m : ℕ) (p : Port) (x ξ : Pt) : Prop :=
  ∃ V ∈ 𝓝 p, ∃ B ∈ 𝓝 x, ∃ Γ ∈ 𝓝 ξ, Quick T V B Γ m

variable {m : ℕ}

/-- At fixed m, if `Quick` holds locally then it holds here:
any failure would give *one* test cutoff witnessing it at parameters
approaching a bad port and angle; this cutoff could in turn be
partitioned into pieces where the order-m bound does hold. -/
lemma globalize (ht : ParamAction V D T)
    {O : Set Port} {B Γ : Set Pt}
    (ho : IsCompact O) (hv : O ⊆ V)
    (hd : B ⊆ D)
    (hg : IsCompact Γ)
    (hf : ∀ p ∈ O, ∀ x ∈ B, ∀ ξ ∈ Γ, Here T m p x ξ) :
    Quick T O B Γ m := by
  intro i φ hφ
  by_contra! hh
  obtain ⟨p, hp⟩ := Ev.exists_iff.mp (Ev.all (hh Cur.n))
  obtain ⟨p₀, hp₀, hc⟩ := exists_cv_mem ho (hp.mono And.left)
  obtain ⟨ξ, hξ⟩ := Ev.exists_iff.mp (hp.mono And.right)
  obtain ⟨ξ₀, hξ₀, hc'⟩ := exists_cv_mem hg (hξ.mono And.left)
  choose U hU X hX Y hY hQ using fun x : B => hf p₀ hp₀ x x.property ξ₀ hξ₀
  obtain ⟨s, g, hg, rfl⟩ :=
    hφ.partition (U := X) fun x hx => ⟨⟨x, hx⟩, hX ⟨x, hx⟩⟩
  choose C hC using fun x => hQ x i (g x) ((hg x).mono inter_subset_right)

  have hf : Ev (∀ x ∈ s, p ∈ U x ∧ ξ ∈ Y x) :=
    (eventually_all_finset _).mpr fun x _ => (hc.ev (hU x)).and (hc'.ev (hY x))
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ x ∈ s, C x)
  apply Ev.const_iff.mp
  evt [hp, hξ, hf, Ev.le_n n] with hp hξ hf hm
  obtain ⟨k, hk, t, a, hbad⟩ := hξ.2
  change _ < k ^ _ * ‖T _ _ (tone i _ _ _ _)‖ at hbad
  rw [tone_sum, (ht.action a (hv hp.1)).toTestLinear.sum
    (fun x _ => tone_test _ _ _ _ ((hg x).mono (inter_subset_left.trans hd)))] at hbad
  refine hn.asymm ((Nat.cast_le.mpr hm).trans_lt (hbad.trans_le ?_))
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..)
    (pow_nonneg (zero_le_one.trans hk) _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => hC x p (hf x hx).1 ξ (hf x hx).2 k hk t a

/-! ## Realizing a failure of local decay by a burst -/

/-- A Fourier test: tensor index i, cutoff φ, port p,
direction η, frequency multiplier k, phase t, family index a. -/
structure Shot (A : Type) where
  i : IdS
  φ : Pt → ℝ
  p : Port
  η : Pt
  k : ℝ
  t : ℝ
  a : A

def Shot.field (w : Shot A) : TenF := tone w.i w.φ w.η w.k w.t

/-- Can still violate decay (of order m+j) after scaling
the cutoff so that even through order n it is at most k⁻ʲ. -/
lemma shoot {V' : Set Port} {B Γ : Set Pt}
    (ht : ParamAction V D T) (hv : V' ⊆ V) (hd : B ⊆ D)
    (h : ¬ Quick T V' B Γ m) (n j : ℕ) :
    ∃ w : Shot A, Test B w.φ ∧ CBd n w.φ (w.k ^ j)⁻¹ ∧
      w.p ∈ V' ∧ w.η ∈ Γ ∧ 1 ≤ w.k ∧
      n < w.k ^ (m+j) * ‖T w.a w.p w.field‖ := by
  unfold Quick at h
  push Not at h
  obtain ⟨i, φ, hφ, hh⟩ := h
  obtain ⟨C, hC⟩ := hφ.cBd n
  have hc := hC.nonneg
  obtain ⟨p, hp, ξ, hξ, k, hk, t, a, ht'⟩ := hh ((C+1)*n)
  have hk₀ := zero_lt_one.trans_le hk
  refine ⟨⟨i, ((k^j)⁻¹ * (C+1)⁻¹) • φ, p, ξ, k, t, a⟩, ?_⟩
  simp only [Shot.field]
  refine ⟨hφ.const_smul _, ?_, hp, hξ, hk, ?_⟩
  · have hC := hC.mono (le_add_of_nonneg_right zero_le_one)
    have hi := hC.const_smul ((k^j)⁻¹ * (C+1)⁻¹)
    rwa [Real.norm_of_nonneg (by positivity), inv_mul_cancel_right₀ (by positivity)] at hi
  · rw [tone_mul, (ht.action a (hv hp)).smul (tone_test _ _ _ _ (hφ.mono hd)),
      norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, pow_add, ← mul_assoc,
      mul_inv_cancel_right₀ (by positivity : k ^ j ≠ 0), mul_left_comm]
    exact (lt_inv_mul_iff₀ (by positivity)).mpr ht'

/-- Launch-localized Fourier test witnessing failure of decay at
order m, even with amplitude normalized k⁻ʲ at every derivative. -/
structure Wins (T : A → Port → TenF → ℝ) (m j : ℕ)
    (B : Set Pt) (p : Port) (x ξ : Pt) (w : ℋ (Shot A)) : Prop where
  test : Ev (Test B w.φ)
  size : Ev (CBd Cur.n w.φ (w.k ^ j)⁻¹)
  p_cv : Cv w.p p
  pos_cv (y : ℋ Pt) : Ev (y ∈ tsupport w.φ) → Cv y x
  freq_cv : Cv w.η ξ
  k : Ev (1 ≤ w.k)
  bad : Ev (Cur.n < w.k ^ m * ‖T w.a w.p w.field‖)

variable {p : Port} {x ξ : Pt}

/-- Take n infinite, neighborhoods infinitesimal. -/
lemma witness (ht : ParamAction V D T) (hp : V ∈ 𝓝 p)
    {B : Set Pt} (hd : B ⊆ D) (hb : B ∈ 𝓝 x)
    (hn : ¬ Here T m p x ξ) (j : ℕ) :
    ∃ w, Wins T (m+j) j B p x ξ w := by
  let r : ℕ → ℝ := fun n => 1 / (n+1)
  have hf (n : ℕ) : ¬ Quick T (Metric.ball p (r n) ∩ V)
      (Metric.ball x (r n) ∩ B) (Metric.ball ξ (r n)) m := by
    have hr : 0 < r n := by unfold r; positivity
    exact fun h => hn ⟨_, inter_mem (Metric.ball_mem_nhds p hr) hp,
      _, inter_mem (Metric.ball_mem_nhds x hr) hb, _, Metric.ball_mem_nhds ξ hr, h⟩
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (Ev.all
    (shoot ht inter_subset_right (inter_subset_right.trans hd) (hf Cur.n) Cur.n j))
  simp only [Ev.and_iff] at hw
  obtain ⟨ht, hs, hp, hη, hk, he⟩ := hw
  have hr : Cv (r Cur.n) 0 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.mpr Ev.le_n)
  have close {E : Type} [MetricSpace E] {x : ℋ E} {x₀}
      (hx : Ev (x ∈ Metric.ball x₀ (r Cur.n))) : Cv x x₀ :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Ev.all dist_nonneg) (hx.mono fun h => (Metric.mem_ball.mp h).le) hr)
  exact ⟨w, ht.mono (fun h => h.mono inter_subset_right), hs, close (hp.mono And.left),
    fun _ hy => close ((ht.and hy).mono fun h => (h.1.supp h.2).1), close hη, hk, he⟩

open Pinned

def key (w : Shot A) : Ten ℂ := Pi.single w.i (expi w.t)

def Shot.drive (w : ℋ (Shot A)) : Burst :=
  ⟨w.k⁻¹, w.η, fun x => w.φ x • key w⟩

lemma key_dom (w : ℋ (Shot A)) : ordinary.Dom (key w) 1 := by
  apply Dom.of_le
  evt []
  simp [key, expi, Pi.norm_single, Complex.norm_exp]

lemma drive_real (w : ℋ (Shot A)) [Cur] : real (Shot.drive w).force = w.field := by
  ext x i
  simp only [real, Burst.force, Shot.drive, Shot.field, div_inv_eq_mul, key, tone, waveTest,
    Axes.dot_pi, smul_dotProduct, smul_eq_mul, Pi.smul_apply]
  by_cases h : i = w.i
  · subst i
    simp only [Pi.single_eq_same]
    rw [mul_comm (w.η ⬝ᵥ x)]
    have e (a b : ℝ) : expi a * expi b = expi (a + b) := by
      simp [expi, mul_add, Complex.exp_add]
    rw [Complex.real_smul, mul_left_comm (expi _), e]
    simp [expi, Complex.exp_re]
  · simp [h]

variable {j : ℕ}
variable {w : ℋ (Shot A)} {B : Set Pt}

namespace Wins
variable (h : Wins T m j B p x ξ w)
include h

lemma phase (y : ℋ Pt) :
    ordinary.Sym ⊤ (fun z => expi ((w.η ⬝ᵥ z) * w.k)) y (fun _ => w.k) 1 := by
  have hd : ordinary.Drift ⊤ (fun z => (w.η ⬝ᵥ z) * w.k) y (fun _ => w.k) 1 := by
    simp only [← Axes.dot_pi, ← Axes.dotL_apply]
    apply Drift.of_linear ((Axes.dotL Pt w.η).smulRight w.k)
    intro i
    simp only [ContinuousLinearMap.smulRight_apply, Axes.dotL_apply, Axes.dot_pi, axis_pi,
      dotProduct_single, mul_one, smul_eq_mul, one_mul]
    dominance only [Cv.dom (tendsto_pi_nhds.mp h.freq_cv i)]
  unfold expi
  simp only [mul_comm Complex.I]
  exact hd.phase

lemma φ (y : ℋ Pt) : ordinary.Sym ⊤ w.φ y 1 (w.k ^ j)⁻¹ := by
  have hs (n : ℕ) : ordinary.Sym n w.φ y 1 (w.k ^ j)⁻¹ :=
    Sym.of_cb ((h.size.and (Ev.le_n n)).mono fun h => h.1.lower h.2) y
  exact ⟨fun n _ => (hs n).uc n le_rfl, fun w _ _ => (hs w.length).bound w le_rfl⟩

lemma amp (y : ℋ Pt) : ordinary.Sym ⊤ (Shot.drive w).a y 1 (w.k ^ j)⁻¹ := by
  simpa only [mul_one] using! (h.φ y).smul (.const (key_dom w))

/-- Uniform symbol cost after spending powers of k on derivatives. -/
lemma size_real (y : ℋ Pt) : ordinary.Sym j w.field y 1 1 := by
  have hcost : ordinary.Dom (1 : ℋ ℝ) w.k := by dominance only [h.k]
  have hs := (h.phase y).smul ((h.amp y).cost fun _ => hcost)
  have hs' : ordinary.Sym j (Shot.drive w).force y 1 1 := by
    unfold Burst.force
    simp only [Shot.drive, div_inv_eq_mul]
    refine Sym.of_one_cost (hs.lower le_top).uc fun v hv _ =>
      (hs.bound_iso v le_top).trans ?_
    dominance only [h.k, show v.length ≤ j by exact_mod_cast hv]
  suffices ordinary.Sym j (real (Shot.drive w).force) y 1 1 by
    simpa only [drive_real]
  exact Sym.pi fun i => (hs'.apply i).clm Complex.reCLM

lemma test_field : Ev (Test B w.field) :=
  h.test.mono fun ht => tone_test _ _ _ _ ht

lemma loud : ¬ ordinary.Dom (w.k ^ m * ‖T w.a w.p w.field‖) 1 := by
  rintro ⟨C, hc⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  apply Ev.const_iff.mp
  evt [h.bad, hc, Ev.le_n n] with hl hc hi
  rw [abs_one, mul_one] at hc
  exact hn.asymm ((Nat.cast_le.mpr hi).trans_lt (hl.trans_le ((le_abs_self _).trans hc)))

lemma to_scale (hi : ordinary.Dom (T w.a w.p w.field) 1) :
    ∃ K : Scale, Ev (w.k = K.val) := by
  have hk (b : ℝ) : Ev (b ≤ w.k) := by
    by_contra hl
    apply h.loud
    dominance only [h.k, (Ev.not_iff.mpr hl).mono (fun h => le_of_not_ge h), hi]
  refine ⟨⟨max 2 w.k, lt_of_lt_of_le (by norm_num) (le_max_left ..),
    fun b => (hk b).mono fun h => h.trans (le_max_right ..)⟩,
    (hk 2).mono fun h => (max_eq_right h).symm⟩

lemma aimed {K : Scale} (hk : Ev (w.k = K.val)) :
    (Shot.drive w).Aimed K x ξ := by
  refine ⟨⟨h.k.mono (fun h => inv_pos.mpr (zero_lt_one.trans_le h)),
    ?_, ?_, h.freq_cv.dom, ?_⟩, ?_, h.freq_cv⟩
  · change ¬ K.Lo 0 (w.k⁻¹)
    dominance only [hk]
  · change K.Modt (w.k⁻¹⁻¹)
    dominance only [hk]
  · intro y
    apply (h.amp y).of_ordinary.mono
    dominance only [h.k]
  · intro y hy
    apply h.pos_cv y
    evt [hy]
    refine closure_mono (t := Function.support w.φ) ?_ hy
    intro x hx he
    exact hx (by simp [Shot.drive, he])

end Wins

/-! ## Test range theorem -/

open Ray

/-- Compatibility: microlocal silence of the selected channels
implies silence of this family, uniformly. -/
@[expose] public def Plays (s : Station c) (η : ℝ) (mic : Prop) (N : ℤ)
    (T : A → Port → TenF → ℝ) : Prop :=
  ∀ {K p} {f : ℋ TenF}, Mute s η mic N K p f →
    ∀ q : ℋ Port, Cv q p → ∀ a : ℋ A, K.Negl (T a q f)

variable {η : ℝ} {mic : Prop} {N : ℤ} {B : Set Pt} {L : Wave.LinearEq IdS}
    {f : A → Port → TenF}

section
variable [c.Ready]

/-- Failure of *local* classical decay would give a nonstandard
witness; scale its test down by j powers to fit the budget;
aim high enough in frequency so its loudness still contradicts
silence. -/
lemma here (hs : s.Good) (ht : ParamAction V D T)
    (hp : V ∈ 𝓝 p) (hx : D ∈ 𝓝 x)
    (hm : Tuned s η mic N p x ξ) (he : Plays s η mic N T) :
    Here T m p x ξ := by
  by_contra hn

  -- Set j high enough to use finite order estimates as well as
  -- afford the launch.
  obtain ⟨_, hx, hd, hb⟩ := local_compact_nhds hx
  obtain ⟨_, ho, hv, hc⟩ := local_compact_nhds hp
  obtain ⟨j, C, _, heq⟩ := ht.bounded hc hv hb hd
  obtain ⟨w, h⟩ := witness ht hp hd hx hn (max j (Aug.forceReg c))

  -- Response is bounded, so the scale must be infinite.
  have hi : ordinary.Dom (T w.a w.p w.field) 1 := by
    obtain ⟨M, hM, hf⟩ := cb_of_sym (fun y => (h.size_real y).lower
      (Nat.cast_le.mpr (le_max_left ..)))
    have hi : Ev (‖T w.a w.p w.field‖ ≤ C * M) := by
      evt [h.p_cv.ev ho, h.test_field, hf] with hp ht hf
      exact heq ht hf (w.a, ⟨w.p, hp⟩)
    dominance only [hM, hi]
  obtain ⟨K, hk⟩ := h.to_scale hi

  -- Launch. Silence contradicts loudness.
  have hn : K.Negl (T w.a w.p w.field) := by
    refine he ?_ w.p h.p_cv w.a
    have hq := hm K _ (h.aimed hk)
    simp only [drive_real] at hq
    exact hq (hs.lab_pay hb h.test_field true fun y =>
      ((h.size_real y).lower (Nat.cast_le.mpr (le_max_right ..))).of_ordinary)
  apply h.loud
  dominance only [hk, hn]

/-- Now get an *open box*, uniform in order, by ruling out
failure of local decay everywhere on the box and globalizing. -/
lemma quiet_box (hs : s.Good)
    (h : Plain V D B s.glass T L f)
    (hp : p ∈ V) (hx : x ∈ B) (hn : ξ ≠ 0)
    {U : Set Port} (hu : U ∈ 𝓝 p)
    (hm : ∀ᶠ z : Pt × Pt in 𝓝 x ×ˢ 𝓝 ξ,
      (s.glass z.1).inv.bil z.2 z.2 = 0 → ∀ q ∈ U, Tuned s η mic N q z.1 z.2)
    (he : Plays s η mic N T) :
    ¬ PWF (packReg D T) p x ξ := by
  obtain ⟨J, hj, F, hf, hm⟩ := mem_prod_iff.mp hm
  obtain ⟨Γ, hg, hΓ, cg⟩ := local_compact_nhds (inter_mem hf (compl_singleton_mem_nhds hn))
  obtain ⟨O, ho, hO, co⟩ := local_compact_nhds (inter_mem (h.p_open.mem_nhds hp) hu)
  refine (quick_iff h.p_open h.x_open h.action hp (h.sub hx) hn).mpr
    ⟨O, ho, J ∩ B, inter_mem hj (h.openB.mem_nhds hx), Γ, hg, fun m => ?_⟩
  apply globalize h.action co (hO.trans inter_subset_left)
    (inter_subset_right.trans h.sub) cg
  rintro q hq y ⟨hyj, hy⟩ ζ hz
  obtain ⟨hq, hu⟩ := hO hq
  obtain ⟨hz, hn⟩ := hΓ hz

  -- Only possible loss of local decay would already be in the
  -- wavefront set; therefore characteristic; therefore excluded.
  by_cases hw : PWF (packReg D T) q y ζ
  · exact here hs h.action (h.p_open.mem_nhds hq) (h.x_open.mem_nhds (h.sub hy))
      (hm (a := (y, ζ)) ⟨hyj, hz⟩ (h.elliptic hq hy hw) q hu) he
  obtain ⟨_, hv, _, hb, _, hg, hall⟩ :=
    (quick_iff h.p_open h.x_open h.action hq (h.sub hy) hn).mp hw
  exact ⟨_, hv, _, hb, _, hg, hall m⟩

/-- Wavefront consequence of microlocal silence. -/
public theorem Channel.no_front {t : ℝ} {z : Phase 3} (hr : Channel s η mic N p t z)
    (hs : s.Good) (h : Plain V D B s.glass T L f)
    (hp : p ∈ V) (hx : event t z ∈ B) (hz : z.2 ≠ 0)
    (he : Plays s η mic N T) :
    ¬ PWF (packReg D T) p (event t z) (Ray.momentum s.glass 0 t z) := by
  obtain ⟨_, hu, _, hj, hr⟩ := mem_prod_iff.mp hr
  let x := event t z
  let ξ := cov (s.glass x) 0 z.2
  have hn : ξ ≠ 0 := fun e => hz (by simpa [ξ, cov] using congrArg X.tail e)
  refine quiet_box hs h hp hx hn hu ?_ he

  -- Every nearby characteristic frequency is a ray momentum:
  -- positive sign persists; project and lift back.
  rw [← nhds_prod_eq]
  have hx₁ := continuous_fst.tendsto (x, ξ)
  have hg := h.metric x hx
  have hg' := hg.eventually_temporal.self_of_nhds
  have hp : 0 < (s.glass x).inv.mv ξ 0 :=
    vel_pos hg' ((radicand_zero_pos hg').mpr hz)
  have hv := Mat.smooth_mv.continuous.continuousAt.tendsto.comp
    (((Mat.continuousAt_inv hg'.lorentz.det).tendsto.comp
      (hg.smooth.continuousAt.tendsto.comp hx₁)).prodMk_nhds (continuous_snd.tendsto _))
  have hp := (tendsto_pi_nhds.mp hv 0) (lt_mem_nhds hp)
  have hw : Tendsto (fun w : Pt × Pt => (w.1 0, X.tail w.1, X.tail w.2)) (𝓝 (x, ξ)) (𝓝 (t, z)) := by
    have hf : Continuous (fun w : Pt × Pt => (w.1 0, X.tail w.1, X.tail w.2)) := by fun_prop
    simpa [x, ξ, event, cov] using hf.tendsto (x, ξ)
  filter_upwards [hx₁ hg.eventually_temporal, hp, hw hj] with w hg hp hj
  intro hn q hq
  have hr := hr (a := (q, _, _, _)) ⟨hq, hj⟩
  have he := cov_tail (μ := 0) (q := w.2) hg (by simpa using hn) (le_of_lt hp)
  simpa only [mem_ofPred_eq, Ray.momentum, event, X.cons_tail, Pi.zero_apply, he] using hr

end

public lemma plays_bass (L : s.U →L[ℝ] ℝ) :
    Plays s η mic N (fun (_ : Unit) _ g => L (s.bass g)) :=
  fun h _ _ _ => h.1.fixL L

public lemma plays_alto (hm : mic) :
    Plays s η mic N (fun _ : Unit => s.alto) :=
  fun h _ hc _ => (h.2 hm _ hc).1

public lemma plays_twilight (hm : mic) {N' : ℤ} (hn : N ≤ N') :
    Plays s η mic N (s.twilight η N') :=
  fun h _ hc n => (h.2 hm _ hc).2 _ (Ev.all (hn.trans n.property))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song
