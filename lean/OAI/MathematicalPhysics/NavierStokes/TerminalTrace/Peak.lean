module

public import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Statement
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.PhysicalEstimates
import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Carleman
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.Analysis.Calculus.JetBounds.Pointwise


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Real ContDiff

namespace TerminalTrace.Peak

open BoundedMild
open scoped FastVector FastLp FastSob

/-! ## Normalized solution

Unit viscosity. Measurement at `t`, lifespan `T` at most `t+1`.
Our estimates are uniform, even if the gap is arbitrarily small.
-/

structure Run (M : ℝ) where
  f : Leb ⊤ R3
  T : ℝ
  t : ℝ
  r : ℝ
  early : 2 < t
  live : t < T
  soon : T ≤ t + 1
  lt_life (s : ℝ) : s < lifespan 1 f ↔ s < T
  hf : Solenoidal f
  small : r ≤ 1
  speed {s} : s ∈ Ioo 0 T → ∀ x, ‖velocity 1 f s x‖ ≤ M * (r + 1 / (√(T - s) + ‖x‖))

variable {M : ℝ}

namespace Run

variable (u : Run M)

abbrev v := velocity 1 u.f

def mid : ℝ := u.t - 1 / 2

lemma mid_eq : u.mid = u.t - 1 / 2 := rfl

lemma subset : Icc (u.t - 1) u.t ⊆ Ioo 0 u.T :=
  Icc_subset_Ioo (by linarith [u.early]) u.live

lemma last : u.t ∈ Icc (u.t - 1) u.t :=
  right_mem_Icc.mpr (sub_le_self _ zero_le_one)

lemma mid_slab : u.mid ∈ Icc (u.t - 1) u.t := by
  rw [u.mid_eq]; constructor <;> linarith

lemma mid_mem : u.mid ∈ Ioo 0 u.T := u.subset u.mid_slab

lemma gap : 1 / 2 ≤ √(u.T - u.mid) :=
  Real.le_sqrt_of_sq_le (by linarith [u.mid_eq, u.live])

lemma active {s : ℝ} (hs : s ∈ Ioo 0 u.T) : s ∈ positiveTimes 1 u.f :=
  ⟨hs.1, (u.lt_life _).mpr hs.2⟩

/-- Convert the speed envelope to a bound at a given radius. -/
lemma radius (hM : 0 < M) {s : ℝ} (hs : s ∈ Ioo 0 u.T) (x : R3)
    {p : ℝ} (hp : 0 < p) (hr : u.r ≤ 1 / p) (hd : p ≤ 2 * (√(u.T - s) + ‖x‖)) :
    ‖u.v s x‖ ≤ 3 * M / p :=
  calc
    _ ≤ _ := u.speed hs x
    _ ≤ M * (1 / p + 2 / p) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hr ?_) hM.le
      have : 0 < u.T - s := sub_pos.mpr hs.2
      exact (div_le_div_iff₀ (by positivity) hp).mpr ((one_mul p).trans_le hd)
    _ = 3 * M / p := by ring

lemma norm_le {s} (hs : s ∈ Ioo 0 u.T) {B : ℝ} (h : ∀ x, ‖u.v s x‖ ≤ B) :
    ‖solution 1 u.f s‖ ≤ B := by
  apply norm_lpTop_le ((norm_nonneg _).trans (h 0))
  filter_upwards [velocity_ae zero_lt_one (u.active hs)] with x hx
  exact hx ▸ h x

end Run

/-! ## At the midpoint: speed and curl lower bounds -/

section

lemma speed_lower (M : ℝ) : ∃ c > (0 : ℝ), ∀ u : Run M, ∃ x, c < ‖u.v u.mid x‖ := by
  obtain ⟨a, ha, h⟩ := short zero_lt_one
  refine ⟨a / √2, by positivity, fun u => ?_⟩
  by_contra! small
  have mem := u.active u.mid_mem
  have two : (0 : ℝ) ≤ 2 := by norm_num
  have lt := (restart_lifespan zero_lt_one mem.1.le mem.2).mpr
    (h _ two ((le_div_iff₀' (by positivity)).mp (u.norm_le u.mid_mem small))).1
  have := (u.lt_life _).mp lt
  linarith [u.soon, u.mid_eq]

open PhysicalRecovery (d d_pos one_le_d)

lemma curl_lower (hM : 0 < M) :
    ∃ r₀ > (0 : ℝ), ∃ L > (0 : ℝ), ∃ b > (0 : ℝ),
      ∀ u : Run M, u.r ≤ r₀ → ∃ y, ‖y‖ ≤ L ∧ b ≤ ‖curl (u.v u.mid) y‖ := by
  obtain ⟨c, hc, low⟩ := speed_lower M
  obtain ⟨C, hC, est⟩ := PhysicalRecovery.curl_estimate
  have cpos := zero_lt_one.trans_le hC
  let L := 8 * C * (3 * M) / c
  have hL : 0 < L := by unfold L; positivity
  let h := 3 * M / L
  have hh : 0 < h := by unfold h; positivity
  have budget : 8 * C * h = c := by unfold h L; field_simp
  refine ⟨1 / L, by positivity, L, hL, h / L ^ 2, by positivity, fun u hr => ?_⟩
  -- On d ≤ L, velocity decays; farther out it stays small.
  have cap (y : R3) {p : ℝ} (hp : 0 < p) (hi : p ≤ L) (hd : p ≤ PhysicalRecovery.d y) :
      ‖u.v u.mid y‖ ≤ 3 * M / p :=
    u.radius hM u.mid_mem y hp (hr.trans (one_div_le_one_div_of_le hp hi)) (by
      unfold PhysicalRecovery.d at hd
      linarith only [hd, u.gap, norm_nonneg y])
  obtain ⟨x, hx⟩ := low u
  have near : PhysicalRecovery.d x ≤ L / 8 := by
    by_contra! far
    apply hx.not_ge
    calc
      _ ≤ 3 * M / (L / 8) := cap x (by positivity) (by linarith only [hL]) far.le
      _ = 8 * h := by unfold h; ring
      _ ≤ 8 * C * h := mul_le_mul_of_nonneg_right (by linarith only [hC]) hh.le
      _ = c := budget
  -- Thus if curl stayed small, the velocity peak is excluded by CurlEstimate.
  by_contra! no
  have cw (y : R3) (hy : PhysicalRecovery.d y ≤ L) :
    ‖curl (u.v u.mid) y‖ ≤ h / PhysicalRecovery.d y ^ 2 := by
    have : 0 < PhysicalRecovery.d y := PhysicalRecovery.d_pos y
    refine (no y (by unfold PhysicalRecovery.d at hy; linarith only [hy])).le.trans ?_
    exact div_le_div_of_nonneg_left hh.le (pow_pos this _) (pow_le_pow_left₀ this.le hy _)
  have act := u.active u.mid_mem
  have smooth : ContDiff ℝ 1 (u.v u.mid) := (BoundedMild.slice zero_lt_one act).of_le (by simp)
  apply hx.not_ge
  calc
    _ ≤ C * (h / PhysicalRecovery.d x + 3 * M / L) :=
      est hL hh.le (by positivity) smooth (coordDivergence_velocity zero_lt_one u.hf act)
        (fun y hy => cap y (PhysicalRecovery.d_pos y) hy le_rfl) cw x near
    _ ≤ C * (h + h) := mul_le_mul_of_nonneg_left (add_le_add
        (div_le_self hh.le (PhysicalRecovery.one_le_d x)) le_rfl) cpos.le
    _ ≤ c := by linarith only [budget, hc]

end

/-! ## Uniform spatial regularity -/

section

lemma regular (u : Run M) {a b} (h : Icc a b ⊆ positiveTimes 1 u.f) :
    StableCascade.DriftSlab 1 u.v (fun _ _ => 0) a b where
  smooth _ hs := BoundedMild.slice zero_lt_one (h hs)
  mild _ hs _ ht lt x := by
    simp only [show (fun _ : R3 => (0 : R3)) = 0 from rfl, add_zero]
    exact BoundedMild.balance zero_lt_one (h hs).1.le lt (h ht) (velocity_ae zero_lt_one (h hs)) x

lemma seed (hM : 0 < M) :
    ∃ B : ℝ, ∀ u : Run M, JetBoundOn 3 1 1 (u.v (u.t - 1)) univ B := by
  obtain ⟨τ, ⟨hp, hτ⟩, C, h⟩ := restart_jetNorm zero_lt_one zero_lt_one (3 * M) 3
  refine ⟨C, fun u => ?_⟩
  let s := u.t - 1 - τ
  have hs : s ∈ Ioo 0 u.T := by unfold s; constructor <;> linarith [u.early, u.live]
  have ha := u.active (u.subset (left_mem_Icc.mpr u.last.1))
  refine h (by linarith [u.early]) ha.2 ?_
  apply u.norm_le hs
  intro x
  have gap : 1 ≤ √(u.T - s) := Real.le_sqrt_of_sq_le (by unfold s; linarith [u.live])
  simpa using u.radius hM hs x zero_lt_one (by simpa using u.small)
    (by linarith only [gap, norm_nonneg x])

def Jets (u : Run M) (A : ℝ) : Prop :=
  ∀ s ∈ Icc (u.t - 1) u.t, ∀ x : R3, ∀ d ∈ Ioc (0 : ℝ) 1, d ≤ √(u.T - s) + ‖x‖ →
    JetBoundAt 3 1 d (u.v s) x (A / d)

lemma jets (hM : 0 < M) :
    ∃ A > (0 : ℝ), ∀ u : Run M, Jets u A := by
  obtain ⟨C, hj⟩ := seed hM
  obtain ⟨N, est⟩ := PhysicalRecovery.interior_estimate 3 (by decide)
  obtain ⟨B, hB, bm, bc⟩ : ∃ B : ℝ, 10 ≤ B ∧ 3 * M ≤ B ∧ C ≤ B := by
    apply Eventually.exists (f := atTop)
    simp only [eventually_and, eventually_ge_atTop, and_self]
  have b1 : 1 ≤ B := by linarith only [hB]
  have bp := zero_lt_one.trans_le b1
  refine ⟨B ^ N, by positivity, fun u s hs => ?_⟩
  -- Freeze the weight at time s; on the preceding interval bounded speed
  -- in this weight gives jet control.
  let p : PhysicalRecovery.Radius :=
    ⟨0, √(u.T - s), 1, Real.sqrt_pos.mpr (sub_pos.mpr (u.subset hs).2),
    zero_lt_one⟩
  have cap (x) : p x ≤ 1 := p.le_cap x
  have eq (x) : p x = min 1 (√(u.T - s) + ‖x‖) := by simpa [p] using p.eq x
  have sub : Icc (u.t - 1) s ⊆ Ioo 0 u.T := (Icc_subset_Icc_right hs.2).trans u.subset
  have ok : Icc (u.t - 1) s ⊆ positiveTimes 1 u.f := fun _ h => u.active (sub h)
  have init (x) : JetBoundAt 3 1 (p x / B) (u.v (u.t - 1)) x (B / p x) :=
    ((hj u x trivial).shrink ((div_le_one bp).mpr ((cap x).trans b1))).weaken
      (bc.trans (le_div_self bp.le (p.pos x) (cap x)))
  have bound (t) (ht : t ∈ Icc (u.t - 1) s) (x) : ‖u.v t x‖ ≤ B / p x := by
    have cover : p x ≤ √(u.T - t) + ‖x‖ := (eq x).trans_le ((min_le_right ..).trans
      (add_le_add_left (Real.sqrt_le_sqrt (sub_le_sub_left ht.2 _)) _))
    refine (u.radius hM (sub ht) x (p.pos x)
      (u.small.trans (le_div_self zero_le_one (p.pos x) (cap x)))
      (by linarith only [p.pos x, cover])).trans (div_le_div_of_nonneg_right bm (p.pos x).le)
  have result := est p hB ⟨div_le_self zero_le_one b1, b1⟩ (regular u ok)
    (bc_velocity zero_lt_one u.f 3 ok)
    (fun _ _ x => JetBoundAt.zero.weaken (one_div_pos.mpr (p.pos x)).le) init bound
  intro x d hd hx
  have le : d ≤ p x := (le_min hd.2 hx).trans_eq (eq x).symm
  exact ((result.jet s ⟨hs.1, le_rfl⟩ x).shrink le).weaken
    (div_le_div_of_nonneg_left (by positivity) hd.1 le)

end

/-! ## Shift the midpoint curl peak away from the origin -/

open Metric

lemma persist {r b A : ℝ} (hr : 0 < r) (hb : 0 < b) (hA : 0 < A) :
    ∃ ε ∈ Ioc 0 r, ∀ (f : R3 → R3) (x : R3),
      JetBoundOn 1 1 r f (closedBall x r) A → b ≤ ‖f x‖ →
      ∀ y ∈ closedBall x ε, ε ≤ ‖f y‖ := by
  let ε := min r (b / (1 + A / r))
  have er : ε ≤ r := min_le_left ..
  have budget : (1 + A / r) * ε ≤ b := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨ε, ⟨by unfold ε; positivity, er⟩, fun f x hf hx y hy => ?_⟩
  have diff : ‖f x‖ - ‖f y‖ ≤ A / r * ε := calc
    _ ≤ ‖f x - f y‖ := norm_sub_norm_le ..
    _ ≤ A / r * ‖x - y‖ :=
      (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hf.smooth hz).differentiableAt (by simp))
        (fun z hz => (hf z hz).fderiv_le hr le_rfl) (closedBall_subset_closedBall er hy)
        (mem_closedBall_self hr.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm, dist_comm]) (by positivity)
  linarith only [hx, diff, budget]

lemma away {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ u : Run M, Jets u A →
      ∀ x, b ≤ ‖curl (u.v u.mid) x‖ →
        ∃ y, ‖y‖ ∈ Icc (2 * δ) (‖x‖ + 1) ∧ δ ≤ ‖curl (u.v u.mid) y‖ := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have bound : 0 < 3 * pdCost 2 1 (1 / 2) * (A / (1 / 2)) :=
    mul_pos (mul_pos (by norm_num) (pdCost_pos _ _ hp)) (by positivity)
  obtain ⟨ε, ⟨he, hi⟩, h⟩ := persist hp hb bound
  refine ⟨ε / 4, ⟨by positivity, by linarith only [hi]⟩, fun u hj x peak => ?_⟩
  have jet : JetBoundOn 3 1 (1 / 2) (u.v u.mid) (closedBall x (1 / 2)) (A / (1 / 2)) :=
    fun z _ => hj _ u.mid_slab z _ ⟨hp, by norm_num⟩
      (u.gap.trans (le_add_of_nonneg_right (norm_nonneg z)))
  have low := h _ x ((jet.curl hp).order (by decide)) peak
  have shrink : ε / 4 ≤ ε := by linarith only [he]
  by_cases large : 2 * (ε / 4) ≤ ‖x‖
  · exact ⟨x, ⟨large, le_add_of_nonneg_right zero_le_one⟩,
      shrink.trans (low x (mem_closedBall_self he.le))⟩
  · obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := x)).mpr he.le
    have eq : dist y x = ε := hy
    refine ⟨y, ⟨?_, ?_⟩, shrink.trans (low y eq.le)⟩
    · linarith only [large, eq, dist_le_norm_add_norm y x]
    · have := norm_sub_norm_le y x
      rw [← dist_eq_norm, eq] at this
      linarith only [this, hi]

/-! ## Propagate exterior nontriviality to the last slice -/

def Run.w (u : Run M) (s : ℝ) := curl (u.v (u.t - 1 + s))

lemma Run.back (u : Run M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u.t - 1 + s ∈ Icc (u.t - 1) u.t := by constructor <;> linarith [hs.1, hs.2]

lemma Run.smooth (u : Run M) (p : ℝ × R3) (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (Function.uncurry u.w) p := by
  have act := u.active (u.subset (u.back hp))
  have joint : ContDiffAt ℝ ∞ (Function.uncurry u.v) (u.t - 1 + p.1, p.2) :=
    (smooth_velocity zero_lt_one _).contDiffAt
      (((isOpen_positiveTimes _ _).prod isOpen_univ).mem_nhds ⟨act, trivial⟩)
  have der : ContDiffAt ℝ ∞ (fun q : ℝ × R3 => fderiv ℝ (u.v (u.t - 1 + q.1)) q.2) p := by
    refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_snd (by simp)
    exact joint.comp (p, p.2) (f := fun q => (u.t - 1 + q.1.1, q.2)) (by fun_prop)
  simp only [Function.uncurry_def, Run.w, curl_op.apply]
  exact ContDiffAt.sum fun i _ =>
    (curlCoeff (𝕜 := ℝ) i).contDiff.contDiffAt.comp p
      (der.clm_apply (contDiffAt_const (c := unitVec i)))

/-- The bounds for backward propagation, directly from a three-jet. -/
lemma parabolic {r : ℝ} (hr : 0 < r) (A L : ℝ) :
    ∃ K ≥ L, ∀ (v : R3 → R3) (x : R3), JetBoundAt 3 1 r v x A →
      let w := curl v
      Carleman.ParabolicAt K w x (coordLaplacian w x + advect w v x - advect v w x) := by
  let B := 3 * pdCost 2 1 r * A
  obtain ⟨C, c0, va, vd, wa, wd, wl⟩ :
      ∃ C, 0 ≤ C ∧ A ≤ C ∧ A / r ≤ C ∧ B ≤ C ∧ B / r ≤ C ∧ lapCost 3 0 1 r * B ≤ C := by
    apply Eventually.exists (f := atTop)
    simp only [eventually_and, eventually_ge_atTop, and_self]
  let K := max L (C + C * (C + C))
  have ck : C ≤ K := (le_add_of_nonneg_right (by positivity : 0 ≤ C * (C + C))).trans
    (le_max_right ..)
  refine ⟨K, le_max_left .., fun v x hv => ?_⟩
  intro w
  have hw : JetBoundAt 2 1 r w x B := hv.curl hr
  have wa' := hw.norm_le.trans wa
  have wd' := (hw.fderiv_le hr (by decide)).trans wd
  have defect : ‖advect w v x - advect v w x‖ ≤ C * (‖w x‖ + ‖fderiv ℝ w x‖) := by
    rw [advect_eq_fderiv, advect_eq_fderiv, mul_add]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right
        ((hv.fderiv_le hr (by decide)).trans vd) (norm_nonneg _))
    · rw [mul_comm]
      exact (ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul_of_nonneg_left (hv.norm_le.trans va) (norm_nonneg _))
  rw [add_sub_assoc]
  refine ⟨wa'.trans ck, ?_, wd'.trans ck, ?_⟩
  · refine (norm_add_le ..).trans ((add_le_add ((hw.coordLaplacian (k := 0) hr).norm_le.trans wl)
      (defect.trans (mul_le_mul_of_nonneg_left (add_le_add wa' wd') c0))).trans (le_max_right ..))
  · rw [add_sub_cancel_left]
    exact defect.trans (mul_le_mul_of_nonneg_right ck (by positivity))

lemma propagate {δ L : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hL : 0 < L) (A : ℝ) :
    ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u : Run M, Jets u A →
      (∃ y, ‖y‖ ∈ Icc (2 * δ) L ∧ δ ≤ ‖curl (u.v u.mid) y‖) →
      ∃ x, ‖x‖ ∈ Icc δ R ∧ c ≤ ‖curl (u.v u.t) x‖ := by
  obtain ⟨K, hK, pk⟩ := parabolic hδ.1 (A / δ) L
  obtain ⟨R, hR, c, hc, back⟩ := Carleman.backward K δ (hL.trans_le hK) hδ.1
  refine ⟨R, hR, c, hc, fun u hj hy => ?_⟩
  rw [← show u.w 1 = curl (u.v u.t) by simp [Run.w]]
  apply back u.w u.smooth
  · intro s hs x hx
    have mem := u.back hs
    have der : HasDerivAt (fun r => u.t - 1 + r) 1 s := (hasDerivAt_id' s).const_add _
    have eq := (curl_pde zero_lt_one u.hf (u.active (u.subset mem)) x).scomp s der
    rw [one_smul, one_smul] at eq
    rw [show deriv (fun r => u.w r x) s = _ from eq.deriv]
    exact pk _ _ (hj _ mem x δ hδ (hx.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))))
  · rw [Run.w, show u.t - 1 + 1 / 2 = u.mid by rw [u.mid_eq]; ring]
    obtain ⟨y, ⟨lo, hi⟩, peak⟩ := hy
    exact ⟨y, ⟨lo, hi.trans hK⟩, peak⟩

/-! ## Return to velocity -/

def Bubble (u : Run M) (ε R : ℝ) : Prop :=
  ∃ y, ‖y‖ ∈ Icc ε R ∧ ∀ x ∈ closedBall y ε, ε ≤ ‖u.v u.t x‖

lemma recover {δ A c : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hA : 0 < A) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ u : Run M, Jets u A →
      ∀ x, δ ≤ ‖x‖ → c ≤ ‖curl (u.v u.t) x‖ → Bubble u ε (‖x‖ + 1) := by
  let r := δ / 4
  have hr : 0 < r := div_pos hδ.1 (by norm_num)
  have eq : δ = 4 * r := by unfold r; ring
  have hi : r ≤ 1 := by linarith only [eq, hδ.2]
  have cost : 0 < 3 * pdCost 1 1 r := mul_pos (by norm_num) (pdCost_pos _ _ hr)
  -- On a ball of radius r, small velocity forces small jet at center.
  obtain ⟨b, hb, small⟩ := small_jetNorm_of_small (E := R3) (F := R3) 2 1 (A / r) hr
    (div_pos (half_pos hc) cost)
  obtain ⟨ε, ⟨he, he'⟩, spread⟩ := persist hr hb (div_pos hA hr)
  refine ⟨ε, he, fun u hj x hx peak => ?_⟩
  have j (z) (hz : r ≤ ‖z‖) := hj _ u.last z r ⟨hr, hi⟩ (hz.trans
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  have lower {y z : R3} (h : z ∈ closedBall y r) : ‖y‖ ≤ ‖z‖ + r := by
    rw [← sub_le_iff_le_add']
    exact (norm_sub_norm_le ..).trans (by rwa [← dist_eq_norm, dist_comm])
  have jet : JetBoundOn 3 1 r (u.v u.t) (closedBall x r) (A / r) :=
    fun z hz => j z (by linarith only [eq, hx, hr, lower hz])
  obtain ⟨y, hy, high⟩ : ∃ y ∈ closedBall x r, b < ‖u.v u.t y‖ := by
    by_contra! low
    have cap := ((small jet low).curl (k := 1) hr).norm_le
    rw [mul_div_cancel₀ _ cost.ne'] at cap
    exact (half_lt_self hc).not_ge (peak.trans cap)
  have bound : 2 * r ≤ ‖y‖ := by linarith only [eq, hx, hr, lower hy]
  refine ⟨y, ⟨by linarith only [bound, he', hr], ?_⟩, spread _ _ ?_ high.le⟩
  · exact (lower (y := y) (z := x) (by rwa [mem_closedBall, dist_comm])).trans (by gcongr)
  · exact fun z hz => (j z (by linarith only [lower hz, bound])).order (by decide)

/-- The normalized result. -/
lemma bubble
    (hM : 0 < M) :
    ∃ r₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ u : Run M, u.r ≤ r₀ → Bubble u ε R := by
  obtain ⟨A, hA, hj⟩ := jets hM
  obtain ⟨r₀, hr, L, hL, b, hb, low⟩ := curl_lower hM
  obtain ⟨δ, hδ, shift⟩ := away (M := M) hb hA
  obtain ⟨R, hR, c, hc, prop⟩ := propagate (M := M) hδ (add_pos hL zero_lt_one) A
  obtain ⟨ε, he, recov⟩ := recover (M := M) hδ hA hc
  refine ⟨r₀, hr, ε, he, R + 1, by positivity, fun u hu => ?_⟩
  obtain ⟨x, hx, peak⟩ := low u hu
  obtain ⟨y, ⟨lo, hi⟩, peak⟩ := shift u (hj u) x peak
  obtain ⟨z, ⟨hz, hz'⟩, peak⟩ := prop u (hj u) ⟨y, ⟨lo, hi.trans (by gcongr)⟩, peak⟩
  obtain ⟨w, ⟨hw, hw'⟩, ball⟩ := recov u (hj u) z hz peak
  exact ⟨w, ⟨hw, hw'.trans (by gcongr)⟩, ball⟩

/-! ## Change of units

For time scale `r^2` use length unit `r*√ν` and multiply velocity by `r/√ν`.
-/

variable {ν B : ℝ}

lemma scale_solution
    (hν : 0 < ν) (u : Sample ν B) {r : ℝ} (hr : 0 < r) :
    ∃ f : Leb ⊤ R3, Solenoidal f ∧
      (∀ s : ℝ, s < lifespan 1 f ↔ s < u.T / r ^ 2) ∧
      ∀ s ∈ Ioo (0 : ℝ) (u.T / r ^ 2), ∀ x,
        velocity 1 f s x = (r / √ν) • u.vel (r ^ 2 * s) ((r * √ν) • x + u.z) := by
  have ha : 0 < r / √ν := by positivity
  have hp : 0 < r ^ 2 := by positivity
  have hl : 0 < r * √ν := by positivity
  have vis : 1 * (r * √ν) ^ 2 = r ^ 2 * ν := by rw [one_mul, mul_pow, Real.sq_sqrt hν.le]
  have quad : 1 * (r / √ν) * (r * √ν) = r ^ 2 * 1 := by field_simp
  let g := SobolevSolution.rescale (r / √ν) (r * √ν) u.z u.data
  have hk : 2 ≤ 3 := by decide
  have hw := SobolevSolution.good_polynomial hk
  have z : SobolevSolution.Resize ν 1 1 1 (r / √ν) (r ^ 2) (r * √ν) := ⟨hν, ha.ne', hp, hl, vis, quad⟩
  have life_eq (s : ℝ) : s < SobolevSolution.lifespan 1 1 g ↔ s < u.T / r ^ 2 := by
    rw [z.lifespan_iff hk u.z, u.life, EReal.coe_lt_coe_iff, lt_div_iff₀' hp]
  refine ⟨g.toLp ⊤, ?_, ?_, ?_⟩
  · exact (SobolevSolution.solenoidal_rescale _ hl _ u.sol).congr
      (HartleySpace.toLp_ae hw.1 le_top g).symm
  · rwa [lifespan_toLp hw zero_lt_one]
  · intro s hs x
    have lt : (↑(r ^ 2 * s) : EReal) < SobolevSolution.lifespan ν 1 u.data := by
      rw [u.life, EReal.coe_lt_coe_iff]
      exact (lt_div_iff₀' hp).mp hs.2
    rw [velocity_toLp hw zero_lt_one hs.1.le ((life_eq s).mpr hs.2),
      z.solution_eq hk u.z hs.1.le lt, SobolevSolution.rescale_apply hk _ hl]
    rfl

def cost (ν B : ℝ) := B / √ν / min 1 (√ν)

lemma scale_speed (hν : 0 < ν) (hB : 0 < B) (u : Sample ν B) {r : ℝ} (hr : 0 < r)
    {s} (hs : s ∈ Ioo (0 : ℝ) (u.T / r ^ 2)) (x : R3) :
    ‖(r / √ν) • u.vel (r ^ 2 * s) ((r * √ν) • x + u.z)‖ ≤
      cost ν B * (r + 1 / (√(u.T / r ^ 2 - s) + ‖x‖)) := by
  have hp : 0 < r ^ 2 := by positivity
  let d := √(u.T / r ^ 2 - s) + ‖x‖
  let m := min 1 (√ν)
  have hd : 0 < d :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)) (norm_nonneg _)
  have hm : 0 < m := by unfold m; positivity
  have le : r * (m * d) ≤ √(u.T - r ^ 2 * s) + (r * √ν) * ‖x‖ := by
    have eq : u.T - r ^ 2 * s = r ^ 2 * (u.T / r ^ 2 - s) := by
      rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    rw [eq, Real.sqrt_mul hp.le, Real.sqrt_sq hr.le]
    unfold d
    rw [mul_add, mul_add, ← mul_assoc r m, ← mul_assoc r m]
    have le : r * m ≤ r := mul_le_of_le_one_right hr.le (min_le_left ..)
    exact add_le_add (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le)
        (norm_nonneg _))
  have pt : r ^ 2 * s ∈ Ioo 0 u.T := ⟨mul_pos hp hs.1, (lt_div_iff₀' hp).mp hs.2⟩
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ r / √ν)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (u.env.speed _ pt _) (by positivity)
    _ ≤ r / √ν * (B * (1 / m + 1 / (r * (m * d)))) := by
      rw [add_sub_cancel_right, norm_smul_of_nonneg (by positivity : 0 ≤ r * √ν)]
      have : 1 ≤ 1 / m := le_div_self zero_le_one hm (min_le_left ..)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add this
        (one_div_le_one_div_of_le (by positivity) le)) hB.le) (by positivity)
    _ = (B / √ν / m) * (r + 1 / d) := by field_simp

lemma normalize
    (hν : 0 < ν) (hB : 0 < B) (u : Sample ν B)
    {t r : ℝ} (ht : t < u.T) (hr : r ∈ Ioc (0 : ℝ) 1) (small : r ≤ √(B⁻¹) / 2)
    (gap : √(u.T - t) ≤ r) :
    ∃ v : Run (cost ν B), v.r = r ∧
      ∀ x, v.v v.t x = (r / √ν) • u.vel t ((r * √ν) • x + u.z) := by
  obtain ⟨f, hf, life, eq⟩ := scale_solution hν u hr.1
  have hp := pow_pos hr.1 2
  have soon : u.T / r ^ 2 ≤ t / r ^ 2 + 1 := by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_one hp]
    exact (Real.sqrt_le_iff.mp gap).2
  have early : 2 < t / r ^ 2 := by
    have lower : 4 ≤ u.T / r ^ 2 := by
      apply (le_div_iff₀ hp).mpr
      have : (2 * r) ^ 2 ≤ B⁻¹ :=
        (Real.le_sqrt (by have := hr.1; positivity) (by positivity)).mp (by linarith only [small])
      linarith only [this, u.env.lower]
    linarith only [lower, soon]
  have live := div_lt_div_of_pos_right ht hp
  let v : Run (cost ν B) :=
    ⟨f, _, _, r, early, live, soon, life, hf, hr.2, fun hs x => by
      rw [eq _ hs]; exact scale_speed hν hB u hr.1 hs x⟩
  refine ⟨v, rfl, fun x => ?_⟩
  simpa [mul_div_cancel₀ _ hp.ne'] using eq _ ⟨by linarith, live⟩ x

lemma denormalize (v : Run M) {c L R a ℓ ε : ℝ} (ha : 0 < a) (hl : 0 < ℓ)
    (hR : 0 < R) (he : 0 < ε)
    (lower : 2 * ε * R ≤ ℓ * c) (upper : ℓ * L ≤ R / 2) (amp : a * ε ≤ c * R)
    (bubble : Bubble v c L)
    {f : R3 → R3} {z : R3} (eq : ∀ x, v.v v.t x = a • f (ℓ • x + z)) :
    ∃ y, dist y z ∈ Icc (2 * ε * R) (R / 2) ∧ ∀ x ∈ ball y (ε * R), ε / R ≤ ‖f x‖ := by
  obtain ⟨y, ⟨lo, hi⟩, peak⟩ := bubble
  refine ⟨ℓ • y + z, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_right, norm_smul_of_nonneg hl.le]
    exact ⟨lower.trans (by gcongr), (mul_le_mul_of_nonneg_left hi hl.le).trans upper⟩
  · intro X
    obtain ⟨x, rfl⟩ : ∃ x, ℓ • x + z = X :=
      ⟨ℓ⁻¹ • (X - z), by rw [smul_inv_smul₀ hl.ne', sub_add_cancel]⟩
    rw [mem_ball, dist_add_right, dist_smul₀, Real.norm_of_nonneg hl.le]
    intro hx
    have small := le_of_mul_le_mul_left
      (hx.le.trans (le_trans (by linarith only [mul_pos he hR]) lower)) hl
    have low := peak x small
    rw [eq, norm_smul_of_nonneg ha.le] at low
    apply le_of_mul_le_mul_left _ ha
    rw [← mul_div_assoc]
    exact ((div_le_iff₀ hR).mpr amp).trans low

/-! ## Choose constants and conclude -/

/-- Pointwise uniform bubble concentration. -/
public theorem bubbles (ν B : ℝ) (hν : 0 < ν) (hB : 0 < B) :
    ∃ ε > (0 : ℝ), ∀ s : Sample ν B, ∀ t ∈ Ico 0 s.T,
      ∀ R ∈ Ioc (0 : ℝ) 1, √(s.T - t) ≤ ε * R →
        ∃ y, dist y s.z ∈ Icc (2 * ε * R) (R / 2) ∧
          ∀ x ∈ Metric.ball y (ε * R), ε / R ≤ ‖s.vel t x‖ := by
  obtain ⟨r₀, hr₀, c, hc, L, hL, get⟩ := bubble (M := cost ν B) (by unfold cost; positivity)
  -- r = D*R; choose D so that we can normalize and the center of the bubble
  -- (extracted in normalized coordinates) lands within distance R/2.
  obtain ⟨D, hD, h1, h2, h3, h4⟩ :
      ∃ D > (0 : ℝ), D ≤ 1 ∧ D ≤ r₀ ∧ D ≤ √(B⁻¹) / 2 ∧ D ≤ (1 / 2) / (√ν * L) :=
    ⟨min 1 (min r₀ (min (√(B⁻¹) / 2) ((1 / 2) / (√ν * L)))), by positivity, by simp⟩
  obtain ⟨ε, he, hgap, hrad, hamp⟩ :
      ∃ ε > (0 : ℝ), ε ≤ D ∧ ε ≤ (D * √ν * c) / 2 ∧ ε ≤ c / (D / √ν) :=
    ⟨min D (min ((D * √ν * c) / 2) (c / (D / √ν))), by positivity, by simp⟩
  refine ⟨ε, he, fun u t ht R hR gap => ?_⟩
  have hp := mul_pos hD hR.1
  have le : D * R ≤ D := mul_le_of_le_one_right hD.le hR.2
  obtain ⟨v, hr, eq⟩ := normalize hν hB u ht.2 ⟨hp, le.trans h1⟩ (le.trans h3)
    (gap.trans (mul_le_mul_of_nonneg_right hgap hR.1.le))
  refine denormalize v (by positivity) (by positivity) hR.1 he ?_ ?_ ?_
    (get v (hr.trans_le (le.trans h2))) eq
  · rw [mul_right_comm D R, mul_right_comm _ R]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by norm_num)).mp hrad) hR.1.le
  · have cap := (le_div_iff₀ (by positivity)).mp h4
    rw [mul_right_comm D R, mul_right_comm _ R, mul_assoc D]
    exact (mul_le_mul_of_nonneg_right cap hR.1.le).trans_eq (by ring)
  · rw [mul_div_right_comm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mp hamp) hR.1.le

end TerminalTrace.Peak

end

end OAI.MathematicalPhysics.NavierStokes
