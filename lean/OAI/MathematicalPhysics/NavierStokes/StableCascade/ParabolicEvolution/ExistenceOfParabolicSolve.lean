module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution.HeatWithMatrixDiffusion
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Existence of the parabolic solve

Iterate forced diffusion with the drift lagged. This Picard iteration
contracts at each grade with a suitable exponential weight in time,
so we get a limit at every grade.
-/

open OAI.Analysis AsymptoticField.ValuationHistory
open Calculus.RightDerivative NormEstimates
open VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ParabolicEvolution

open Set Filter Real
open scoped Topology FastNormed FastVector FastSheet

variable {a b σ : ℝ} {k : ℕ} {w : Wire} {f u : ℝ → Sheet}

section

/-! ### Linear forced diffusion

We solve using primitives in the backward time, then recover strong
right derivatives by comparison to lines. This approach is convenient
here since estimates and stability will also use test paths of this
form; time dependence need not be continuous.
-/

variable {F g d : ℝ → Sheet}

/-- The Duhamel equation for forced diffusion (source `F`).
Written differentially in backward time. -/
def Mild (a b : ℝ) (w : Wire) (f F : ℝ → Sheet) : Prop :=
  ∀ t ∈ Icc a b, Moves a t (fun s => U w s t (f s)) (fun s => U w s t (F s))

lemma mild_exists (h : Elliptic a b w σ) (hc : Calm a b F) (z : Sheet) :
    ∃ f, f a = z ∧ Mild a b w f F := by
  have ht t (ht : t ∈ Icc a b) :=
    ((hc.mono (Icc_subset_Icc_right ht.2)).propagate (h.first ht)).primitive ht.1 (U w a t z)
  -- For each t get path `g t` to time t. They are compatible via U by uniqueness.
  choose! g hg ga using ht
  refine ⟨fun t => g t t, (ga _ ⟨le_rfl, h.span.le⟩).trans (U_self ..), fun t ht => ?_⟩
  refine (hg t ht).congr (fun s hs => ?_) (fun _ _ => rfl)
  have hst : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  have hs' := (hg s hst).map (contract_U w s t).bounded
  refine (Moves.vel hs' ?_).unique ((hg t ht).mono (Icc_subset_Icc_right hs.2)) ?_
    (show s ∈ Icc a s from ⟨hs.1, le_rfl⟩)
  · exact fun u hu => (((h.first ht).last ⟨hu.1, hu.2.le.trans hs.2⟩).chain ⟨hu.2.le, hs.2⟩ _).symm
  · rw [ga s hst, ga t ht, (h.first ht).chain hs]

namespace Mild

lemma mono (m : Mild a b w f F) {s t} (hs : a ≤ s) (ht : t ≤ b) :
    Mild s t w f F :=
  fun u hu => (m u ⟨hs.trans hu.1, hu.2.trans ht⟩).mono (Icc_subset_Icc_left hs)

lemma closed (m : Mild a b w f F) (hz : Sol (f a))
    (hf : ∀ s ∈ Ico a b, Sol (F s)) {t} (ht : t ∈ Icc a b) : Sol (f t) := by
  rw [← U_self w t (f t)]
  exact (m t ht).closed (hz.diffused _)
    (fun s hs => (hf s ⟨hs.1, hs.2.trans_le ht.2⟩).diffused _) ⟨ht.1, le_rfl⟩

/-- If starting together, estimate final gap to a test trajectory `g` with
given residual bound, by the backward equations. -/
lemma compare (m : Mild a b w f F) (h : Elliptic a b w σ)
    (mg : Moves a b g d) (ga : f a = g a) {C}
    (he : ∀ s ∈ Ico a b, mass k (K (G w s) (g s) + F s - d s) ≤ C) :
    mass k (f b - g b) ≤ C * (b - a) := by
  have hm := (m b ⟨h.span.le, le_rfl⟩).sub (mg.propagate h)
  have e := hm.linear (k := k) (C := C) h.span.le (fun s hs => by
    rw [← map_sub, sub_sub_eq_add_sub, add_comm]
    exact (contract_U _ _ _ k _).trans (he s hs))
  simpa only [U_self, ga, sub_self, sub_zero] using e

lemma bounded (m : Mild a b w f F) (h : Elliptic a b w σ) (hc : Calm a b F) (k) :
    ∃ C, ∀ t ∈ Icc a b, mass k (f t) ≤ C := by
  obtain ⟨C, e⟩ := (hc k).bound
  refine ⟨mass k (f a) + C, fun t ht => ?_⟩
  have l := (m t ht).bound ht.1 (lineR C _) (fun s hs => (contract_U w s t k _).trans
    (e s ⟨hs.1, hs.2.le.trans ht.2⟩))
  rw [U_self, ← sub_smul, smul_eq_mul] at l
  exact l.trans (add_le_add (contract_U _ _ _ k _) (mul_le_of_le_one_left
    ((mass_nonneg ..).trans (e t ht)) (h.first ht).span.length))

lemma lipschitz (m : Mild a b w f F) (h : Elliptic a b w σ) (hc : Calm a b F) (k) :
    ∃ C, ∀ s t, a ≤ s → s ≤ t → t ≤ b → mass k (f t - f s) ≤ C * (t - s) := by
  obtain ⟨C, e⟩ := (hc k).bound
  -- Use a frozen field as the test trajectory on [s,t].
  obtain ⟨B, e'⟩ := m.bounded h hc (k + 2)
  refine ⟨C + kFee k * ‖w.2‖ * B, fun s t hs hst ht => (m.mono hs ht).compare
    (h.shorter hs hst ht) (.const (f s)) rfl fun u hu => ?_⟩
  rw [sub_zero, add_comm]
  refine mass_add (e _ ⟨hs.trans hu.1, hu.2.le.trans ht⟩)
    ((mass_K ..).trans ?_)
  have p : 0 ≤ kFee k := by unfold kFee; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_G_le ..) p)
    (e' s ⟨hs, hst.trans ht⟩) (mass_nonneg ..) (mul_nonneg p (norm_nonneg _))

lemma steady (m : Mild a b w f F) (h : Elliptic a b w σ) (hc : Calm a b F) :
    Steady a b f := by
  intro k
  obtain ⟨C, e⟩ := m.lipschitz h hc k
  refine LipschitzOnWith.continuousOn (.of_dist_le' (K := C) fun s hs t ht => ?_)
  wlog hts : t ≤ s generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t ht s hs (le_of_not_ge hts)
  rw [dist_eq_norm, ← map_sub, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
  exact e _ _ ht.1 hts hs.2

lemma moves (m : Mild a b w f F) (h : Elliptic a b w σ) (hc : Calm a b F) :
    Moves a b f (fun s => K (G w s) (f s) + F s) := by
  intro k
  refine .of_right (m.steady h hc k) fun s hs => ?_
  -- Compare with line of candidate derivative v.
  let v := K (G w s) (f s) + F s
  let g := fun t => f s + (t - s) • v
  have gs : f s = g s := by simp [g]
  have mg : Moves a b g (fun _ => v) :=
    ((Moves.const (f s)).add ((moves_line v a b).sub (.const (s • v)))).congr
      (fun _ _ => by simp only [g, sub_smul]) (fun _ _ => by simp)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  -- The RHS along that line is right continuous here, so residual stays small.
  have q := ((mg.steady.calm.diffuse (stage_G w)).add hc) k
  have hr := ((q.right s (Ico_subset_Icc_self hs)).mono (s := Icc s b)
    (fun _ ht => ⟨⟨hs.1.trans ht.1, ht.2⟩, ht.1⟩)).tendsto
  rw [nhdsWithin_Icc_eq_nhdsGE hs.2] at hr
  simp only [← gs] at hr
  obtain ⟨p, hp, e⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hr (Metric.ball_mem_nhds _ he))
  filter_upwards [Ico_mem_nhdsGE hs.2, Ico_mem_nhdsGE (show s < p from hp)] with t ht htp
  change ‖pr k (f t) - pr k (f s) - (t - s) • pr k v‖ ≤ ε * ‖t - s‖
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1), ← map_smul, ← map_sub,
    ← map_sub, sub_sub]
  refine (m.mono hs.1 ht.2.le).compare (h.shorter hs.1 ht.1 ht.2.le)
    (mg.mono (Icc_subset_Icc hs.1 ht.2.le)) gs fun u hu => ?_
  have h' : dist (pr k (K (G w u) (g u) + F u)) (pr k v) < ε := e ⟨hu.1, hu.2.trans htp.2⟩
  rw [dist_eq_norm, ← map_sub] at h'
  exact h'.le

end Mild

end

/-! ### Square-root barriers

For `halve`, exponential weight in time makes the troublesome backward
derivative bound (which costs inverse square root) decay exponentially
going into the past. Pay an inverse-square bound in one plus L times root,
getting a barrier of oscillation order 1/L instead of constant order.

The simpler unweighted estimate, `Moves.quick`, is for the sharp analysis.
-/

lemma Moves.root (hm : Moves a b f u) (ab : a ≤ b) {L C : ℝ} (hl : 0 ≤ L)
    (hu : ∀ t ∈ Ico a b, mass k (u t) ≤ C / (1 + L * √(b - t))^2 / √(b - t)) :
    mass k (f b) ≤ mass k (f a) + 2 * C * (√(b - a) / (1 + L * √(b - a))) := by
  have h : HasDerivR (fun t => (-2 * C * √(b - t)) / (1 + L * √(b - t)))
      (fun t => C / (1 + L * √(b - t))^2 / √(b - t)) (Icc a b) := by
    refine .of_right ?_ fun t ht => ?_
    · fun_prop (disch := intros; positivity)
    · have d := ((hasDerivAt_id' t).const_sub b).sqrt (sub_pos.mpr ht.2).ne'
      convert ((d.const_mul (-2 * C)).div ((d.const_mul L).const_add 1)
        (by positivity)).hasDerivWithinAt using 1
      ring
  exact (hm.bound ab h hu).trans_eq (by rw [sub_self, sqrt_zero]; ring)

lemma Moves.quick (hm : Moves a b f u) (sp : Span a b)
    {C : ℝ} (hc : 0 ≤ C) (hu : ∀ t ∈ Ico a b, mass k (u t) ≤ C / √(b - t)) :
    mass k (f b) ≤ mass k (f a) + 2 * C := by
  refine (hm.root sp.le (L := 0) (C := C) le_rfl (by simpa using hu)).trans ?_
  simp only [zero_mul, add_zero, div_one]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr sp.length))

namespace Picard

def toll (a L t : ℝ) := exp (L^2 * (t - a))

lemma toll_nonneg (a L t) : 0 ≤ toll a L t := (exp_pos _).le
lemma toll_mono (a L) : Monotone (toll a L) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (sq_nonneg _))
lemma toll_one (L) (ab : a ≤ b) : 1 ≤ toll a L b :=
  one_le_exp_iff.mpr (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ab))

lemma toll_rate (a L) {t b} (ht : t ≤ b) :
    toll a L t * (1 + L * √(b - t))^2 ≤ toll a L b * 2 := by
  have h (x : ℝ) : (1 + x)^2 ≤ exp (x^2) * 2 := by
    linarith [add_one_le_exp (x^2), sq_nonneg (1 - x)]
  refine (mul_le_mul_of_nonneg_left (h _) (toll_nonneg ..)).trans_eq ?_
  unfold toll
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr ht), ← mul_assoc, ← exp_add]
  ring_nf

lemma halve (hm : Moves a b f u) (ab : a ≤ b) (ha : f a = 0)
    {L C : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hu : ∀ t ∈ Ico a b, mass k (u t) ≤ L / 8 * (C * toll a L t) / √(b - t)) :
    mass k (f b) ≤ C / 2 * toll a L b := by
  refine (hm.root ab (C := L / 8 * (C * (toll a L b * 2))) hl ?_).trans ?_
  · intro t ht
    refine (hu t ht).trans (div_le_div_of_nonneg_right
      ((le_div_iff₀ (by positivity)).mpr ?_) (sqrt_nonneg _))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (toll_rate _ _ ht.2.le) hc) (by positivity)
  · rw [ha, mass_zero, zero_add]
    have p := mul_nonneg (div_nonneg hc zero_le_two) (toll_nonneg a L b)
    apply le_trans _ (mul_le_of_le_one_right p
      (show L * √(b - a) / (1 + L * √(b - a)) ≤ 1 from
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)))
    exact le_of_eq (by ring)

/-! ### Graded contraction criterion

`System`: iterate some relation on steady curves; contract by half on
each grade in a weighted metric (weight can depend on grade). We need
only prescribe this for updates of a pair where the updates exist. Then

* `unique`: fixed points agree in the interval;
* `exists_pair`: there is an update that fixes its input in the interval
  (we leave freedom outside; no quotienting necessary).

Proof: compare any two chains, and get existence from the limit in all
grades of one chain.
-/

abbrev Curve := ℝ → Sheet

def Gap (a b : ℝ) (k : ℕ) (L C : ℝ) (x y : Curve) : Prop :=
  ∀ t ∈ Icc a b, mass k (x t - y t) ≤ C * toll a L t

variable {x y : Curve}

lemma Gap.nonneg {L C} (g : Gap a b k L C x y) (ab : a ≤ b) : 0 ≤ C := by
  simpa [toll] using (mass_nonneg ..).trans (g a ⟨le_rfl, ab⟩)

lemma seed (hx : Steady a b x) (hy : Steady a b y) (k L) :
    ∃ C, Gap a b k L C x y := by
  obtain ⟨C, e⟩ := (Stage.cont ((hx k).sub (hy k))).bound
  exact ⟨|C|, fun t ht => (e t ht).trans ((le_abs_self C).trans
    (le_mul_of_one_le_right (abs_nonneg _) (toll_one _ ht.1)))⟩

lemma gap_limit {z : ℕ → Curve} {C L : ℝ}
    (h : ∀ n, Gap a b k L (C / 2^n) (z n) x) :
    TendstoUniformlyOn (fun n t => pr k (z n t)) (fun t => pr k (x t)) atTop (Icc a b) := by
  have e : Tendsto (fun n : ℕ => C / 2^n * toll a L b) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop C)
        |>.mul_const (toll a L b)
  refine AsymptoticField.squeeze_uniformlyOn e fun n t ht => ?_
  rw [norm_sub_rev, ← map_sub]
  exact (h n t ht).trans (mul_le_mul_of_nonneg_left
    (toll_mono a L ht.2) ((h n).nonneg (ht.1.trans ht.2)))

structure System (a b : ℝ) (R : Curve → Curve → Prop) : Prop where
  steady {x y : Curve} : R x y → Steady a b y
  step {x : Curve} : Steady a b x → ∃ y, R x y
  gap (k : ℕ) : ∃ L, ∀ {x x' y y' C}, R x x' → R y y' →
    Gap a b k L C x y → Gap a b k L (C / 2) x' y'

namespace System

variable {R : Curve → Curve → Prop} (s : System a b R)

include s

lemma chain : ∃ z : ℕ → Curve, (∀ n, Steady a b (z n)) ∧ ∀ n, R (z n) (z (n + 1)) := by
  choose! g hg using (fun x => s.step (x := x))
  let z : ℕ → Curve := Nat.rec 0 fun _ => g
  have h n : Steady a b (z n) := Nat.rec (Moves.const 0).steady
    (fun _ ih => s.steady (hg _ ih)) n
  exact ⟨z, h, fun n => hg _ (h n)⟩

def speed (s : System a b R) (k) := (s.gap k).choose

lemma decay {z v : ℕ → Curve}
    (z0 : Steady a b (z 0)) (hz : ∀ n, R (z n) (z (n + 1)))
    (v0 : Steady a b (v 0)) (hv : ∀ n, R (v n) (v (n + 1))) (k) :
    ∃ C, ∀ n, Gap a b k (s.speed k) (C / 2^n) (z n) (v n) := by
  obtain ⟨C, e⟩ := seed z0 v0 k (s.speed k)
  refine ⟨C, fun n => ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, ← div_div]
    exact (s.gap k).choose_spec (hz n) (hv n) ih

lemma unique (hx : R x x) (hy : R y y) :
    EqOn x y (Icc a b) := by
  obtain ⟨C, e⟩ := s.decay (z := fun _ => x) (v := fun _ => y)
    (s.steady hx) (fun _ => hx) (s.steady hy) (fun _ => hy) 0
  exact fun t ht => (pr 0).injective (tendsto_nhds_unique tendsto_const_nhds
    ((gap_limit (z := fun _ => x) e).tendsto_at ht))

lemma limit {z : ℕ → Curve} (h : ∀ n, Steady a b (z n)) (hz : ∀ n, R (z n) (z (n + 1))) :
    ∃ x, ∀ k, ∃ C, ∀ n, Gap a b k (s.speed k) (C / 2^n) (z n) x := by
  choose C e using s.decay (v := fun n => z (n + 1)) (h 0) hz (h 1) (fun n => hz (n + 1))
  have step t (ht : t ∈ Icc a b) k n :
      dist (pr k (z n t)) (pr k (z (n + 1) t)) ≤ (2 * C k * toll a (s.speed k) t) / 2 / 2^n := by
    rw [dist_eq_norm, ← map_sub]
    exact (e k n t ht).trans_eq (by ring)
  choose! x hx using fun t ht => complete (fun n => z n t)
    (fun k => cauchySeq_of_le_geometric_two (step t ht k))
  refine ⟨x, fun k => ⟨2 * C k, fun n t ht => ?_⟩⟩
  have d := dist_le_of_le_geometric_two_of_tendsto (step t ht k) (hx t ht k) n
  rw [dist_eq_norm, ← map_sub] at d
  exact d.trans_eq (by ring)

lemma exists_pair : ∃ x y, Steady a b x ∧ R x y ∧ EqOn x y (Icc a b) := by
  obtain ⟨z, h, hz⟩ := s.chain
  obtain ⟨x, he⟩ := s.limit h hz
  choose C e using he
  have hx k := gap_limit (e k)
  have xs : Steady a b x := fun k => (hx k).continuousOn
    (Eventually.of_forall (fun n => h n k)).frequently
  obtain ⟨y, r⟩ := s.step xs
  have g n : Gap a b 0 (s.speed 0) (C 0 / 2 / 2^n) (z (n + 1)) y := by
    rw [div_right_comm]
    exact (s.gap 0).choose_spec (hz n) r (e 0 n)
  have lim := gap_limit (z := fun n => z (n + 1)) g
  exact ⟨x, y, xs, r, fun t ht => (pr 0).injective (tendsto_nhds_unique
    (((hx 0).tendsto_at ht).comp (tendsto_add_atTop_nat 1)) (lim.tendsto_at ht))⟩

end System

/-! ### Parabolic iteration -/

/-- Picard step: y solves forced diffusion with x in the drift term. -/
structure Lag (a b : ℝ) (w : Wire) (F : Curve) (z : Sheet) (x y : Curve) : Prop where
  start : y a = z
  moves : Moves a b y (fun t => K (G w t) (y t) + (eddy (w.1 t) (x t) + F t))

variable {F x' y' : Curve} {z : Sheet}

lemma Lag.mild (l : Lag a b w F z x y) (h : Elliptic a b w σ) :
    Mild a b w y (fun t => eddy (w.1 t) (x t) + F t) :=
  fun _ ht => ((l.moves.mono (Icc_subset_Icc_right ht.2)).propagate (h.first ht)).vel
    (fun _ _ => by rw [add_sub_cancel_left])

lemma Lag.implication (lx : Lag a b w F z x x') (ly : Lag a b w F z y y')
    (h : Elliptic a b w σ) {L C} (hl : 0 ≤ L)
    (hd : ∀ t, driftFactor k * (mass k (w.1 t) / σ) ≤ L / 8)
    (g : Gap a b k L C x y) :
    Gap a b k L (C / 2) x' y' := by
  intro t ht
  have m := ((lx.mild h) t ht).sub ((ly.mild h) t ht)
  rw [← U_self w t (x' t), ← U_self w t (y' t)]
  refine halve m ht.1 (by rw [lx.start, ly.start, sub_self]) hl (g.nonneg h.span.le) fun s hs => ?_
  rw [← map_sub, add_sub_add_right_eq_sub, ← map_sub]
  have hp := sqrt_pos.mpr (sub_pos.mpr hs.2)
  refine ((h.shorter hs.1 hs.2.le ht.2).U_bound k _).trans
    ((blur_eddy k h.pos hp _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul (hd s) (g s ⟨hs.1, hs.2.le.trans ht.2⟩) (mass_nonneg ..)
        (by positivity)) hp.le))

lemma system (h : Elliptic a b w σ) (hf : Calm a b F) (z : Sheet) :
    System a b (Lag a b w F z) where
  steady l := l.moves.steady
  step hx := by
    have hc := ((Calm.lane w.1).drift hx.calm).add hf
    obtain ⟨y, ya, m⟩ := mild_exists h hc z
    exact ⟨y, ya, m.moves h hc⟩
  gap k := by
    have hs := h.pos
    have hd := driftFactor_pos k
    refine ⟨driftFactor k * (‖w.1.atOrder k‖ / σ) * 8, fun lx ly => lx.implication ly h
      (by positivity) (fun t => ?_)⟩
    rw [mul_div_cancel_right₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((w.1.atOrder k).norm_apply_le t) hs.le) hd.le

end Picard

lemma zero_solution (h : Elliptic a b w σ)
    (hf : Moves a b f (fun t => gen t w (f t))) (ha : f a = 0) :
    EqOn f (fun _ => 0) (Icc a b) :=
  (Picard.system h (Calm.const 0) 0).unique
    ⟨ha, hf.vel (fun _ _ => by rw [add_zero, gen_eq])⟩
    ⟨rfl, (Moves.const 0).vel (fun _ _ => by simp)⟩

/-! ### Reports -/

variable {x y : Lane}

lemma Padded.sub (hx : Padded a b x) (hy : Padded a b y) : Padded a b (x - y) :=
  ⟨fun h => by rw [Breeze.sub_apply, hx.before h, hy.before h, sub_self],
   fun h => by rw [Breeze.sub_apply, Breeze.sub_apply, hx.after h, hy.after h]⟩

lemma Padded.add (hx : Padded a b x) (hy : Padded a b y) : Padded a b (x + y) :=
  ⟨fun h => by rw [Breeze.add_apply, hx.before h, hy.before h, zero_add],
   fun h => by rw [Breeze.add_apply, Breeze.add_apply, hx.after h, hy.after h]⟩

lemma Padded.smul (hx : Padded a b x) (r : ℝ) : Padded a b (r • x) :=
  ⟨fun h => by rw [Breeze.smul_apply, hx.before h, smul_zero],
   fun h => by rw [Breeze.smul_apply, Breeze.smul_apply, hx.after h]⟩

lemma Padded.all (hx : Padded a b x) (ab : a ≤ b) {p : Sheet → Prop}
    (z : p 0) (e : ∀ t ∈ Icc a b, p (x t)) (t) : p (x t) := by
  rcases lt_or_ge t a with h | h
  · rwa [hx.before h]
  rcases le_total t b with g | g
  · exact e t ⟨h, g⟩
  rw [hx.after g]; exact e b ⟨ab, le_rfl⟩

lemma Padded.zero (hx : Padded a b x) (ab : a ≤ b)
    (h : EqOn x (fun _ => 0) (Icc a b)) : x = 0 :=
  Breeze.ext (hx.all ab (p := (· = 0)) rfl (fun _ ht => h ht))

lemma Padded.bound (hx : Padded a b x) (ab : a ≤ b) {C}
    (h : ∀ t ∈ Icc a b, mass k (x t) ≤ C) : ‖x.atOrder k‖ ≤ C :=
  (Breeze.norm_le_iff _).mpr <| hx.all ab (p := fun z => mass k z ≤ C)
    (by rw [mass_zero]; exact (mass_nonneg ..).trans (h a ⟨le_rfl, ab⟩)) h

set_option backward.isDefEq.respectTransparency false in
lemma Steady.extend (hf : Steady a b f) (ab : a ≤ b) :
    ∃ x : Lane, Padded a b x ∧ EqOn x f (Icc a b) := by
  let g t := if t < a then 0 else f (projIcc a b ab t)
  have hc k : IsCad (fun t => pr k (g t)) := by
    simp only [g, apply_ite, map_zero]
    exact (.splice (.const 0) ((IsCad.projIcc ..).map (hf k).domRestrict) a)
  have d t (h : b ≤ t) : g t = f b := by simp [g, (ab.trans h).not_gt, projIcc_of_right_le _ h]
  exact ⟨Breeze.mk g hc, ⟨fun h => ite_eq_left h, fun h => (d _ h).trans (d _ le_rfl).symm⟩,
    fun t h => by simp [g, h.1.not_gt, projIcc_of_mem _ h]⟩

variable {z : Sheet}

lemma forced (h : Elliptic a b w σ) {F} (hf : Calm a b F) (hz : Sol z)
    (hc : ∀ t ∈ Ico a b, Sol (F t)) :
    ∃ x, IVP a b w z F x := by
  obtain ⟨u, y, _, l, e⟩ := (Picard.system h hf z).exists_pair
  obtain ⟨x, p, g⟩ := l.moves.steady.extend h.span.le
  refine ⟨x, p, (g ⟨le_rfl, h.span.le⟩).trans l.start,
    p.all h.span.le sol_zero (fun t ht => ?_), l.moves.congr g (fun t ht => ?_)⟩
  · rw [g ht]
    exact (l.mild h).closed (l.start.symm ▸ hz) (fun t ht => (sol_eddy ..).add (hc t ht)) ht
  · have hs := Ico_subset_Icc_self ht
    simp only [g hs, e hs, gen_eq, add_assoc]

lemma Elliptic.solve (h : Elliptic a b w σ) (hz : Sol z) :
    Solves a b w z (flow a b w z) :=
  Classical.epsilon_spec (by
    simpa only [IVP, add_zero] using forced h (.const 0) hz (fun _ _ => sol_zero))

lemma Elliptic.linearized (h : Elliptic a b w σ) (hz : Sol z) (v : Wire) {dz} (hd : Sol dz) :
    Linearized a b w z v dz (tangent a b w z v dz) :=
  Classical.epsilon_spec <| forced h ((Calm.lane _).generate v) hd
    (fun t _ => ((h.solve hz).closed t).generate v t)

variable {p dp : Sheet} {v : Wire}

/-! ### Uniqueness, linearity and causal replay -/

section

variable {F F' : ℝ → Sheet} {q dq : Sheet}

lemma IVP.unique (hx : IVP a b w p F x) (hy : IVP a b w p F y)
    (h : Elliptic a b w σ) : x = y :=
  sub_eq_zero.mp ((hx.pad.sub hy.pad).zero h.span.le
    (zero_solution h ((hx.motion.sub hy.motion).vel (by intros; simp))
      (by simp [hx.start, hy.start])))

lemma IVP.add (hx : IVP a b w p F x) (hy : IVP a b w q F' y) :
    IVP a b w (p + q) (F + F') (x + y) :=
  ⟨hx.pad.add hy.pad, by simp [hx.start, hy.start], fun t => (hx.closed t).add (hy.closed t),
    (hx.motion.add hy.motion).vel (fun _ _ => by
      rw [Breeze.add_apply, map_add]; exact add_add_add_comm ..)⟩

lemma IVP.smul (hx : IVP a b w p F x) (r : ℝ) :
    IVP a b w (r • p) (r • F) (r • x) :=
  ⟨hx.pad.smul _, by simp [hx.start], fun t => (hx.closed t).smul _,
    (hx.motion.smul r).vel (by intros; simp)⟩

namespace Elliptic

variable (h : Elliptic a b w σ) (hp : Sol p)
include h hp

lemma tangent_add (v u) (hd : Sol dp) (he : Sol dq) :
    tangent a b w p (v + u) (dp + dq) = tangent a b w p v dp + tangent a b w p u dq := by
  have g := h.linearized hp (v + u) (hd.add he)
  simp_rw [Linearized, map_add, LinearMap.add_apply] at g
  exact g.unique ((h.linearized hp v hd).add (h.linearized hp u he)) h

lemma tangent_smul (r : ℝ) (v) (hd : Sol dp) :
    tangent a b w p (r • v) (r • dp) = r • tangent a b w p v dp := by
  have g := h.linearized hp (r • v) (hd.smul r)
  simp_rw [Linearized, map_smul, LinearMap.smul_apply] at g
  exact g.unique ((h.linearized hp v hd).smul r) h

lemma vertical (hd : Sol dp) : tangent a b w p 0 dp = flow a b w dp := by
  have g := h.linearized hp 0 hd
  simp_rw [Linearized, map_zero, LinearMap.zero_apply] at g
  exact g.unique (by simp only [IVP, add_zero]; exact h.solve hd) h

lemma replay {b' σ'} (h' : Elliptic a b' v σ') {t} (ht : t ∈ Icc a b) (ht' : t ≤ b')
    (e : ∀ s ∈ Ico a t, w.1 s = v.1 s ∧ G w s = G v s) :
    flow a b w p t = flow a b' v p t := by
  have m := ((h.solve hp).motion.mono (Icc_subset_Icc_right ht.2)).sub
    ((h'.solve hp).motion.mono (Icc_subset_Icc_right ht'))
  refine sub_eq_zero.mp (zero_solution (h.first ht) (m.vel ?_)
    (by rw [(h.solve hp).start, (h'.solve hp).start, sub_self]) ⟨ht.1, le_rfl⟩)
  intro s hs
  rw [map_sub]
  simp only [gen_eq, (e s hs).1, (e s hs).2]

end Elliptic
end

end StableCascade.ParabolicEvolution

end

end OAI.MathematicalPhysics.NavierStokes
