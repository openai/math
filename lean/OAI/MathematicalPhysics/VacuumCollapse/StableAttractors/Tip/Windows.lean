module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Instances.ENat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Tip windows and trapping

Contents:
* Weights, windows and compactness
* A shadowing lemma for asymptotically contracting backwards maps
* The backward trapping core
* Setting for the asymptotic tip analysis
* Rays staying in the core: frequency and clocks
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip

set_option autoImplicit false
open scoped Accelerate

@[expose] public section

/-!
## Weights, windows and compactness

Basic tools for R1.
-/

open Set Filter Topology

/-- Weight `exp (−a t)`. -/
def w (a t : ℝ) := Real.exp (-(a*t))

section

variable (a b s t : ℝ)

theorem w_pos : 0 < w a t := Real.exp_pos _
theorem w_ne : w a t ≠ 0 := (w_pos ..).ne'
theorem log_w : Real.log (w a t) = -(a*t) := Real.log_exp _

theorem w_time_zero : w a 0 = 1 := by simp only [w, mul_zero, neg_zero, Real.exp_zero]

theorem w_add : w (a+b) t = w a t * w b t := by
  rw [w, add_mul, neg_add, Real.exp_add]; rfl

theorem w_sub : w (a-b) t = w a t / w b t := by
  rw [w, w, w, ← Real.exp_sub, sub_mul, neg_sub, neg_sub_neg]

theorem w_time_add : w a (s+t) = w a s * w a t := by
  rw [w, mul_add, neg_add, Real.exp_add]; rfl

theorem w_rpow : w a t ^ b = w (b*a) t := by
  rw [w, w, ← Real.exp_mul, neg_mul, mul_comm _ b, mul_assoc]

theorem w_pow (n : ℕ) : w a t ^ n = w (n*a) t := by
  rw [← Real.rpow_natCast, w_rpow]

theorem w_lt_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : w a t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht))

theorem tendsto_w {a : ℝ} (ha : 0 < a) : Tendsto (w a) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)

theorem contDiff_w {n : ℕ∞} : ContDiff ℝ n (w a) :=
  (contDiff_const.mul contDiff_id).neg.exp

theorem continuous_w : Continuous (w a) := (contDiff_w (n := 1) a).continuous

theorem hasDeriv_w : HasDerivAt (w a) (-a * w a t) t := by
  simpa only [w, mul_one, mul_comm _ (-a)] using! ((hasDerivAt_id' t).const_mul a).neg.exp

theorem cv_w {t : ℋ ℝ} {t₀ : ℝ} (h : Cv t t₀) : Cv (w a t) (w a t₀) :=
  h.post (continuous_w _).continuousAt

theorem cv_w_zero {a : ℝ} {t : ℋ ℝ} (h : Follows t atTop) (ha : 0 < a) :
    Cv (w a t) 0 := (tendsto_w ha).comp h

end

/-- Discrete echo times. -/
def tick (L : ℝ) (n : ℕ) : ℝ := n * L

theorem tick_zero (L : ℝ) : tick L 0 = 0 := by rw [tick, Nat.cast_zero, zero_mul]
theorem tick_add (L : ℝ) (m n : ℕ) : tick L (m+n) = tick L m + tick L n := by
  rw [tick, Nat.cast_add, add_mul]; rfl

section

variable {L : ℝ}

theorem tick_pos (hL : 0 < L) {n : ℕ} (hn : 0 < n) : 0 < tick L n :=
  mul_pos (Nat.cast_pos.mpr hn) hL

theorem tendsto_tick (hL : 0 < L) : Tendsto (tick L) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hL

theorem tick_follows (hL : 0 < L) {n : ℋ ℕ} (hn : Follows n atTop) :
    Follows (tick L n) atTop := (tendsto_tick hL).comp hn

theorem tick_split_bdd (hL : 0 < L) {τ : ℋ ℝ} (hτ : Follows τ atTop) :
    ∃ (n : ℋ ℕ) (t : ℋ ℝ), ∃ x ∈ Icc (-L) 0,
      Follows n atTop ∧ Cv t x ∧ Ev (t ∈ Icc (-L) 0) ∧
      @τ = (tick L n + t : ℋ ℝ) := by
  let n : ℋ ℕ := ⌈τ / L⌉₊
  let t : ℋ ℝ := τ - tick L n
  have ht : Ev (t ∈ Icc (-L) 0) := by
    evt [hτ.ev (eventually_ge_atTop 0)] with hp
    refine ⟨?_, sub_nonpos.mpr ((div_le_iff₀ hL).mp (Nat.le_ceil _))⟩
    have h : tick L n ≤ (τ/L + 1)*L := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hp hL.le)).le hL.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at h
    exact neg_le_sub_iff_le_add.mpr h
  obtain ⟨x, hx, hx'⟩ := exists_cv_mem isCompact_Icc ht
  refine ⟨n, t, x, hx, tendsto_nat_ceil_atTop.comp (hτ.atTop_div_const hL), hx', ht, ?_⟩
  funext i
  exact (add_sub_cancel ..).symm

/-- Any late time lies in a window with bounded offset. -/
theorem tick_split (hL : 0 < L) {τ : ℋ ℝ} (hτ : Follows τ atTop) :
    ∃ (n : ℋ ℕ) (t : ℋ ℝ) (x : ℝ),
      Follows n atTop ∧ Cv t x ∧ @τ = (tick L n + t : ℋ ℝ) := by
  obtain ⟨n, t, x, -, hn, ht, -, h⟩ := tick_split_bdd hL hτ
  exact ⟨n, t, x, hn, ht, h⟩

end

section Bounds

theorem dom_w_shift (a : ℝ) (u : ℋ ℝ) {t : ℋ ℝ} {x : ℝ} (ht : Cv t x) :
    ordinary.Dom (w a (u+t)) (w a u) := by
  simpa only [w_time_add, mul_one] using ((cv_w a ht).dom.mul_left (w a u))

theorem dom_shift_w (a : ℝ) (u : ℋ ℝ) {t : ℋ ℝ} {x : ℝ} (ht : Cv t x) :
    ordinary.Dom (w a u) (w a (u+t)) := by
  simpa only [mul_one, w_time_add] using
    ((Cv.lower_dom (cv_w a ht) (w_ne _ _)).mul_left (w a u))

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extract a uniform bound. -/
theorem bound_of_dom {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {f : α → E} {g : α → ℝ} (hg : ∀ᶠ t in l, 0 ≤ g t)
    (h : ∀ t : ℋ α, Follows t l → ordinary.Dom (f t) (g t)) :
    ∃ C > 0, ∀ᶠ t in l, ‖f t‖ ≤ C * g t := by
  obtain ⟨b, hb⟩ := uniform_of_follows
    (p := fun b t => ‖f t‖ ≤ b * |g t|)
    (fun _ _ h _ h' => le_trans h' (mul_le_mul_of_nonneg_right h (abs_nonneg _))) h
  obtain ⟨C, hC'⟩ := exists_gt (max 0 b)
  obtain ⟨hC, hbC⟩ := max_lt_iff.mp hC'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hg] with t ht ht'
  rw [abs_of_nonneg ht'] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hbC.le ht')

def Decays (a : ℝ) (f : ℝ → E) : Prop :=
  ∃ C > 0, ∀ᶠ t in atTop, ‖f t‖ ≤ C * w a t

variable {a L : ℝ} {f : ℝ → E}

theorem decays_of_dom
    (h : ∀ t : ℋ ℝ, Follows t atTop → ordinary.Dom (f t) (w a t)) :
    Decays a f :=
  bound_of_dom (Eventually.of_forall fun _ => (w_pos ..).le) h

theorem decays_of_windows (hL : 0 < L)
    (h : ∀ (n : ℋ ℕ) (t : ℋ ℝ) (x : ℝ), Follows n atTop → Cv t x →
      ordinary.Dom (f (tick L n + t)) (w a (tick L n))) :
    Decays a f := by
  refine decays_of_dom fun τ hτ => ?_
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split hL hτ
  exact (h n t x hn ht).trans (dom_shift_w _ _ ht)

theorem Decays.dom (h : Decays a f) {t : ℋ ℝ} (ht : Follows t atTop) :
    ordinary.Dom (f t) (w a t) := by
  obtain ⟨C, -, hC⟩ := h
  refine ⟨C, ?_⟩
  evt [ht.ev hC] with h
  rwa [abs_of_pos (w_pos ..)]

theorem Decays.shift (h : Decays a f)
    {u t : ℋ ℝ} {x : ℝ} (hu : Follows u atTop) (ht : Cv t x) :
    ordinary.Dom (f (u+t)) (w a u) :=
  (h.dom (hu.atTop_add ht)).trans (dom_w_shift _ _ ht)

theorem Decays.limit (h : Decays a f) (ha : 0 < a) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_follows fun _ ht => (h.dom ht).cv_zero (cv_w_zero ht ha)

end Bounds

section Near

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Two hyper points near the same limit, with error dominated by the
scale `s`. -/
structure Near (s : ℋ ℝ) (x y : ℋ E) (a : E) : Prop where
  left : Cv x a
  right : Cv y a
  err : ordinary.Dom (x - y) s

namespace Near

variable {s : ℋ ℝ} {x y : ℋ E} {a : E}

theorem of_err (hs : Cv s 0) (hy : Cv y a) (he : ordinary.Dom (x-y) s) :
    Near s x y a := by
  refine ⟨?_, hy, he⟩
  simpa only [sub_add_cancel, zero_add] using (he.cv_zero hs).add hy

theorem same (h : Cv x a) : Near s x x a :=
  ⟨h, h, by simpa only [sub_self] using (Gauge.Dom.zero (G := ordinary) (E := E) (a := s))⟩

theorem congr (h : Near s x y a) {u v : ℋ E}
    (hu : Ev (x = u)) (hv : Ev (y = v)) :
    Near s u v a := by
  refine ⟨h.left.congr_ev hu, h.right.congr_ev hv, h.err.congr ?_⟩
  evt [hu, hv]
  rw [hu, hv]

theorem prod (h : Near s x y a) {u v : ℋ F} {b : F} (h' : Near s u v b) :
    Near s (x, u) (y, v) (a, b) :=
  ⟨h.left.prodMk_nhds h'.left, h.right.prodMk_nhds h'.right,
    Gauge.Dom.of_norm (h.err.norm.max h'.err.norm)⟩

/-- Transport along locally uniformly Lipschitz operations. -/
theorem lip (h : Near s x y a) {u v : ℋ F} {b : F} {C : ℝ}
    (hu : Cv u b) (hv : Cv v b)
    (hC : Ev (‖u-v‖ ≤ C * ‖x-y‖)) : Near s u v b := by
  refine ⟨hu, hv, (Gauge.Dom.of_const (C := C) ?_).trans h.err.norm⟩
  simpa only [abs_norm] using hC

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : Near s x y a) {f : E → F} (hf : ContDiffAt ℝ 1 f a) :
    Near s (f x) (f y) (f a) := by
  obtain ⟨K, T, hT, hK⟩ := hf.exists_lipschitzOnWith
  refine h.lip (C := K) (h.left.post hf.continuousAt) (h.right.post hf.continuousAt) ?_
  evt [h.left.ev hT, h.right.ev hT] with hx hy
  exact hK.norm_sub_le hx hy

end Near
end Near

section Tails

variable {f v : ℝ → ℝ} {a C b : ℝ}

/-- One-sided exponential tail estimate via a barrier. -/
theorem barrier (ha : 0 < a) (hf : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hv : ∀ᶠ t in atTop, v t ≤ C * w a t) :
    ∀ᶠ t in atTop, ∀ u ≥ t,
      f u + (C/a) * w a u ≤ f t + (C/a) * w a t := by
  let g t := f t + (C/a) * w a t
  let g' t := v t - C * w a t
  have hd : ∀ᶠ t in atTop, HasDerivAt g (g' t) t := by
    filter_upwards [hf] with t ht
    have h : g' t = v t + C/a * (-a * w a t) := by
      rw [← mul_assoc, mul_neg, div_mul_cancel₀ _ ha.ne', neg_mul, ← sub_eq_add_neg]
    rw [h]
    exact ht.add ((hasDeriv_w ..).const_mul _)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hd.and hv)
  have hm : AntitoneOn g (Ici T) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici T)
    (fun _ ht => (hT _ ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hT _ (interior_subset ht)).1.hasDerivWithinAt)
    (fun _ ht => sub_nonpos.mpr (hT _ (interior_subset ht)).2)
  filter_upwards [eventually_ge_atTop T] with t ht
  intro u hu
  exact hm ht (ht.trans hu) hu

private theorem barrier' (ha : 0 < a) (hf : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hC : 0 < C) (hv : ∀ᶠ t in atTop, v t ≤ C * w a t) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f u - f t ≤ (C/a) * w a t := by
  filter_upwards [barrier ha hf hv] with t ht
  intro u hu
  exact sub_le_iff_le_add'.mpr
    ((le_add_of_nonneg_right (mul_pos (div_pos hC ha) (w_pos ..)).le).trans (ht u hu))

theorem lower_tail (ha : 0 < a) (hf : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hb : Tendsto f atTop (𝓝 b)) (hv : ∀ᶠ t in atTop, C * w a t ≤ v t) :
    ∀ᶠ t in atTop, (C/a) * w a t ≤ b - f t := by
  have h : ∀ᶠ t in atTop, -v t ≤ -C * w a t := by
    simpa only [neg_mul, neg_le_neg_iff] using hv
  filter_upwards [barrier ha (hf.mono fun _ ht => ht.neg) h] with t ht
  have h' := le_of_tendsto
    (hb.neg.add ((tendsto_w ha).const_mul (-C/a))) ((eventually_ge_atTop t).mono ht)
  rw [Pi.neg_apply, mul_zero, add_zero, neg_div, neg_mul, ← neg_add, neg_le_neg_iff] at h'
  exact le_sub_iff_add_le'.mpr h'

theorem tail (ha : 0 < a) (hf : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hv : Decays a v) :
    ∃ b, Tendsto f atTop (𝓝 b) ∧ Decays a (fun t => b - f t) := by
  obtain ⟨C, hC, hv⟩ := hv
  have hdist : ∀ᶠ t in atTop, ∀ u ≥ t, dist (f u) (f t) ≤ (C/a) * w a t := by
    filter_upwards [
      barrier' ha hf hC (hv.mono fun _ ht => (le_abs_self _).trans ht),
      barrier' ha (hf.mono fun _ ht => ht.neg) hC
        (hv.mono fun _ ht => (neg_le_abs _).trans ht)] with t h₁ h₂
    intro u hu
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨h₁ u hu, by simpa only [Pi.neg_apply, neg_sub_neg] using h₂ u hu⟩
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨t, ht, h⟩ := (hdist.and (((tendsto_w ha).const_mul (C/a)).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using hε)))).exists
    exact ⟨t, fun u hu => (ht u hu).trans_lt h⟩
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, hb, C/a, div_pos hC ha, ?_⟩
  filter_upwards [hdist] with t ht
  rw [← dist_eq_norm]
  exact le_of_tendsto (hb.dist tendsto_const_nhds) ((eventually_ge_atTop t).mono ht)

theorem tail_decay (ha : 0 < a) (hf : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hb : Tendsto f atTop (𝓝 b)) (hv : Decays a v) :
    Decays a (fun t => b - f t) := by
  obtain ⟨b', hb', hd⟩ := tail ha hf hv
  rwa [tendsto_nhds_unique hb hb']

end Tails

/-- Backwards increase on a fixed step implies eventual boundedness.
It suffices to test the step for unbounded values. -/
theorem bound_of_step {f : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hf : ∀ᶠ t in atTop, ContinuousAt f t)
    (h : ∀ t : ℋ ℝ, Follows t atTop → Follows (f t) atTop → Ev (f t < f (t-D))) :
    ∃ C, ∀ᶠ t in atTop, f t ≤ C := by
  have : ∀ᶠ z : ℝ × ℝ in atTop ×ˢ atTop, z.1 ≤ f z.2 → f z.2 < f (z.2-D) := by
    refine eventually_of_follows fun z hz => Ev.imp_iff.mpr fun he => ?_
    exact h _ hz.snd (tendsto_atTop_mono' _ he hz.fst)
  obtain ⟨b, hb⟩ := this.curry.exists
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.and hb)
  have hc (x : ℝ) : ContinuousOn f (Icc T x) :=
    fun _ ht => (hT _ ht.1).1.continuousWithinAt
  obtain ⟨c, hc'⟩ := isCompact_Icc.bddAbove_image (hc (T+D))
  refine ⟨max b c, ?_⟩
  filter_upwards [eventually_ge_atTop T] with x hx
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) (hc x)
  refine (hm (right_mem_Icc.mpr hx)).trans ?_
  rcases le_total t (T+D) with he | he
  · exact (hc' ⟨_, ⟨ht.1, he⟩, rfl⟩).trans (le_max_right ..)
  · refine le_max_of_le_left (le_of_not_ge fun he' => ?_)
    exact ((hT _ ht.1).2 he').not_ge
      (hm ⟨le_sub_iff_add_le.mpr he, (sub_le_self _ hD.le).trans ht.2⟩)

end

/-!
## A shadowing lemma for asymptotically contracting backwards maps

For V R1.4. We want a sequence solving the backwards recurrence

    W j = T (N+d*j) (a, W (j+1)),

where `N, d` are naturals and `a` a real parameter. We also want
smooth dependence on `a`. We suppose `T n` tends in C¹ to a map
which at a=1 is a linear contraction.

We solve this by the implicit function theorem near N=∞, a=1
with sequence space C(ℕ∞, E).
-/

section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ∞ → ℝ × E → E}

namespace Shadow

/-- Prepare inputs: parameter and next value. -/
def input : ℝ × C(ℕ∞, E) →L[ℝ] C(ℕ∞, ℝ × E) where
  toFun z := ⟨fun j => (z.1, z.2 (j+1)), continuous_const.prodMk
    (z.2.continuous.comp (continuous_id.add continuous_const))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.prodMk (continuous_fst.snd.eval (continuous_snd.add continuous_const)))

/-- Set up the recurrence RHS on sequence space. -/
theorem rhs (hT : Joint 1 T ⊤ (1, 0)) (d : ℕ) :
    ∃ F : ℕ∞ → ℝ × C(ℕ∞, E) → C(ℕ∞, E), Joint 1 F ⊤ (1, 0) ∧
      ∀ᶠ z in 𝓝 ((⊤ : ℕ∞), (1 : ℝ), (0 : C(ℕ∞, E))), ∀ j : ℕ∞,
        F z.1 z.2 j = T (z.1 + d*j) (z.2.1, z.2.2 (j+1)) := by
  let Z := input (E := E) (1, 0)
  let i (n : ℕ∞ × ℕ∞) := n.1 + d*n.2
  have h (j : ℕ∞) : Joint 1 (fun n => T (i n)) (⊤, j) (Z j) := by
    refine Joint.param' ?_ (continuous_fst.add (continuous_const.mul continuous_snd))
    change Joint 1 T (⊤+_) (1, 0)
    rwa [top_add]
  obtain ⟨g, hg, he⟩ := joint_superposition h
  refine ⟨_, hg.comp (joint_const_param (input (E := E)).contDiff.contDiffAt), ?_⟩
  exact ((continuous_fst.prodMk
    (input.continuous.comp continuous_snd)).tendsto
      ((⊤ : ℕ∞), (1 : ℝ), (0 : C(ℕ∞, E)))).eventually he

variable {c : ℝ}

/-- IFT for a fixed point near a contraction. -/
theorem fixedPoint [CompleteSpace E] {F : ℕ∞ → ℝ × E → E}
    (hF : Joint 1 F ⊤ (1, 0)) (hc : c ∈ Ico 0 1)
    (h : ∀ᶠ u in 𝓝 0, ‖F ⊤ (1, u)‖ ≤ c * ‖u‖) :
    ∃ U : ℕ∞ → ℝ → E, U ⊤ 1 = 0 ∧ Joint 1 U ⊤ 1 ∧
      ∀ᶠ z : ℕ∞ × ℝ in 𝓝 (⊤, 1), U z.1 z.2 = F z.1 (z.2, U z.1 z.2) := by
  have h0 : F ⊤ (1, 0) = 0 := by simpa using h.self_of_nhds
  let f (u : E) := F ⊤ (1, u)
  have hf : ContDiffAt ℝ 1 f 0 :=
    hF.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hn : ‖fderiv ℝ f 0‖ < 1 := by
    refine lt_of_le_of_lt (norm_fderiv_le_of_lip' ℝ hc.1 ?_) hc.2
    simpa only [f, h0, sub_zero] using h
  have hi : (fderiv ℝ (fun u => id u - f u) 0).IsInvertible := by
    rw [fderiv_fun_sub differentiableAt_id (hf.differentiableAt one_ne_zero), fderiv_id]
    exact ⟨.ofUnit (Units.oneSub _ hn), rfl⟩
  obtain ⟨U, h0', hU, he, -⟩ :=
    (joint_id.snd.sub hF).implicit le_rfl (sub_eq_zero.mpr h0.symm) hi
  exact ⟨U, h0', hU, he.mono fun _ hz => sub_eq_zero.mp hz⟩

end Shadow

/-- Shadowing by solution of a backwards recurrence. -/
public theorem shadow [CompleteSpace E] (hT : Joint 1 T ⊤ (1, 0))
    {c : ℝ} (hc : c ∈ Ico 0 1) (hn : ∀ u, ‖T ⊤ (1, u)‖ ≤ c * ‖u‖)
    (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ W : ℝ → ℕ → E,
      ContDiffAt ℝ 1 (fun a => W a 0) 1 ∧
      ∀ᶠ a in 𝓝 1, ∀ j : ℕ, ‖W a j‖ ≤ 1 ∧ W a j = T ↑(N+d*j) (a, W a (j+1)) := by
  obtain ⟨F, hF, hFe⟩ := Shadow.rhs hT d
  have hFn : ∀ᶠ u in 𝓝 0, ‖F ⊤ (1, u)‖ ≤ c * ‖u‖ := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually hFe] with u hu
    refine ((F ⊤ (1, u)).norm_le (mul_nonneg hc.1 (norm_nonneg _))).mpr fun j => ?_
    simp only [id] at hu
    rw [hu, top_add]
    exact (hn _).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) hc.1)
  obtain ⟨U, h0, hU, hUe⟩ := Shadow.fixedPoint hF hc hFn
  have hUc : Tendsto (Function.uncurry U) (𝓝 (⊤, 1)) (𝓝 0) := h0 ▸ hU.continuousAt
  have hTends : Tendsto (fun z => (z.1, z.2, U z.1 z.2)) (𝓝 (⊤, 1)) (𝓝 (⊤, 1, 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds hUc)
  have he := (hU.eventually (by decide)).and (hUe.and
    ((hTends.eventually hFe).and (hUc.eventually (Metric.closedBall_mem_nhds _ zero_lt_one))))
  rw [nhds_prod_eq] at he
  filter_upwards [ENat.tendsto_natCast_nhds_top.eventually he.curry] with N hN
  refine ⟨fun a j => U N a j,
    (ContinuousMap.evalCLM ℝ (M := E) (↑(0 : ℕ) : ℕ∞)).contDiff.contDiffAt.comp _
      hN.self_of_nhds.1.contDiffAt, ?_⟩
  filter_upwards [hN] with a ha
  obtain ⟨-, heU, heF, hb⟩ := ha
  intro j
  refine ⟨((U N a).norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp hb), ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (congrArg (fun x : C(ℕ∞, E) => x j) heU).trans (heF j)

@[expose] public section

/-! Additional tools for sequences of local `C^k` maps. -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Type*} [TopologicalSpace P] {k : ℕ∞}
    {f : P → E → F} {p : P} {a : E}
    {q : ℋ P} {x y : ℋ E} {s : ℋ ℝ}

theorem cv_joint (hf : Joint k f p a) (hq : Cv q p) (hx : Cv x a) :
    Cv (f q x) (f p a) :=
  Cv.post (hq.prodMk_nhds hx) hf.continuousAt

theorem Near.joint (h : Near s x y a)
    (hf : Joint 1 f p a) (hq : Cv q p) :
    Near s (f q x) (f q y) (f p a) := by
  obtain ⟨C, hC⟩ := exists_gt ‖fderiv ℝ (f p) a‖
  refine h.lip (cv_joint hf hq h.left) (cv_joint hf hq h.right) (C := C) ?_
  obtain ⟨-, hd, hj⟩ := (joint_succ_iff (k := 0)).mp hf
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hd.and
    (hj.continuousAt.norm.eventually (ge_mem_nhds hC)))
  obtain ⟨r, hr, hV⟩ := Metric.mem_nhds_iff.mp hV
  have hr' := Metric.ball_mem_nhds a hr
  evt [hq.ev hU, h.left.ev hr', h.right.ev hr'] with hq hx hy
  exact (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hUV (a := (q, z)) ⟨hq, hV hz⟩).1)
    (fun z hz => (hUV (a := (q, z)) ⟨hq, hV hz⟩).2) hy hx

theorem eventually_enat {p : ℕ∞ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, p n) (h' : p ⊤) : ∀ᶠ n in 𝓝 ⊤, p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [le_mem_nhds (ENat.natCast_lt_top N)] with n hn
  induction n with
  | top => exact h'
  | coe n => exact hN n (ENat.natCast_le_natCast.mp hn)

theorem continuous_enat {g : ℕ∞ → P}
    (h : Tendsto (fun n : ℕ => g n) atTop (𝓝 (g ⊤))) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro n
  induction n with
  | top =>
    exact fun _ hs => eventually_enat (h.eventually hs) (mem_of_mem_nhds hs)
  | coe n =>
    exact fun s hs => (ENat.mem_nhds_natCast_iff n).mpr (show g n ∈ s from mem_of_mem_nhds hs)

theorem cv_enat {n : ℋ ℕ} (hn : Follows n atTop) : Cv (↑n : ℋ ℕ∞) ⊤ :=
  ENat.tendsto_natCast_nhds_top.comp hn

/-- Weight sequence with zero limit value. -/
def step (η L : ℝ) (n : ℕ∞) := match n with
  | ⊤ => 0
  | (j : ℕ) => w η (tick L j)

theorem step_cont {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    Continuous (step η L) :=
  continuous_enat ((tendsto_w hη).comp (tendsto_tick hL))

end
end

@[expose] public section

/-!
## The backward trapping core

V R1. Rays with constant nonnegative mass squared in the region
r≤.45 can be continued backwards in that region. For finite-time
continuation we use compactness after normalization.
-/

section

open Set Filter Topology

open Ray hiding tick
open Cyl (GField SwitchTime ball tube rad)

abbrev State := Phase 3
/-- Constant **squared** mass. -/
abbrev mass (m : ℝ) : X 4 → ℝ := fun _ => m

/-- Spatially in the core. -/
def Core (z : State) := z.1 ∈ ball 0.45

/-- Core is temporal and the boundary outflow during times in `I`. -/
structure Trap (g : GField) (I : Set ℝ) : Prop where
  temp {t : ℝ} {x : X 3} (ht : t ∈ I) (hx : x ∈ ball 0.45) :
    TemporalAt 2 g (X.cons t x)
  sw {t : ℝ} {x : X 3} (ht : t ∈ I) (hx : len x = 0.45) :
    SwitchTime g .inner (X.cons t x)

variable {g : GField} {I : Set ℝ} {a m s t : ℝ} {z : State}

theorem event_core : event t z ∈ tube 0.45 ↔ Core z :=
  Cyl.tube_mem_cons

theorem event_time (t : ℝ) (z : State) : event t z 0 = t :=
  X.cons_zero ..

theorem freq_nonneg (z : State) : 0 ≤ freq z := len_nonneg _

theorem continuous_freq : Continuous (freq (n := 3)) := continuous_len.comp continuous_snd

theorem Core.dil (hz : Core z) (a : ℝ) : Core (dil a z) := hz

theorem Trap.temporal (h : Trap g I) (ht : t ∈ I) (hz : Core z) :
    TemporalAt 2 g (event t z) :=
  h.temp ht hz

theorem Trap.good (h : Trap g I) (ht : t ∈ I) (hz : Core z)
    (hm : 0 ≤ m) (hp : 0 < m ∨ 0 < freq z) : Ray.Good g (mass m) t z := by
  rcases hm.eq_or_lt with rfl | hm
  · exact good_null.mpr ⟨h.temporal ht hz, freq_pos.mp (hp.resolve_left (lt_irrefl _))⟩
  · exact ⟨h.temporal ht hz, contDiffAt_const,
      radicand_pos (h.temporal ht hz).temporal hm _⟩

theorem cv_state {y : ℋ State} (hy : Ev (Core y)) {C : ℝ} (hC : Ev (freq y ≤ C)) :
    ∃ z : State, Core z ∧ Cv y z := by
  obtain ⟨z, hz, h⟩ := exists_cv_mem
    ((Cyl.ball_compact 0.45).prod (Cyl.ball_compact C)) (x := y) (hy.and hC)
  exact ⟨z, hz.1, h⟩

private theorem cv_dir {y : ℋ State} (hy : Ev (Core y)) (hp : Ev (0 < freq y)) :
    ∃ z, Core z ∧ freq z = 1 ∧ Cv (dir y) z := by
  have hd : Ev (freq (dir y) = 1) := hp.mono fun hp => freq_dir (freq_pos.mp hp)
  obtain ⟨z, hz, hcv⟩ := cv_state (y := dir y) hy (hd.mono (·.le))
  exact ⟨z, hz, tendsto_nhds_unique
    ((hcv.post continuous_freq.continuousAt).congr_ev hd) cv_const, hcv⟩

theorem undil (ha : 0 < a) (z : State) : dil a⁻¹ (dil a z) = z := by
  rw [← dil_mul, inv_mul_cancel₀ ha.ne', dil_one]

theorem flows_unscale (ha : 0 < a)
    (h : Flows g (mass (a^2*m)) s t (dil a z)) : Flows g (mass m) s t z := by
  have h' : Flows g (mass (a⁻¹ ^ 2 * (a^2*m))) s t (dil a⁻¹ (dil a z)) :=
    h.dil_mass (inv_pos.mpr ha)
  rwa [undil ha, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')] at h'

section Extension

variable {u : ℋ ℝ} {y : ℋ State}

private theorem short_adjusted (hu : Cv u t) (hy : Cv y z)
    {m' : ℋ ℝ} (hm : Cv m' m) (hg : Ray.Good g (mass m) t z) :
    Ev (Flows g (mass m') u t y) := by
  refine (hm.prodMk_nhds (hu.prodMk_nhds (cv_const.prodMk_nhds hy))).eventually
    (eventually_flows (G' := fun _ => g) (μ' := mass) hg.flows ?_ ?_ ?_)
  · intro r hr
    exact joint_const_param (hg.flows.mono hr).good.metric.smooth
  · intro r hr
    exact joint_const_space (Eventually.of_forall fun _ => continuousAt_id)
  · intro r hr
    exact (continuous_snd.tendsto (m, event r (flow g (mass m) t r z))).eventually
      ((hg.flows.mono hr).good.metric.eventually_temporal.mono fun _ ht => ht.lorentz.symm)

/-- Always flows between two sufficiently close times here, uniformly in
the initial momentum. Proof: bounded timelike case direct; for large momentum
(or mass zero), normalize momentum to a direction and vary mass. -/
private theorem short (h : Trap g I) (ht : t ∈ I) (hu : Cv u t)
    (hy : Ev (Core y)) (hm : 0 ≤ m) (hg : Ev (Ray.Good g (mass m) u y)) :
    Ev (Flows g (mass m) u t y) := by
  by_cases hsmall : Ev (0 < m ∧ freq y ≤ 1)
  · obtain ⟨hm', hf⟩ := Ev.and_iff.mp hsmall
    obtain ⟨z, hz, hy'⟩ := cv_state hy hf
    exact short_adjusted hu hy' cv_const (h.good ht hz hm (.inl (Ev.const_iff.mp hm')))
  have hfy : Ev (0 < freq y ∧ (freq y)⁻¹ ^ 2 * m ∈ Icc 0 m) := by
    evt [Ev.not_iff.mpr hsmall, hg] with hn hg
    rcases hm.eq_or_lt with rfl | hm'
    · refine ⟨freq_pos.mpr (good_null.mp hg).2, ?_⟩
      rw [mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hf : 1 < freq y := lt_of_not_ge fun hh => hn ⟨hm', hh⟩
      have hp : 0 < freq y := zero_lt_one.trans hf
      exact ⟨hp, mul_nonneg (sq_nonneg _) hm,
        mul_le_of_le_one_left hm (pow_le_one₀ (inv_pos.mpr hp).le
          (inv_le_one_of_one_le₀ hf.le))⟩
  obtain ⟨hf, hm'⟩ := Ev.and_iff.mp hfy
  obtain ⟨m₀, hm₀, hcv⟩ := exists_cv_mem isCompact_Icc hm'
  obtain ⟨z, hz, hp, hcv'⟩ := cv_dir hy hf
  have hg' := h.good ht hz hm₀.1 (.inr (hp.symm ▸ one_pos))
  evt [short_adjusted hu hcv' hcv hg', hf] with hs hf
  exact flows_unscale (inv_pos.mpr hf) hs

private theorem core_left (h : Trap g I) (ht : t ∈ I)
    {Z : ℝ → State} (hz : Core (Z t)) (hm : 0 ≤ m) (hg : Ray.Good g (mass m) t (Z t))
    (hd : HasDerivAt Z (rhs g (mass m) t (Z t)) t) :
    ∀ᶠ v in 𝓝[<] t, Core (Z v) := by
  change ∀ᶠ v in 𝓝[<] t, len (Z v).1 ≤ 0.45
  change len (Z t).1 ≤ 0.45 at hz
  rcases hz.lt_or_eq with hz | hz
  · exact ((continuous_len.continuousAt.comp hd.continuousAt.fst).mono_left
      nhdsWithin_le_nhds).eventually (ge_mem_nhds hz)
  let e v := event v (Z v)
  let r v := rad (e v)
  have hr : r t = 0.45 := (Cyl.rad_cons ..).trans hz
  have hp : 0 < rad (e t) := lt_of_lt_of_eq (by norm_num) hr.symm
  let V := event 1 (rhs g (mass m) t (Z t))
  have hV : V 0 = 1 := event_time ..
  have he : HasDerivAt e V t :=
    (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk hd.fst)
  have hdr : HasDerivAt r (fderiv ℝ rad (e t) V) t :=
    ((Cyl.rad_cAt (k := 1) hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t he
  have hv : V ≠ 0 := by
    intro hv
    rw [hv, Pi.zero_apply] at hV
    exact zero_ne_one hV
  have hpos : 0 < fderiv ℝ rad (e t) V :=
    (zero_lt_one.trans_eq hV.symm).trans
      ((h.sw ht hz).speed hp hg.metric.temporal (hg.future_base hm) hv)
  filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hdr).1.eventually
    (lt_mem_nhds hpos), eventually_mem_nhdsWithin] with v hs hv
  have hdif : 0 < r t - r v := by
    rw [slope_comm, slope_def_field] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hv)).mp hs
  exact le_of_eq_of_le (Cyl.rad_cons v (Z v).1).symm ((sub_pos.mp hdif).le.trans_eq hr)

/-- Backward trapping. -/
theorem Trap.back (h : Trap g I) (hst : s ≤ t) (hst' : Icc s t ⊆ I)
    (hz : Core z) (hm : 0 ≤ m) (hg : Ray.Good g (mass m) t z) :
    Flows g (mass m) t s z ∧ Core (flow g (mass m) t s z) := by
  let Z u := flow g (mass m) t u z
  let R := {u | Flows g (mass m) t u z ∧ Core (Z u)}
  have hc : IsClosed (R ∩ Icc s t) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    obtain ⟨v, hv, hv'⟩ := exists_follows (mem_closure_iff_frequently.mp hu)
    have hui := Cv.mem_closed hv isClosed_Icc (hv'.mono fun h => h.2)
    have hy : Ev (Core (Z v)) := hv'.mono fun h => h.1.2
    have hf : Flows g (mass m) t u z := by
      refine Ev.const_iff.mp ?_
      evt [short h (hst' hui) hv hy hm (hv'.mono fun h => h.1.1.good), hv'] with hv hv'
      exact hv'.1.1.trans hv
    exact ⟨⟨hf, Cv.mem_closed (Cv.post hv hf.hasDerivAt.continuousAt.fst)
      (Cyl.ball_compact 0.45).isClosed hy⟩, hui⟩
  have ht : t ∈ R := ⟨hg.flows, by simpa only [Z, flow_self]⟩
  refine hc.Icc_subset_of_forall_exists_lt ht ?_ (left_mem_Icc.mpr hst)
  rintro u ⟨⟨hf, hz'⟩, hu⟩ a ha
  have hl : ∀ᶠ v in 𝓝[<] u, Core (Z v) :=
    core_left h (hst' (Ioc_subset_Icc_self hu)) hz' hm hf.good hf.hasDerivAt
  have ho : ∀ᶠ v in 𝓝[<] u, Flows g (mass m) t v z :=
    nhdsWithin_le_nhds (isOpen_flows.mem_nhds hf)
  obtain ⟨v, hv⟩ := ((ho.and hl).and (Ico_mem_nhdsLT ha)).exists
  exact ⟨v, hv⟩

theorem Trap.segment (h : Trap g I) (hst : s ≤ t) (hst' : Icc s t ⊆ I)
    (hz : Core z) (hp : 0 < freq z) :
    Segment g t s z (tube 0.45) := by
  have hg := h.good (hst' (right_mem_Icc.mpr hst)) hz le_rfl (.inr hp)
  refine ⟨(h.back hst hst' hz le_rfl hg).1, fun u hu => ?_⟩
  rw [uIcc_of_ge hst] at hu
  exact event_core.mpr (h.back hu.2 ((Icc_subset_Icc_left hu.1).trans hst') hz le_rfl hg).2

end Extension

/-- A solution staying in the core on a final halfline. -/
structure Stays (g : GField) (m : ℝ) (Z : ℝ → State) (T : ℝ) : Prop where
  nonneg : 0 ≤ m
  sol : Sol g (mass m) Z (Ici T)
  core {t : ℝ} (ht : T ≤ t) : Core (Z t)

namespace Stays

variable {Z : ℝ → State} {T : ℝ} (h : Stays g m Z T)
include h

theorem flows (hs : T ≤ s) (ht : T ≤ t) :
    Flows g (mass m) s t (Z s) :=
  (h.sol.mono (ordConnected_Ici.uIcc_subset hs ht)).flows

theorem flow_eq (hs : T ≤ s) (ht : T ≤ t) :
    flow g (mass m) s t (Z s) = Z t :=
  (h.sol.mono (ordConnected_Ici.uIcc_subset hs ht)).flow_eq

theorem cont : ∀ᶠ t in atTop, ContinuousAt Z t := by
  filter_upwards [eventually_gt_atTop T] with t ht
  exact h.sol.continuousOn.continuousAt (Ici_mem_nhds ht)

end Stays

/-- Construct a trapped solution from backwards steps. -/
theorem Trap.stitch (h : Trap g (Ici 0)) (hm : 0 ≤ m)
    {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) (hl : Tendsto d atTop atTop) {x : ℕ → State}
    (hx : ∀ j, Core (x j)) (hg : ∀ j, Ray.Good g (mass m) (d j) (x j))
    (hstep : ∀ j, Flows g (mass m) (d (j+1)) (d j) (x (j+1)) ∧
      flow g (mass m) (d (j+1)) (d j) (x (j+1)) = x j) :
    ∃ Z, Stays g m Z 0 ∧ ∀ j, Z (d j) = x j := by
  let z := flow g (mass m) (d 0) 0 (x 0)
  have hb j := (h.back (hd j) Icc_subset_Ici_self (hx j) hm (hg j)).1
  have he (j : ℕ) : flow g (mass m) (d j) 0 (x j) = z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← (hstep j).1.flow_change (hb (j+1)), (hstep j).2, ih]
  have ha (t : ℝ) (ht : 0 ≤ t) :
      Flows g (mass m) 0 t z ∧ Core (flow g (mass m) 0 t z) := by
    obtain ⟨j, hj⟩ := (hl.eventually (eventually_ge_atTop t)).exists
    obtain ⟨hf, hcore⟩ := h.back hj (fun _ hu => ht.trans hu.1) (hx j) hm (hg j)
    rw [← he j, (hb j).flow_change hf]
    exact ⟨(hb j).change hf, hcore⟩
  refine ⟨_, ⟨hm, sol_flow.mono (fun t ht => (ha t ht).1), fun {t} ht => (ha t ht).2⟩, ?_⟩
  intro j
  rw [← he j, (hb j).flow_symm]

end

/-!
## Setting for the asymptotic tip analysis

* `Seed`: only model data.
* `Scene`: a physical metric tracking this model.
* Windows at echo times, including a convenient interpolation of
  the metric for convergence arguments with rate.

We work with cylinder time (multiply by `c` for normalized log time),
with physical metrics including for the model. The assumptions
here will be checked from `LocalModel` and `Tracks`; this abstraction
avoids carrying extra parameters around.
-/

section

open Set Filter Topology

open Ray hiding tick
open Cyl (GField tube rad)

/-- Window metric, with scaling parameter `l`. -/
def zoom (g : GField) (h l : ℝ) : GField :=
  fun x => (l^2)⁻¹ • g (x + X.cons h 0)

/-- Window mass squared given momentum scaling parameter `r`
(window momentum is physical divided by `r`). -/
def eff (l r m : ℝ) := r⁻¹ ^ 2 * (l^2 * m)

/-- Affine speed on a time slice. -/
def pace (g : GField) (m t : ℝ) (z : State) := clock (g (event t z)) m z.2

/-- Model: physical metric `g`, marked null orbit `orb`, logarithmic-time
normalization `c`, echo period `L`, log-frequency decay bound `b` (see `Seed.OK`). -/
structure Seed where
  g : GField
  orb : Cyl.Orbit
  c : ℝ
  L : ℝ
  b : ℝ

def Seed.k (p : Seed) := p.orb.κ

structure Seed.OK (p : Seed) : Prop where
  hL : 0 < p.L
  hb : 0 < p.b
  bk : p.b < p.k
  kc : p.k < p.c / 100
  model : Trap p.g univ
  reg : ∀ x ∈ tube 0.45, CAt 3 p.g x
  echo (n : ℕ) : zoom p.g (tick p.L n) (w p.c (tick p.L n)) = p.g
  rates : Cyl.Freq p.g (tube 0.45) (-p.c) (-p.b)
  rep : Cyl.Repels p.g p.L p.c p.orb
  high : ∃ t, 0 < kretsch p.g (p.orb.x t)
  low : ∃ t, kretsch p.g (p.orb.x t) < 0

/-- Extend by a physical metric `G` asymptotic to the model with relative
scale `C` and tracking rate `η` (see `Scene.OK`). -/
structure Scene extends Seed where
  G : GField
  C : ℝ
  η : ℝ

namespace Scene

variable (s : Scene)

def scale (h : ℝ) := s.C * w s.c h

def view (n : ℕ) := zoom s.G (tick s.L n) (s.scale (tick s.L n))

/-- Divided difference to model. -/
def error (n : ℕ∞) : GField := match n with
  | ⊤ => 0
  | (j : ℕ) => (w s.η (tick s.L j))⁻¹ • (s.view j - s.g)

/-- Interpolated metric on a window. -/
def frame (n : ℕ∞) (u : ℝ) : GField := s.g + u • s.error n

structure OK : Prop extends s.toSeed.OK where
  hC : 0 < s.C
  hη : 0 < s.η
  ηc : s.η < s.c
  trap : Trap s.G (Ici 0)
  tracked : ∀ x ∈ tube 0.45, Joint 3 s.error ⊤ x

theorem error_top : s.error ⊤ = 0 := rfl
theorem error_nat (n : ℕ) :
    s.error n = (w s.η (tick s.L n))⁻¹ • (s.view n - s.g) := rfl

theorem frame_top (u : ℝ) : s.frame ⊤ u = s.g := by
  simp only [frame, error_top, smul_zero, add_zero]

theorem frame_zero (n : ℕ∞) : s.frame n 0 = s.g := by
  simp only [frame, zero_smul, add_zero]

theorem frame_view (n : ℕ) : s.frame n (w s.η (tick s.L n)) = s.view n := by
  rw [frame, error_nat, smul_inv_smul₀ (w_ne _ _), add_sub_cancel]

end Scene

section Zoom

variable {g : GField} {m h l r a b : ℝ} {z : State}

theorem event_add (a h : ℝ) (z : State) :
    event a z + X.cons h 0 = event (h+a) z := by
  rw [event, event, ← X.cons_add, add_zero, add_comm a]

theorem pace_zoom (hl : 0 < l) (hr : 0 < r) :
    pace (zoom g h l) (eff l r m) a (dil r⁻¹ z) = r/l^2 * pace g m (h+a) z := by
  rw [pace, zoom, eff]
  change clock ((l^2)⁻¹ • g (event a z + _)) _ (_ • z.2) = _
  rw [event_add, clock_dil, clock_conf, inv_mul_cancel_left₀ (pow_ne_zero _ hl.ne'),
    inv_inv, div_eq_mul_inv, mul_assoc, pace]
  all_goals positivity

theorem flow_zoom_base (hl : 0 < l) :
    flow (zoom g h l) (mass (l^2 * m)) a b =
      flow g (mass m) (h+a) (h+b) := by
  let g' x := g (x + X.cons h 0)
  let A : X 4 → ℝ := fun _ => (l^2)⁻¹
  have hm : A * mass (l^2 * m) = mass m :=
    funext fun _ => inv_mul_cancel_left₀ (pow_ne_zero _ hl.ne') m
  have he : flow (zoom g h l) (mass (l^2 * m)) = flow g' (mass m) :=
    hm ▸ flow_conf (a := A) (fun _ => inv_pos.mpr (pow_pos hl _)) g' (mass (l^2 * m))
  funext z
  have ht := flow_translate (G' := g) (d := h) (e := 0) (G := g')
    (μ' := mass m) (μ := mass m) (fun _ => rfl) (fun _ => rfl) a b z
  rw [add_comm a, add_comm b, show ((0, 0) : State) = 0 from rfl, add_zero, add_zero] at ht
  rw [ht, he]

theorem flow_zoom (hl : 0 < l) (hr : 0 < r)
    (hf : Flows g (mass m) (h+a) (h+b) z) :
    flow (zoom g h l) (mass (eff l r m)) a b (dil r⁻¹ z) =
      dil r⁻¹ (flow g (mass m) (h+a) (h+b) z) := by
  rw [eff, mul_left_comm, flow_zoom_base hl]
  exact hf.flow_dil_mass (inv_pos.mpr hr)

end Zoom

namespace Seed.OK

variable {p : Seed} (h : p.OK)
include h

theorem hk : 0 < p.k := h.hb.trans h.bk
theorem hc : 0 < p.c := by linarith only [h.hk, h.kc]
theorem k_lt_c : p.k < p.c := by linarith only [h.kc, h.hc]
theorem b_lt_c : p.b < p.c := h.bk.trans h.k_lt_c
theorem two_sub : 0 < 2*p.c - p.k := by linarith only [h.k_lt_c, h.hc]

theorem orb_core (t : ℝ) : Core (p.orb.p t) :=
  event_core.mp ((h.rep.clearance t).2.le.trans (by norm_num))

theorem orb_x_mem (t : ℝ) : p.orb.x t ∈ tube 0.45 :=
  event_core.mpr (h.orb_core t)

theorem orb_good (t : ℝ) : Ray.Good p.g 0 t (p.orb.p t) :=
  h.rep.sol.good t (mem_univ _)

theorem orb_freq (t : ℝ) : 0 < freq (p.orb.p t) :=
  freq_pos.mpr (h.orb_good t).snd_ne

theorem orb_flows (a b : ℝ) : Flows p.g 0 a b (p.orb.p a) :=
  (h.rep.sol.mono (subset_univ _)).flows

theorem orb_flow (a b : ℝ) : flow p.g 0 a b (p.orb.p a) = p.orb.p b :=
  (h.rep.sol.mono (subset_univ _)).flow_eq

theorem orb_segment (a b : ℝ) : Segment p.g a b (p.orb.p a) (tube 0.45) := by
  refine ⟨h.orb_flows .., fun u _ => ?_⟩
  rw [h.orb_flow]
  exact h.orb_x_mem u

theorem orb_echo (n : ℕ) (t : ℝ) :
    p.orb.p (tick p.L n + t) = dil (w p.k (tick p.L n)) (p.orb.p t) := by
  induction n with
  | zero => rw [tick_zero, zero_add, w_time_zero, dil_one]
  | succ n ih =>
    have e : tick p.L (n+1) = p.L + tick p.L n := by
      rw [tick_add, add_comm]
      simp only [tick, Nat.cast_one, one_mul]
    rw [e, w_time_add, add_assoc, add_comm p.L (_+_), h.rep.shift, ih, dil_mul,
      neg_mul]
    rfl

theorem orb_smooth : ContDiff ℝ 1 p.orb.p := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hfun : p.orb.p = fun b => flow p.g 0 0 b (p.orb.p 0) :=
    funext fun b => (h.orb_flow 0 b).symm
  rw [hfun]
  exact (h.orb_flows 0 x).reg.comp (f := fun b => (0, b, p.orb.p 0)) x
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

end Seed.OK

theorem event_smooth {k : ℕ∞} :
    ContDiff ℝ k (fun z : ℝ × State => event z.1 z.2) :=
  (X.consEquiv 3).toContinuousLinearEquiv.contDiff.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

namespace Scene

variable (s : Scene)

/-- Flow in a frame. Smooth arguments ((u, m), a, b, z). -/
def run (n : ℕ∞) (q : (ℝ × ℝ) × ℝ × ℝ × State) :=
  flow (s.frame n q.1.1) (mass q.1.2) q.2.1 q.2.2.1 q.2.2.2

theorem run_top (u a b : ℝ) (z : State) :
    s.run ⊤ ((u, 0), a, b, z) = flow s.g 0 a b z := by rw [run, frame_top]; rfl

theorem run_zero (n : ℕ∞) (a b : ℝ) (z : State) :
    s.run n ((0, 0), a, b, z) = flow s.g 0 a b z := by rw [run, frame_zero]; rfl

namespace OK

variable {s} (h : s.OK)
include h

theorem scale_pos (t : ℝ) : 0 < s.scale t := mul_pos h.hC (w_pos ..)

theorem frame_joint {x : X 4} (hx : x ∈ tube 0.45) (u : ℝ) :
    Joint 3 (fun i q => s.frame i q.1 q.2) ⊤ (u, x) :=
  (joint_id.snd.post (h.reg x hx)).add
    (joint_id.fst.smul ((h.tracked x hx).comp joint_id.snd))

theorem run_joint {a b : ℝ} {z : State} (hf : Segment s.g a b z (tube 0.45)) :
    Joint 2 s.run ⊤ ((0, 0), a, b, z) := by
  refine joint_flow_param (G := fun i (q : ℝ × ℝ) => s.frame i q.1)
    (μ := fun _ q => mass q.2) (by decide) ?_ ?_ ?_
  · rw [frame_top]
    exact hf.flows
  · intro t ht
    rw [frame_top]
    exact (h.frame_joint (hf.stays t ht) 0).comp
      (x := (((0 : ℝ), (0 : ℝ)), event t (flow s.g 0 a t z)))
      (f := fun _ (q : (ℝ × ℝ) × X 4) => (q.1.1, q.2))
      (joint_id.fst.fst.prodMk joint_id.snd)
  · intro t ht
    exact joint_id.fst.snd

theorem run_nat {m a b r : ℝ} {n : ℕ} {z : State} (hr : 0 < r)
    (hf : Flows s.G (mass m) (tick s.L n+a) (tick s.L n+b) z) :
    s.run n ((w s.η (tick s.L n), eff (s.scale (tick s.L n)) r m), a, b, dil r⁻¹ z) =
      dil r⁻¹ (flow s.G (mass m) (tick s.L n+a) (tick s.L n+b) z) := by
  rw [run, frame_view]
  exact flow_zoom (h.scale_pos _) hr hf

theorem view_cv {n : ℋ ℕ} (hn : Follows n atTop) {x : X 4} (hx : x ∈ tube 0.45)
    {y : ℋ (X 4)} (hy : Cv y x) : Cv (s.view n y) (s.g x) := by
  have hu := cv_w_zero (tick_follows h.hL hn) h.hη
  have hc := cv_joint (h.frame_joint hx 0) (cv_enat hn) (hu.prodMk_nhds hy)
  simpa only [frame_top, frame_view] using hc

end OK
end Scene
end

/-!
## Rays staying in the core: frequency and clocks

V R1.1–2. On a sufficiently long fixed duration, null trajectories
experience quantitative backwards growth of spatial momentum, with
an upper bound as well. Massive trajectories with relatively large
momentum do likewise.
-/

open Set Filter Topology

open Ray hiding tick

/-- Staying initial states. -/
def staysSet (g : Cyl.GField) (m : ℝ) : Set State :=
  {z | ∃ Z, Stays g m Z 0 ∧ Z 0 = z}

namespace Scene

/-- A snapshot: a window limit of normalized trajectories, ending at
the state `z` at window time `x`, with model null evolution to its past.
Here `n` is window index, `t` final time in window units, tending to `x`. -/
structure Snap (s : Scene) (Z : ℝ → State)
    (n : ℋ ℕ) (t : ℋ ℝ) (x : ℝ) (z : State) : Prop where
  late : Follows n atTop
  endTime : Cv t x
  pos : Ev (0 < freq (Z (tick s.L n+t)))
  segment {y : ℝ} (hy : y ≤ x) : Segment s.g x y z (Cyl.tube 0.45)
  unit : freq z = 1
  back {u : ℋ ℝ} {y : ℝ} (hy : y ≤ x) (hu : Cv u y) :
    Cv (dil (freq (Z (tick s.L n+t)))⁻¹ (Z (tick s.L n+u))) (flow s.g 0 x y z)

/-- Target upper frequency bound: test strict decay over
one long step on all snapshots. -/
def Rate (s : Scene) (Z : ℝ → State) (b : ℝ) : Prop :=
  b < s.c ∧ ∃ D > (0 : ℝ), ∀ ⦃n t x z⦄, s.Snap Z n t x z →
    b*D < Real.log (freq (flow s.g 0 x (x-D) z))

namespace Snap

variable {s : Scene} {Z : ℝ → State} {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} {z : State}
  (q : s.Snap Z n t x z)
include q

theorem log_factor {y : ℝ} (hy : y ≤ x) :
    Real.log (factor s.g y x (flow s.g 0 x y z)) =
      -Real.log (freq (flow s.g 0 x y z)) := by
  rw [factor, (q.segment hy).flows.flow_symm, q.unit, one_div, Real.log_inv]

private theorem ratio {D : ℝ} (hD : 0 < D) (b : ℝ) :
    let τ : ℋ ℝ := tick s.L n+t
    Cv (w b D * freq (Z (τ-D)) / freq (Z τ))
      (Real.exp (Real.log (freq (flow s.g 0 x (x-D) z)) - b*D)) := by
  have hle := sub_le_self x hD.le
  rw [sub_eq_neg_add, Real.exp_add, Real.exp_log (q.segment hle).flows.freq_pos]
  have h := q.back hle (q.endTime.sub_const D)
  refine Cv.congr_ev ((h.post continuous_freq.continuousAt).const_mul (w b D)) ?_
  evt [q.pos] with hp
  rw [freq_dil (inv_pos.mpr hp).le, inv_mul_eq_div, ← mul_div_assoc, ← add_sub_assoc]

end Snap
end Scene

namespace Scene.OK

variable {s : Scene} (h : s.OK)
include h

private theorem long (Z : ℝ → State) :
    ∃ D > (0 : ℝ), ∀ ⦃n t x z⦄, s.Snap Z n t x z →
      Real.log (freq (flow s.g 0 x (x-D) z)) ∈ Ioo (s.b*D) (s.c*D) := by
  obtain ⟨l, hl, u, hu, B, hB⟩ := h.rates
  obtain ⟨D, hD, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_id.const_mul_atTop (sub_pos.mpr hl)).eventually (eventually_gt_atTop B)).and
     ((tendsto_id.const_mul_atTop (sub_pos.mpr hu)).eventually (eventually_gt_atTop B)))).exists
  refine ⟨D, hD, ?_⟩
  intro n t x z q
  have hle := sub_le_self x hD.le
  have hs := hB _ _ _ hle (q.segment hle).symm
  rw [q.log_factor hle, sub_sub_cancel] at hs
  simp only [id] at h₁ h₂
  exact ⟨by linarith only [hs.2, h₂], by linarith only [hs.1, h₁]⟩

theorem rate (Z : ℝ → State) : s.Rate Z s.b := by
  obtain ⟨D, hD, hl⟩ := h.long Z
  exact ⟨h.b_lt_c, D, hD, fun _ _ _ _ q => (hl q).1⟩

variable {m T : ℝ} {Z : ℝ → State} {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ}

omit h in
private theorem normalized {τ : ℋ ℝ} (hZ : Stays s.G m Z T)
    (hτ : Follows τ atTop) (hp : Ev (0 < freq (Z τ))) :
    ∃ z, Core z ∧ freq z = 1 ∧ Cv (dir (Z τ)) z :=
  cv_dir ((hτ.ev (eventually_ge_atTop T)).mono fun ht => hZ.core ht) hp

/-- Transfer: if effective mass is negligible we get a snapshot. -/
theorem capture (hZ : Stays s.G m Z T)
    (hn : Follows n atTop) (ht : Cv t x)
    (hp : Ev (0 < freq (Z (tick s.L n+t))))
    (hm : Cv (eff (s.scale (tick s.L n)) (freq (Z (tick s.L n+t))) m) 0) :
    ∃ z, s.Snap Z n t x z := by
  let τ : ℋ ℝ := tick s.L n + t
  have hτ : Follows τ atTop := (tick_follows h.hL hn).atTop_add ht
  obtain ⟨z, hz, hz1, hcv⟩ := normalized hZ hτ hp
  have hb {y : ℝ} (hy : y ≤ x) :=
    h.model.segment hy (subset_univ _) hz (hz1.symm ▸ one_pos)
  refine ⟨z, hn, ht, hp, hb, hz1, ?_⟩
  intro u y hy hu
  have hstep := cv_w_zero (tick_follows h.hL hn) h.hη
  have hflow := cv_joint (h.run_joint (hb hy)) (cv_enat hn)
    ((hstep.prodMk_nhds hm).prodMk_nhds
     (ht.prodMk_nhds (hu.prodMk_nhds hcv)))
  rw [s.run_top] at hflow
  have hu' : Follows (tick s.L n + u) atTop := (tick_follows h.hL hn).atTop_add hu
  refine hflow.congr_ev ?_
  evt [hp, hτ.ev (eventually_ge_atTop T), hu'.ev (eventually_ge_atTop T)] with hp ht hu
  rw [dir, h.run_nat hp (hZ.flows ht hu), hZ.flow_eq ht hu]

variable {b : ℝ}

private theorem negligible {r : ℋ ℝ} (hb : b < s.c)
    (hn : Follows n atTop) (ht : Cv t x)
    (hl : Follows (r / w b (tick s.L n+t)) atTop) :
    Cv (eff (s.scale (tick s.L n)) r m) 0 := by
  have hratio : Cv (s.scale (tick s.L n) / w b (tick s.L n+t)) 0 := by
    have hc := cv_w_zero (tick_follows h.hL hn) (sub_pos.mpr hb)
    simpa only [mul_zero, zero_div, scale, w_sub, ← mul_div_assoc, div_mul_eq_div_div,
      w_time_add] using! (hc.const_mul s.C).div (cv_w _ ht) (w_ne b x)
  have hz : Cv (s.scale (tick s.L n) / r) 0 := by
    simpa only [div_div_div_cancel_right₀ (w_ne _ _)] using hratio.div_atTop hl
  simpa only [eff, ← mul_assoc, ← mul_pow, inv_mul_eq_div, zero_pow two_ne_zero, zero_mul] using
    (hz.pow 2).mul_const m

omit h in
private theorem w_split (a τ D : ℝ) : w a τ = w a D * w a (τ-D) := by
  rw [← w_time_add, add_sub_cancel]

/-- All masses: `freq` decays at least as fast as `w b`. If the ratio
is very large, the effective mass in window units with normalized momentum
is negligible; thus by model rates the ratio is even larger a step earlier. -/
private theorem upperRatio (hZ : Stays s.G m Z T) (hb : s.Rate Z b) :
    ∃ C, ∀ᶠ τ in atTop, freq (Z τ) / w b τ ≤ C := by
  obtain ⟨hb, D, hD, hl⟩ := hb
  apply bound_of_step hD
  · filter_upwards [hZ.cont] with τ hτ
    exact (continuous_freq.continuousAt.comp hτ).div
      (continuous_w _).continuousAt (w_ne _ _)
  intro τ hτ hf
  have hp : Ev (0 < freq (Z τ)) := by
    evt [hf.ev (eventually_gt_atTop 0)] with hp
    exact (div_pos_iff_of_pos_right (w_pos ..)).mp hp
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split h.hL hτ
  obtain ⟨z, q⟩ := h.capture hZ hn ht hp (h.negligible hb hn ht hf)
  evt [hp, (q.ratio hD b).ev (lt_mem_nhds
    (Real.one_lt_exp_iff.mpr (sub_pos.mpr (hl q))))] with hp hc
  rw [w_split b (tick s.L n+t) D, div_mul_eq_div_div,
    div_lt_div_iff_of_pos_right (w_pos ..), div_lt_iff₀' (w_pos ..)]
  exact (one_lt_div hp).mp hc

theorem freq_upper (hZ : Stays s.G m Z T) (hb : s.Rate Z b) :
    Decays b (fun t => freq (Z t)) := by
  obtain ⟨C, hC⟩ := h.upperRatio hZ hb
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  filter_upwards [hC] with τ hτ
  rw [Real.norm_of_nonneg (freq_nonneg _)]
  exact (div_le_iff₀ (w_pos ..)).mp (hτ.trans (le_max_left ..))

theorem freq_zero (hZ : Stays s.G m Z T) :
    Tendsto (fun t => freq (Z t)) atTop (𝓝 0) :=
  (h.freq_upper hZ (h.rate _)).limit h.hb

omit h in
private theorem freq_pos_late (hZ : Stays s.G 0 Z T) :
    ∀ᶠ t in atTop, 0 < freq (Z t) := by
  filter_upwards [eventually_ge_atTop T] with t ht
  exact freq_pos.mpr (good_null.mp (hZ.sol.good t ht)).2

theorem capture_null (hZ : Stays s.G 0 Z T)
    (hn : Follows n atTop) (ht : Cv t x) : ∃ z, s.Snap Z n t x z :=
  h.capture hZ hn ht (((tick_follows h.hL hn).atTop_add ht).eventually (freq_pos_late hZ))
    (by simp only [eff, mul_zero]; exact cv_const)

/-- Null case: lower bound with `w s.c`, crucial for integrability of `pace`. -/
private theorem lowerRatio (hZ : Stays s.G 0 Z T) :
    ∃ C, ∀ᶠ τ in atTop, w s.c τ / freq (Z τ) ≤ C := by
  obtain ⟨D, hD, hl⟩ := h.long Z
  apply bound_of_step hD
  · filter_upwards [hZ.cont, freq_pos_late hZ] with τ hτ hp
    exact (continuous_w _).continuousAt.div (continuous_freq.continuousAt.comp hτ) hp.ne'
  intro τ hτ _
  have hD' : Follows (τ-D) atTop := hτ.atTop_add (cv_const (a := -D))
  have hp' := hD'.ev (freq_pos_late hZ)
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split h.hL hτ
  obtain ⟨z, q⟩ := h.capture_null hZ hn ht
  evt [q.pos, hp', (q.ratio hD s.c).ev (gt_mem_nhds
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr (hl q).2)))] with hp hp' hc
  rw [div_lt_div_iff₀ hp hp', w_split s.c (tick s.L n+t) D, mul_comm (w _ D), mul_assoc,
    mul_lt_mul_iff_right₀ (w_pos ..)]
  exact (div_lt_one hp).mp hc

theorem freq_lower (hZ : Stays s.G 0 Z T) {τ : ℋ ℝ} (hτ : Follows τ atTop) :
    ordinary.Dom (w s.c τ) (freq (Z τ)) := by
  obtain ⟨C, hC⟩ := h.lowerRatio hZ
  refine ⟨C, ?_⟩
  evt [hτ.ev hC, hτ.ev (freq_pos_late hZ)] with hc hp
  rw [Real.norm_of_nonneg (w_pos ..).le, abs_of_pos hp]
  exact (div_le_iff₀ hp).mp hc

omit h in
private theorem ratio {u v : ℋ ℝ} {a : ℝ} (hc : Cv (u/v) a) (hv : Ev (v ≠ 0)) (ha : a ≠ 0) :
    ordinary.Dom u v ∧ ordinary.Dom v u := by
  have he : Ev (u/v * v = u) := hv.mono fun hn => div_mul_cancel₀ _ hn
  constructor
  · exact ((hc.dom.mul_right v).congr he).congr_right (Ev.all (one_mul _))
  · exact (((Cv.lower_dom hc ha).mul_right v).congr_right he).congr (Ev.all (one_mul _))

/-- Null case speed ≍ w(c,τ)²/frequency. -/
private theorem pace_size (hZ : Stays s.G 0 Z T) {τ : ℋ ℝ} (hτ : Follows τ atTop) :
    ordinary.Dom (pace s.G 0 τ (Z τ) * freq (Z τ)) (w s.c τ ^ 2) ∧
    ordinary.Dom (w s.c τ ^ 2) (pace s.G 0 τ (Z τ) * freq (Z τ)) := by
  obtain ⟨n, t, x, hn, ht, e⟩ := tick_split h.hL hτ
  have hp := hτ.ev (freq_pos_late hZ)
  obtain ⟨z, hz, hz1, hcv⟩ := normalized hZ hτ hp
  have hg := h.model.good (mem_univ x) hz le_rfl (.inr (hz1.symm ▸ one_pos))
  have he : Cv (event t (dir (Z τ))) (event x z) :=
    Cv.post (ht.prodMk_nhds hcv) (event_smooth (k := 1)).continuous.continuousAt
  have hc := h.view_cv hn (event_core.mpr hz) he
  have hall := hc.prodMk_nhds ((cv_const (a := (0 : ℝ))).prodMk_nhds (hcv.post continuousAt_snd))
  have hv' := Cv.post hall (clock_reg hg.metric.temporal hg.rad).continuousAt
  have hv : Cv (pace (s.view n) 0 t (dir (Z τ))) (pace s.g 0 x z) := hv'
  have hv0 : 0 < pace s.g 0 x z := clock_pos hg.metric.temporal hg.rad
  have hr : Cv (s.scale (tick s.L n) / w s.c τ) (s.C / w s.c x) := by
    subst τ
    refine Cv.congr_ev (cv_const.div (cv_w s.c ht) (w_ne _ _)) ?_
    evt []
    rw [scale, w_time_add, mul_comm s.C, mul_div_mul_left _ _ (w_ne _ _)]
    rfl
  refine ratio (Cv.congr_ev (hv.mul (hr.pow 2)) ?_) (Ev.all (pow_ne_zero _ (w_ne _ _)))
    (mul_pos hv0 (pow_pos (div_pos h.hC (w_pos ..)) _)).ne'
  subst τ
  evt [hp]
  rw [div_pow, ← mul_div_assoc, dir]
  have ez := pace_zoom (g := s.G) (h := tick s.L n) (m := 0) (a := t)
    (z := Z (tick s.L n+t)) (h.scale_pos (tick s.L n)) hp
  simp only [eff, mul_zero] at ez
  rw [view, ez, mul_comm (_/_), mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (h.scale_pos _).ne')]

theorem pace_lower (hZ : Stays s.G 0 Z T) (hd : Decays b (fun t => freq (Z t))) :
    ∃ C > 0, ∀ᶠ τ in atTop, C * w (2*s.c-b) τ ≤ pace s.G 0 τ (Z τ) := by
  have hp : ∀ᶠ τ in atTop, 0 ≤ pace s.G 0 τ (Z τ) := by
    filter_upwards [eventually_ge_atTop T] with τ ht
    have hg := hZ.sol.good τ ht
    exact (clock_pos hg.metric.temporal hg.rad).le
  have he (τ : ℋ ℝ) (hτ : Follows τ atTop) :
      ordinary.Dom (w (2*s.c-b) τ) (pace s.G 0 τ (Z τ)) := by
    apply Gauge.Dom.mul_cancel_right (c := w b τ) _ (Ev.all (w_ne _ _))
    simp only [← w_add, sub_add_cancel, two_mul]
    simp only [w_add, ← sq]
    exact (h.pace_size hZ hτ).2.trans ((hd.dom hτ).mul_left _)
  obtain ⟨C, hC, hb⟩ := bound_of_dom hp he
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  filter_upwards [hb] with τ ht
  rw [Real.norm_of_nonneg (w_pos ..).le] at ht
  exact (inv_mul_le_iff₀ hC).mpr ht

private theorem pace_upper_null (hZ : Stays s.G 0 Z T) :
    Decays s.c (fun τ => pace s.G 0 τ (Z τ)) := by
  refine decays_of_dom fun τ hτ => ?_
  apply Gauge.Dom.mul_cancel_right (c := freq (Z τ)) _
    ((hτ.ev (freq_pos_late hZ)).mono (·.ne'))
  refine (h.pace_size hZ hτ).1.trans ?_
  simp only [sq]
  exact (h.freq_lower hZ hτ).mul_left _

omit h in
private theorem clock_le {g : Mat 4} (hg : Temporal g) (hm : 0 < m) (p : X 3) :
    |clock g m p| ≤ |(Real.sqrt m)⁻¹ * g.lapse| := by
  have hm' : m ≤ radicand g m p := by
    apply le_add_of_nonneg_left
    simpa only [radicand, add_zero] using radicand_nonneg hg (le_refl (0 : ℝ)) p
  rw [abs_of_pos (clock_pos hg (hm.trans_le hm')), clock, inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left hg.lapse_pos.le (Real.sqrt_pos.mpr hm)
    (Real.sqrt_le_sqrt hm')).trans (le_abs_self _)

private theorem lapse_dom (hZ : Stays s.G m Z T) (hn : Follows n atTop) (ht : Cv t x) :
    ordinary.Dom
      (s.G (event (tick s.L n+t) (Z (tick s.L n+t)))).lapse (w s.c (tick s.L n)) := by
  let Y : ℋ State := Z (tick s.L n+t)
  have hτ : Follows (tick s.L n+t) atTop := (tick_follows h.hL hn).atTop_add ht
  obtain ⟨z, hz, hcv⟩ := cv_state (y := Y)
    ((hτ.ev (eventually_ge_atTop T)).mono (fun ht => hZ.core ht))
    (((h.freq_zero hZ).comp hτ).eventually (ge_mem_nhds zero_lt_one))
  have he : Cv (event t Y) (event x z) :=
    Cv.post (ht.prodMk_nhds hcv) (event_smooth (k := 1)).continuous.continuousAt
  have hl := (h.view_cv hn (event_core.mpr hz) he).post
    (h.model.temporal (mem_univ x) hz).temporal.lapse_reg.continuousAt
  refine ((((hl.dom.const_mul s.C).mul_left (w s.c (tick s.L n))).congr_right
    (Ev.all (mul_one _))).congr ?_)
  evt []
  rw [view, zoom, Mat.lapse_smul (inv_pos.mpr (pow_pos (h.scale_pos _) _)), event_add,
    Real.sqrt_inv, Real.sqrt_sq (h.scale_pos _).le, ← mul_assoc, mul_comm _ s.C,
    ← scale, ← mul_assoc, mul_inv_cancel₀ (h.scale_pos _).ne', one_mul]

theorem pace_decay (hZ : Stays s.G m Z T) :
    Decays s.c (fun τ => pace s.G m τ (Z τ)) := by
  rcases hZ.nonneg.eq_or_lt with rfl | hm
  · exact h.pace_upper_null hZ
  refine decays_of_windows h.hL fun n t x hn ht => ?_
  refine ((h.lapse_dom hZ hn ht).const_mul (Real.sqrt m)⁻¹).mono_left ?_
  evt [((tick_follows h.hL hn).atTop_add ht).eventually (eventually_ge_atTop T)] with hp
  exact clock_le (hZ.sol.good _ hp).metric.temporal hm _

/-! ### Staying launches are measure-zero -/

private theorem approaches {U : Set State}
    (ho : IsOpen U) (hU : ∀ z : State, z.2 = 0 → z ∈ U)
    (hZ : Stays s.G m Z 0) : ∀ᶠ t in atTop, Z t ∈ U := by
  refine eventually_of_follows fun t ht => ?_
  have hf := (h.freq_zero hZ).comp ht
  obtain ⟨z, -, hz⟩ := cv_state
    ((ht.ev (eventually_ge_atTop 0)).mono (fun ht => hZ.core ht))
    (hf.eventually (ge_mem_nhds zero_lt_one))
  have hz0 := tendsto_nhds_unique (hz.post continuous_freq.continuousAt) hf
  exact hz.ev (ho.mem_nhds (hU _ (by
    by_contra h'
    exact (freq_pos.mpr h').ne' hz0)))

open MeasureTheory
open scoped ENNReal

variable {μ : Measure State} [Measure.IsAddHaarMeasure μ]

omit h in
private theorem back_bound {U : Set State} (ho : IsOpen U) (m t : ℝ) :
    μ (flow s.G (mass m) t 0 '' {z | z ∈ U ∧ Flows s.G (mass m) t 0 z}) ≤ μ U := by
  let f := flow s.G (mass m) t 0
  let V := {z | z ∈ U ∧ Flows s.G (mass m) t 0 z}
  have ho' : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have tnd : Tendsto (fun z => (t, (0 : ℝ), z)) (𝓝 z) (𝓝 (t, 0, z)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact inter_mem (ho.mem_nhds hz.1) (tnd.eventually hz.2.eventually)
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ ho'.measurableSet
    (f' := fderiv ℝ f) (fun z hz => hz.2.differentiableAt.hasFDerivAt.hasFDerivWithinAt)).trans ?_
  have he : EqOn (fun z => ENNReal.ofReal |(fderiv ℝ f z).det|) (fun _ => 1) V := by
    intro z hz
    have hd : (fderiv ℝ f z).det = 1 := hz.2.det
    dsimp only
    rw [hd, abs_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun ho'.measurableSet he, setLIntegral_one]
  exact measure_mono fun _ hz => hz.1

private theorem stays_nil (m : ℝ) : μ (staysSet s.G m) = 0 := by
  by_contra hn
  let K : Submodule ℝ State := LinearMap.ker (LinearMap.snd ℝ (X 3) (X 3))
  have hk : K ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X 3)
    intro he
    exact hx (show (0, x) ∈ K from he.symm ▸ Submodule.mem_top)
  obtain ⟨U, hU, ho, hu⟩ := Set.exists_isOpen_lt_of_lt (K : Set State) _
    (lt_of_eq_of_lt (μ.addHaar_submodule K hk) (pos_iff_ne_zero.mpr hn))
  -- Every staying launch is eventually captured by flowing back U.
  let V (t : ℝ) := flow s.G (mass m) t 0 '' {z | z ∈ U ∧ Flows s.G (mass m) t 0 z}
  let W (t : ℝ) := {z | ∀ u ≥ t, z ∈ V u}
  have hsub : staysSet s.G m ⊆ ⋃ t, W t := by
    rintro _ ⟨Z, hZ, rfl⟩
    suffices h : ∀ᶠ t in atTop, Z 0 ∈ V t from mem_iUnion.mpr (eventually_atTop.mp h)
    filter_upwards [h.approaches ho (fun _ hz => hU hz) hZ, eventually_ge_atTop 0] with t ht ht'
    exact ⟨_, ⟨ht, hZ.flows ht' le_rfl⟩, hZ.flow_eq ht' le_rfl⟩
  have hW : Monotone W := fun _ _ hst _ hz u hu => hz u (hst.trans hu)
  refine hu.not_ge ((measure_mono hsub).trans ?_)
  rw [hW.measure_iUnion]
  exact iSup_le fun t =>
    (measure_mono (show W t ⊆ V t from fun _ hz => hz t le_rfl)).trans (back_bound ho m t)

theorem null (m : ℝ) : μH[6] (staysSet s.G m) = 0 := by
  have hd : (Module.finrank ℝ State : ℝ) = 6 := by
    simp [State, Phase, X, Module.finrank_prod]
  rw [← hd]
  exact h.stays_nil m

end Scene.OK

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip
