module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of symbol division

One construction for both geometries. Write `D` for the sum of even
coordinate powers (2 or 4), and `S` for `1 + D`. Dividing
`f(ξ) − f(p)`, we distinguish:

* `D(ξ−p)` small compared with `S(p)`: use FTC;
* `D(ξ−p)` controls `S(p)` (thus also `S(ξ)`): use the elementary
  identity writing 1 as a sum of fractions over `D(ξ−p)`.

Estimate jets using rescaled charts; at frequency ξ we allow steps
in coordinate i of size (essentially) the ith root-power of `S(ξ)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false
noncomputable section
open scoped Ultra.Auction

section
namespace Division
open scoped Ultra.JPrice

open Micro Ultra Filter Topology MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed

variable {n : ℕ}

structure Scale (n : ℕ) where
  k : Fin n → ℕ
  W : V n → Fin n → ℝ
  choices (i : Fin n) : k i = 2 ∨ k i = 4
  ge (p i) : 1 ≤ W p i
  same (p : Hy (V n)) (i : Fin n) :
    W p i ^ k i ≐ 1 + ∑ j, p j ^ k j

namespace Scale

variable (s : Scale n)

def D (p : V n) : ℝ := ∑ i, p i ^ s.k i
def S (p : V n) : ℝ := 1 + s.D p

lemma even_k (i) : Even (s.k i) := by
  rcases s.choices i with h|h <;> rw [h] <;> decide

lemma base (p) : 1 ≤ s.S p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (s.even_k i).pow_nonneg _)

lemma D_smul (p) {t : ℝ} (ht : |t| ≤ 1) : s.D (t • p) ≤ s.D p :=
  Finset.sum_le_sum fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    refine mul_le_of_le_one_left ((s.even_k i).pow_nonneg _) ?_
    rw [← (s.even_k i).pow_abs]
    exact pow_le_one₀ (abs_nonneg t) ht

lemma D_add (p q) : s.D (p + q) ≤ 8 * (s.D p + s.D q) := by
  unfold D
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, ← (s.even_k i).pow_abs, ← (s.even_k i).pow_abs (p i),
    ← (s.even_k i).pow_abs (q i)]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) _).trans
    ((add_pow_le (abs_nonneg _) (abs_nonneg _) _).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases s.choices i with h|h <;> rw [h] <;> norm_num

lemma S_add (p q) : s.S (p + q) ≤ 8 * (s.S p + s.D q) := by
  unfold S
  linarith [s.D_add p q]

lemma cmp (p : Hy (V n)) (i) : s.W p i ^ s.k i ≐ s.S p := s.same ..

lemma kpos (i) : 0 < s.k i := by have := s.choices i; omega

lemma coord (p : Hy (V n)) (i) : p i ≲ s.W p i := by
  have h : p i ^ s.k i ≲ s.S p :=
    Bound.of_le (.of_forall ((s.even_k i).pow_nonneg _)) ?_
  aprice [h, s.cmp p i, s.kpos i]
  exact .of_forall ((Finset.single_le_sum (f := fun j => p j ^ s.k j)
    (fun i _ => (s.even_k i).pow_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))

variable {p q : Hy (V n)}

lemma W_mono (h : s.S p ≲ s.S q) (i) : s.W p i ≲ s.W q i := by
  aprice [h, s.cmp p i, s.cmp q i, s.kpos i]

def Near (p q : V n) : Prop := s.D (q - p) ≤ s.S p / 64

lemma near_arm (h : Ev (s.Near p q)) (t : Hy ℝ) (ht : Ev (|t| ≤ 1)) :
    s.S (p + t • (q - p)) ≐ s.S p := by
  suffices e : Ev (s.S (p + t • (q - p)) ≤ 16 * s.S p ∧ s.S p ≤ 16 * s.S (p + t • (q - p))) by
    aprice [e.left, e.right, show Ev (1 ≤ s.S p) from .of_forall (s.base _)]
  filter_upwards [h, ht] with j h ht
  unfold Near at h
  have r := s.S_add (p + t • (q - p)) ((-t) • (q - p))
  rw [neg_smul, add_neg_cancel_right, ← neg_smul] at r
  constructor <;> linarith [s.base p, s.S_add p (t • (q - p)), s.D_smul (q - p) ht,
    s.D_smul (q - p) (show |-t| ≤ 1 by rwa [abs_neg])]

lemma near_cmp (h : Ev (s.Near p q)) : s.S q ≐ s.S p := by
  simpa using s.near_arm h 1 (.of_forall (by simp))

def ratio (p q : V n) := s.D (q - p) / s.S p

def Far (p q : V n) : Prop := 1 / 256 ≤ s.ratio p q

lemma base_ev (p : Hy (V n)) : Ev (1 ≤ s.S p) := .of_forall (s.base _)

lemma far_cost (h : Ev (s.Far p q)) :
    s.S p ≲ s.S (q - p) ∧ s.S q ≲ s.S (q - p) ∧ s.S (q - p) ≐ s.D (q - p) := by
  have tri : Ev (s.S q ≤ 8 * (s.S p + s.D (q - p))) :=
    .of_forall (by intro i; simpa only [add_sub_cancel] using s.S_add p (q - p))
  unfold Far ratio at h
  have e : Ev (s.S (q - p) = 1 + s.D (q - p)) := .of_forall rfl
  aprice [h, tri, s.base_ev p, s.base_ev q, e]

lemma near_iff (p q) : s.Near p q ↔ s.ratio p q ≤ 1 / 64 := by
  unfold Near ratio
  rw [div_le_iff₀ (zero_lt_one.trans_le (s.base p)), one_div_mul_eq_div]

/-! ## Cutoffs -/

def cut (t : ℝ) := Real.smoothTransition (2 - 256 * t)

def χ (p q : V n) := cut (s.ratio p q)

lemma cut_one {t} (ht : t ≤ 1 / 256) : cut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_zero {t} (ht : 1 / 64 ≤ t) : cut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_cd : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma cont_ratio (p) : Continuous (s.ratio p) := by
  unfold ratio D
  fun_prop (disch := exact (zero_lt_one.trans_le (s.base p)).ne')

/-! ## Testing by charts -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : Hy X} {ξ : Hy (X → V n)} {b : Budget}

def Box (b : Budget) (ξ : Hy (X → V n)) (x : Hy X) : Prop :=
  ∀ i : Fin n, AllJetAt b (s.W (ξ x) i) (fun y => ξ y i) x

variable {s}

lemma Box.cont (h : s.Box b ξ x) : Ev (ContinuousAt ξ x) := by
  have e : Ev (∀ i, ContinuousAt (fun y => ξ y i) x) :=
    eventually_all.mpr fun i => (h i 0).cd.mono fun d => d.continuousAt
  exact e.mono fun d => continuousAt_pi.mpr d

lemma Box.sub (h : s.Box b ξ x) (r : Hy (V n))
    (hp : s.S p ≲ s.S r) (hq : s.S (ξ x) ≲ s.S r) (i) :
    AllJetAt b (s.W r i) (fun y => (ξ y - p) i) x :=
  ((h i).mono (b.of_bound (s.W_mono hq i))).sub (.const (by
    aprice [s.coord p i, s.W_mono hp i]))

lemma Box.jet (h : s.Box b ξ x) (r : Hy (V n))
    (hp : s.S p ≲ s.S r) (hq : s.S (ξ x) ≲ s.S r) :
    AllJetAt b (s.S r) (fun y => s.D (ξ y - p)) x := by
  unfold D
  refine AllJetAt.sum (f := fun i y => (ξ y - p) i ^ s.k i) fun i _ => ?_
  ajprice [h.sub r hp hq i, s.cmp r i]

lemma Box.chi_germ (h : s.Box b ξ x) (out : ¬Ev (s.Near p (ξ x))) :
    Ev (∀ᶠ y in 𝓝 x, s.χ p (ξ y) = 0) := by
  filter_upwards [ev_not.mpr out, h.cont] with i hn hc
  rw [near_iff, not_le] at hn
  exact (((s.cont_ratio p).continuousAt.comp hc).eventually (lt_mem_nhds hn)).mono
    fun _ ht => cut_zero (le_of_lt ht)

lemma Box.chi (h : s.Box b ξ x) (p : Hy (V n)) :
    AllJetAt b 1 (fun y => s.χ p (ξ y)) x := by
  by_cases hn : Ev (s.Near p (ξ x))
  · have he : AllJetAt b 1 (fun y => s.ratio p (ξ y)) x := by
      unfold ratio
      ajprice [h.jet p .rfl (s.near_cmp hn).1, s.base_ev p]
    refine he.comp_left (AllJetAt.of_compact (s := Set.Icc 0 (1 / 64)) isCompact_Icc
      (fun _ _ => cut_cd.contDiffAt) ?_)
    filter_upwards [hn] with i hi
    exact ⟨div_nonneg (Finset.sum_nonneg fun j _ => (s.even_k j).pow_nonneg _)
      (zero_le_one.trans (s.base p)), (s.near_iff ..).mp hi⟩
  · exact AllJetAt.zero.congr (h.chi_germ hn)

/-- Rational factor for far piece. -/
def factor (s : Scale n) (p : V n) (i : Fin n) (q : V n) :=
  (1 - s.χ p q) * ((q - p) i ^ (s.k i - 1) / s.D (q - p))

lemma wp (s : Scale n) (p : Hy (V n)) (i) : Ev (1 ≤ s.W p i) :=
  .of_forall (s.ge ..)

lemma Box.factor_jet (h : s.Box b ξ x) (p : Hy (V n)) (i) :
    AllJetAt b (s.W p i)⁻¹ (fun y => s.factor p i (ξ y)) x := by
  by_cases hf : Ev (s.Far p (ξ x))
  · obtain ⟨hp, hq, e⟩ := s.far_cost hf
    unfold factor
    ajprice [h.chi p, h.jet _ hp hq, h.sub _ hp hq i, e, s.cmp (ξ x - p) i,
      s.W_mono hp i, s.wp p i, s.kpos i]
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hf, h.cont] with j hf hc
    have ht : s.ratio p (ξ x) < 1 / 256 := lt_of_not_ge hf
    filter_upwards [((s.cont_ratio p).continuousAt.comp hc).eventually (gt_mem_nhds ht)]
      with y hy
    rw [Function.comp_apply] at hy
    rw [factor, χ, cut_one (le_of_lt hy), sub_self, zero_mul]

lemma factor_sum (s : Scale n) (p q : V n) :
    ∑ i, (q - p) i * s.factor p i q = 1 - s.χ p q := by
  calc
    _ = ∑ i, (q - p) i ^ s.k i * ((1 - s.χ p q) / s.D (q - p)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [factor, ← show (q - p) i * ((q - p) i) ^ (s.k i - 1) = (q - p) i ^ s.k i from by
        rw [← pow_succ', Nat.sub_add_cancel (s.kpos i)]]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, ← D]
      by_cases h : s.D (q - p) = 0
      · have : s.χ p q = 1 := cut_one (by rw [ratio, h, zero_div]; norm_num)
        rw [this, h, zero_mul, sub_self]
      · exact mul_div_cancel₀ _ h

/-! ## Symbol estimates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : Hy (V n)} {u : Hy (X → V n)}
variable {A : Hy (V n → ℝ)}

def Test (s : Scale n) (b : Budget) (A : Hy (V n → ℝ))
    (a : Hy (V n → V n → E)) : Prop :=
  ∀ ⦃X : Type⦄ [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : Hy X} (c : Hy (V n)) {u ξ : Hy (X → V n)}, ‖x‖ ≲ 1 → AllJetAt b 1 u x →
    s.Box b ξ x → AllJetAt b (A (ξ x)) (fun y => a (c + u y) (ξ y)) x

variable {a : Hy (V n → V n → E)}

omit [NormedSpace ℝ X] in
lemma small_pair {t : Hy ℝ} (hx : ‖x‖ ≲ 1) (ht : t ≲ 1) : ‖(x, t)‖ ≲ 1 := by
  simp only [Prod.norm_def]
  aprice [hx, ht]

lemma Test.reg (h : s.Test b A a) : Ev (∀ z, ContDiff ℝ 1 (a z)) := by
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun z => ev_forall.mpr fun p => ?_
  have he : s.Box b (fun y : V n => p + y) 0 := by
    intro i
    simp only [add_zero, Pi.add_apply]
    ajprice [s.coord p i, s.wp p i]
  have d := (h z (by aprice []) AllJetAt.zero he 1).cd
  simp only [add_zero, Nat.cast_one] at d
  filter_upwards [d] with j d
  have h' : ContDiffAt ℝ 1 (fun y => a z (p + (y - p))) p :=
    ContDiffAt.comp (f := fun y => y - p) (g := fun y => a z (p + y)) p
      (by simpa only [sub_self]) (contDiffAt_id.sub contDiffAt_const)
  simpa only [add_sub_cancel] using h'

def step (ξ : X → V n) (i : Fin n) (r : ℝ) (z : X × ℝ) :=
  ξ z.1 + z.2 • r • Pi.single i (1 : ℝ)

lemma diff_step {F : V n → V n → E} (i : Fin n) (r : ℝ)
    (ξ u : X → V n) (DF : ∀ v, ContDiff ℝ 1 (F v))
    (y : X) (d : DifferentiableAt ℝ (fun z => F (u z.1) (step ξ i r z)) (y, 0)) :
    fderiv ℝ (fun z => F (u z.1) (step ξ i r z)) (y, 0) (0, 1) =
      r • pd i (F (u y)) (ξ y) := by
  have h := d.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const _ y).prodMk (hasDerivAt_id' _))
  have dx : HasDerivAt (fun t => step ξ i r (y, t)) (r • Pi.single i (1 : ℝ)) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const
      (r • Pi.single i (1 : ℝ))).const_add (ξ y))
  have df := ((DF (u y)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ dx
  refine (h.unique df).trans ?_
  simp only [step, zero_smul, add_zero, map_smul, pd]

lemma Box.step_box (hx : ‖x‖ ≲ 1) (h : s.Box b ξ x) (i) :
    s.Box b (step ξ i (s.W (ξ x) i)) (x, 0) := by
  intro j
  simp only [step, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply]
  refine (((AllJetAt.id (b.of_bound (small_pair hx Bound.zero))).fst).comp_left (h j)).add ?_
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same, smul_eq_mul, mul_one]
    ajprice [small_pair hx Bound.zero]
  · simp only [Pi.single_eq_of_ne e, smul_zero]
    exact .zero

lemma Test.deriv (h : s.Test b A a) (i : Fin n) :
    s.Test b (fun p => A p / s.W p i) (fun z => pd i (a z)) := by
  intro X _ _ x c u ξ hx hu hξ
  have hz := small_pair hx Bound.zero
  have hg := h c hz (((AllJetAt.id (b.of_bound hz)).fst).comp_left hu) (hξ.step_box hx i)
  let v : X × ℝ := (0, 1)
  have hd := hg.fderiv.clm_apply_const (c := v) (.const _)
  simp only [one_mul] at hd
  intro k
  have hd := (hd k).partial_left
  refine ((hd.const_smul (Budget.Bound.refl (s.W (ξ x) i)⁻¹)).mono ?_).congr ?_
  · simp only [step, zero_smul, add_zero]
    aprice []
  · filter_upwards [h.reg, (hg 1).cd] with j reg cd
    have e : Tendsto (fun y => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [e.eventually (cd.eventually (by simp))] with y dy
    rw [diff_step i _ ξ (fun y => c + u y) reg y (dy.differentiableAt (by simp)),
      inv_smul_smul₀ (zero_lt_one.trans_le (s.ge _ _)).ne']

/-! ## FTC on near branch -/

def seg (p : V n) (ξ : X → V n) (z : X × ℝ) := p + z.2 • (ξ z.1 - p)

lemma Box.segment (hx : ‖x‖ ≲ 1) (h : s.Box b ξ x) {p : Hy (V n)}
    (hn : Ev (s.Near p (ξ x))) {t : Hy ℝ} (ht : Ev (|t| ≤ 1)) :
    s.Box b (seg p ξ) (x, t) := by
  have hx' := small_pair hx (show t ≲ 1 by aprice [ht])
  intro i
  refine AllJetAt.mono ?_ (b.of_bound (s.W_mono (s.near_arm hn t ht).2 i))
  unfold seg
  simp only [Pi.add_apply, Pi.smul_apply]
  refine AllJetAt.add (.const (by aprice [s.coord p i])) ?_
  have hu := AllJetAt.id (b.of_bound hx')
  simpa only [one_mul] using! hu.snd.smul (hu.fst.comp_left (h.sub p .rfl (s.near_cmp hn).1 i))

def Stable (s : Scale n) (A : Hy (V n → ℝ)) : Prop :=
  ∀ p q : Hy (V n), s.S p ≐ s.S q → A p ≲ A q

def arm (f : V n → E) (p : V n) (i : Fin n) (q : V n) :=
  ∫ t in Set.Icc (0 : ℝ) 1, pd i f (p + t • (q - p))

lemma Test.arm_jet (h : s.Test b A a) (hs : s.Stable A)
    (hx : ‖x‖ ≲ 1) (hu : AllJetAt b 1 u x) (hξ : s.Box b ξ x)
    (hn : Ev (s.Near p (ξ x))) (i) :
    AllJetAt b (A p / s.W p i) (fun y => arm (a (c + u y)) p i (ξ y)) x := by
  unfold arm
  refine (AllJetAt.setIntegral_compact (A := A p / s.W p i)
    (.of_forall (fun [_] => isCompact_Icc)) ?_).mono (by aprice [])
  intro t ht
  have ht' : Ev (|t| ≤ 1) := ht.mono fun h => by rw [abs_of_nonneg h.1]; exact h.2
  have hx' := small_pair hx (show t ≲ 1 by aprice [ht'])
  refine (h.deriv i c hx' (((AllJetAt.id (b.of_bound hx')).fst).comp_left hu)
    (hξ.segment hx hn ht')).mono ?_
  have e : s.S (seg p ξ (x, t)) ≐ s.S p := s.near_arm hn t ht'
  aprice [hs _ _ e, s.W_mono e.2 i, s.wp p i]

def G (s : Scale n) (f : V n → E) (p : V n) (i : Fin n) (q : V n) :=
  s.factor p i q • f q

def H (s : Scale n) (f : V n → E) (p : V n) (i : Fin n) (q : V n) :=
  s.χ p q • arm f p i q - s.factor p i q • f p

lemma Test.left (h : s.Test b A a) (p : Hy (V n)) (i) :
    s.Test b (fun q => A q / s.W p i) (fun z => s.G (a z) p i) := by
  intro X _ _ x c u ξ hx hu hξ
  exact ((hξ.factor_jet p i).smul (h c hx hu hξ)).mono (by aprice [])

lemma Test.right (h : s.Test b A a) (hs : s.Stable A) (p : Hy (V n)) (i) :
    s.Test b (fun _ => A p / s.W p i) (fun z => s.H (a z) p i) := by
  intro X _ _ x c u ξ hx hu hξ
  unfold H
  refine AllJetAt.sub ?_ ?_
  · by_cases hn : Ev (s.Near p (ξ x))
    · exact ((hξ.chi p).smul (h.arm_jet hs hx hu hξ hn i)).mono (by aprice [])
    · refine AllJetAt.zero.congr ?_
      filter_upwards [hξ.chi_germ hn] with j e
      filter_upwards [e] with y ey
      rw [ey, zero_smul]
  · have hb : s.Box b (fun _ => p) x := fun j => .const (by aprice [s.coord p j])
    exact ((hξ.factor_jet p i).smul (h c hx hu hb)).mono (by aprice [])

variable [CompleteSpace E] {f : V n → E}

lemma arm_sum (hf : ContDiff ℝ 1 f) (p q : V n) :
    ∑ i, (q - p) i • arm f p i q = f q - f p := by
  have hc (i : Fin n) : Continuous (fun t : ℝ => (q - p) i • pd i f (p + t • (q - p))) :=
    continuous_const.smul (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const)
  simp only [arm, ← integral_smul]
  rw [← integral_finsetSum _ (fun i _ => (hc i).integrableOn_Icc),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (p + t • (q - p)))]
  · rw [one_smul, zero_smul, add_zero, add_sub_cancel]
  · intro t ht
    rw [← fderiv_apply_eq_sum_pd]
    refine ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
      (show HasDerivAt (fun t => p + t • (q - p)) (q - p) t from ?_))
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (q - p)).const_add p)
  · exact (continuous_finsetSum _ fun i _ => hc i).intervalIntegrable _ _

lemma identity (s : Scale n) (hf : ContDiff ℝ 1 f) (p q : V n) :
    f q - f p = ∑ i, (q i - p i) • (s.G f p i q + s.H f p i q) := by
  symm
  calc
    _ = ∑ i, (((q - p) i * s.factor p i q) • (f q - f p) +
          s.χ p q • ((q - p) i • arm f p i q)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [G, H, smul_comm (s.χ p q) ((q - p) i), ← smul_smul, Pi.sub_apply]
      rw [smul_sub, ← smul_add]
      congr 1
      abel
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
        arm_sum hf, factor_sum, ← add_smul, sub_add_cancel, one_smul]

end Scale

/-! ## Euclidean symbols -/

open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {A : Hy ℝ} {m : ℝ}

def euclidean : Scale n where
  k _ := 2
  W p _ := brk p
  choices _ := .inl rfl
  ge _ _ := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  same p _ := by
    have e : Ev (brk p ^ 2 = 1 + ∑ j, p j ^ 2) :=
      .of_forall (Real.sq_sqrt (by positivity))
    aprice [e]

lemma stable_brk : euclidean.Stable (fun p : V n => A * brk p ^ m) := by
  have e (p : Hy (V n)) : Ev (brk p ^ 2 = euclidean.S p) :=
    .of_forall (Real.sq_sqrt (by positivity))
  have pos (p : Hy (V n)) : Ev (0 < brk p) := .of_forall (brk_pos _)
  intro p q h
  aprice [h, e p, e q, pos p, pos q]

variable {a : Hy (PS n → E)}

lemma torTest (h : TorSymbol b A m a) :
    euclidean.Test b (fun p => A * brk p ^ m) (fun z p => a (z, p)) := by
  intro X _ _ x c u ξ hx hu hξ
  refine (h.jet _ _).pull (u := fun y => (c + u y, ξ y)) (.of_forall rfl) ?_ (.pi hξ)
  simp only [add_sub_add_left_eq_sub]
  exact hu.sub (.const hu.val)

lemma torOf {F : Hy ((V n → E) → V n → E)} {B : Hy (V n → ℝ)}
    (per : Ev (∀ p, TPer fun x => a (x, p)))
    (ht : euclidean.Test b B (fun z => F fun p => a (z, p)))
    (cost : ∀ p : Hy (V n), B p ≲ A * brk p ^ m) :
    TorSymbol b A m (fun z => F (fun p => a (z.1, p)) z.2) := by
  constructor
  · filter_upwards [per] with j h
    intro p x k
    exact congrArg (fun g => F g p) (funext fun p' => h p' x k)
  · intro x p
    have hb : euclidean.Box b (fun z : PS n => p + brk p • z.2) 0 := by
      intro i
      have he : p i ≲ brk p := euclidean.coord p i
      change AllJetAt b (brk _) _ _
      simp only [Prod.snd_zero, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply]
      ajprice [he]
    have hd := ht x (by aprice []) ((AllJetAt.id (by aprice [])).fst) hb
    simp only [Prod.snd_zero, smul_zero, add_zero] at hd
    exact SymbolAt.of_box (hd.mono (b.of_bound (cost p)))

lemma torDivide [CompleteSpace E] (h : TorSymbol b A m a) (p : Hy (V n)) :
    ∃ g h : Hy (Fin n → PS n → E),
      (∀ i : Fin n, TorSymbol b (A / brk p) m (g i)) ∧
      (∀ i : Fin n, TorSymbol b (A * brk p ^ (m - 1)) 0 (h i)) ∧
      Ev (∀ z, a z - a (z.1, p) = ∑ i, (z.2 i - p i) • (g i z + h i z)) := by
  have t := torTest h
  refine ⟨fun i z => euclidean.G (fun q => a (z.1, q)) p i z.2,
    fun i z => euclidean.H (fun q => a (z.1, q)) p i z.2, fun i => ?_, fun i => ?_, ?_⟩
  · refine torOf (F := fun f => euclidean.G f p i) h.per (t.left p i) fun q => ?_
    change A * brk q ^ m / brk p ≲ _
    aprice []
  · refine torOf (F := fun f => euclidean.H f p i) h.per (t.right stable_brk p i) fun q => ?_
    change A * brk p ^ m / brk p ≲ _
    aprice [show Ev (0 < brk p) from .of_forall (brk_pos _)]
  · exact t.reg.mono fun d z => euclidean.identity (d z.1) p z.2

/-! ## Parabolic weights -/

def radius (p : V 2) := lapSize (p 0) (p 1)

lemma radius_ge (p : V 2) : 1 ≤ radius p := by
  refine Real.one_le_sqrt.mpr ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma radius_cost (p : Hy (V 2)) :
    radius p ^ 4 ≐ 1 + (p 0 ^ 4 + p 1 ^ 2) := by
  unfold radius lapSize
  aprice []

def parabolic : Scale 2 where
  k := ![4, 2]
  W p := ![radius p, radius p ^ 2]
  choices i := by fin_cases i <;> decide
  ge p i := by
    fin_cases i
    · exact radius_ge p
    · exact one_le_pow₀ (radius_ge p)
  same p i := by
    simp only [Fin.sum_univ_two]
    fin_cases i
    · exact radius_cost p
    · change (radius p ^ 2) ^ 2 ≐ _
      simpa only [← pow_mul] using! radius_cost p

lemma radius_pos (p : Hy (V 2)) : Ev (0 < radius p) :=
  .of_forall (zero_lt_one.trans_le (radius_ge _))

lemma stable_radius : parabolic.Stable (fun p => A * radius p ^ m) := by
  have e (p : Hy (V 2)) : radius p ^ 4 ≐ parabolic.S p := parabolic.cmp p 0
  intro p q h
  aprice [h, e p, e q, radius_pos p, radius_pos q]

variable {f : Hy (ℝ → ℝ → ℂ)}

lemma lapTest (h : LapSymbol b A m f) :
    parabolic.Test b (fun p => A * radius p ^ m) (fun _ p => f (p 0) (p 1)) := by
  intro X _ _ x c u ξ hx hu hξ
  let shift : Hy (X → Fin 2 → ℝ) :=
    fun y i => (ξ y i - ξ x i) / parabolic.W (ξ x) i
  have e (i : Fin 2) : AllJetAt b 1 (fun y => shift y i) x := by
    unfold shift
    ajprice [hξ i, parabolic.coord (ξ x) i, parabolic.wp (ξ x) i]
  refine (((e 0).prodMk (e 1)).comp_left ((h (ξ x 0) (ξ x 1)).congr_point
    (.of_forall (by intro i; ext <;> simp [shift])))).congr ?_
  refine .of_forall (.of_forall fun y => ?_)
  have E (i) : ξ x i + parabolic.W (ξ x) i * shift y i = ξ y i := by
    rw [mul_div_cancel₀ _ (zero_lt_one.trans_le (parabolic.ge (ξ x) i)).ne',
      add_sub_cancel]
  exact congrArg₂ f (E 0).symm (E 1).symm

lemma lapOf {g : Hy (V 2 → ℂ)} {B : Hy (V 2 → ℝ)}
    (h : parabolic.Test b B (fun _ => g))
    (cost : ∀ p : Hy (V 2), B p ≲ A * radius p ^ m) :
    LapSymbol b A m (fun t z => g ![t, z]) := by
  intro t z
  let p : Hy (V 2) := ![t, z]
  let v : Hy (ℝ × ℝ → V 2) :=
    fun y => ![p 0 + parabolic.W p 0 * y.1, p 1 + parabolic.W p 1 * y.2]
  have e : ∀ [UIdx], v 0 = p := by simp [v, p]
  have hb : parabolic.Box b v 0 := by
    intro i
    simp only [e]
    unfold v
    fin_cases i
    · change AllJetAt b (parabolic.W p 0) (fun y : ℝ × ℝ => p 0 + parabolic.W p 0 * y.1) 0
      ajprice [parabolic.coord p 0]
    · change AllJetAt b (parabolic.W p 1) (fun y : ℝ × ℝ => p 1 + parabolic.W p 1 * y.2) 0
      ajprice [parabolic.coord p 1]
  have d := h 0 (by aprice []) AllJetAt.zero hb
  simp only [e] at d
  exact d.mono (b.of_bound (cost p))

end Division
end

section
open Division Micro Ultra
open scoped FastInstances FastInstances.Normed

public theorem symbolDivision : SymbolDivision where
  tor := torDivide
  lap {b A m f} hf t z := by
    let p : Hy (V 2) := ![t, z]
    have d := lapTest hf
    have e : ∀ [UIdx], lapSize t z = radius p := by intro; rfl
    have e₀ : ∀ [UIdx], parabolic.W p 0 = radius p := by intro; rfl
    have e₁ : ∀ [UIdx], parabolic.W p 1 = radius p ^ 2 := by intro; rfl
    refine ⟨_, _, _, _, lapOf (d.left p 0) ?_, lapOf (d.left p 1) ?_,
      lapOf (d.right stable_radius p 0) ?_, lapOf (d.right stable_radius p 1) ?_, ?_⟩
    · intro q; simp only [e, e₀]; aprice []
    · intro q; simp only [e, e₁]; aprice []
    · intro q; simp only [e, e₀]; aprice [radius_pos p]
    · intro q; simp only [e, e₁]; aprice [radius_pos p]
    · refine d.reg.mono fun h t' z' => ?_
      simpa only [Fin.sum_univ_two] using! parabolic.identity (h 0) p ![t', z']

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.symbolDivision

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
