module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Bulk convergence in the independent radiation result

See "Independent limits of the two radiation fields". We use a global chart on
the open physical diamond preserving the time slicing.
All the tests are local on that open diamond, including at the puncture.
Coordinates in this chart are denoted `(t, x)`, or collectively `z : V 4`.
Writing derivatives using `pd` and `pds` is convenient: we do require/prove
that the indicated derivatives are weak derivatives too. Origin values of
the limit metric and of its derivatives themselves don't matter.

* `Regular`: local Sobolev assertions for a limit field.
* `StrongLimit`: the norm convergences (in addition to smooth convergence
  off zero, handled separately).
* `WeakVacuum`: meaning of weak Ricci zero through the puncture.
* `regular`, `strong`, `weak`: criteria using subpower bounds.

We don't need to pass nonlinear operators through weak convergence: for
`WeakVacuum`, the origin is just a null set once the derivatives are
identified.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Bulk

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter MeasureTheory _root_.Set
open scoped _root_.ContDiff ENNReal Matrix.Norms.Elementwise Topology

@[expose] public section

/-! ## Formulation -/

/-- Components of the metric or its inverse. -/
abbrev Field := V 4 → Mat 4 4

/-- `g` is a locally integrable weak derivative of `f` in direction `i`. -/
structure WeakPD {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin n) (f g : V n → E) : Prop where
  loc : LocallyIntegrable f
  loc' : LocallyIntegrable g
  test (φ : V n → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, φ z • g z = -∫ z, pd i φ z • f z

/-- Strong regularity at the filled tip (and elsewhere).

`spacetime` gives local `W^{1,p}`, `W^{2,q}` (also Lᵖ itself for all finite p).
On slices, `space` gives local `W^{1,s}`, also controlling the time derivative in
local Lˢ. `continuous` is continuity in time of all those slices as Lˢ
functions. `derivative` gives the time derivative via strong Lˢ convergence
of difference quotients on each spatial compactum. -/
structure Regular (g : Field) : Prop where
  weak (i : Fin 4) : WeakPD i g (pd i g)
  weak2 (i j : Fin 4) : WeakPD i (pd j g) (pd i (pd j g))
  weak_slice (t : ℝ) (i : Fin 3) :
    WeakPD i (g ∘ tx t) (pd i.succ g ∘ tx t)
  spacetime (J : List (Fin 4)) (h : J.length ≤ 2)
      (p : ℝ) (hp : 1 ≤ p) (hcrit : p * J.length < 4)
      (K : Set (V 4)) (hK : IsCompact K) :
    MemLp (pds J g) (ENNReal.ofReal p) (volume.restrict K)
  space (J : List (Fin 4)) (h : J.length ≤ 1)
      (s : ℝ) (hs : s ∈ Ico 1 3) (t : ℝ)
      (K : Set (V 3)) (hK : IsCompact K) :
    MemLp (pds J g ∘ tx t) (ENNReal.ofReal s) (volume.restrict K)
  continuous (J : List (Fin 4)) (h : J.length ≤ 1)
      (s : ℝ) (hs : s ∈ Ico 1 3) (t : ℝ)
      (K : Set (V 3)) (hK : IsCompact K) :
    Tendsto (fun t' => eLpNorm
      ((pds J g ∘ tx t') - (pds J g ∘ tx t))
      (ENNReal.ofReal s) (volume.restrict K)) (𝓝 t) (𝓝 0)
  derivative (s : ℝ) (hs : s ∈ Ico 1 3) (t : ℝ)
      (K : Set (V 3)) (hK : IsCompact K) :
    Tendsto (fun t' => eLpNorm
      ((t' - t)⁻¹ • ((g ∘ tx t') - (g ∘ tx t)) - (pd 0 g ∘ tx t))
      (ENNReal.ofReal s) (volume.restrict K)) (𝓝[≠] t) (𝓝 0)

/-- Strong convergence on compacta, to be used with the approximants smooth
eventually on each compact set or themselves regular; and with `Regular g`. Both exponents are finite and positive. Using
`eLpNorm'` ensures the upper integrals also specify the predicate on arbitrary fields. -/
structure StrongLimit (f : ℕ → Field) (g : Field) : Prop where
  spacetime (J : List (Fin 4)) (h : J.length ≤ 2)
      (p : ℝ) (hp : 1 ≤ p) (hcrit : p * J.length < 4)
      (K : Set (V 4)) (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm' (pds J (f n) - pds J g)
      p (volume.restrict K)) atTop (𝓝 0)
  space (J : List (Fin 4)) (h : J.length ≤ 1)
      (s : ℝ) (hs : s ∈ Ico 1 3)
      (I : Set ℝ) (hI : IsCompact I) (K : Set (V 3)) (hK : IsCompact K) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm' ((pds J (f n) - pds J g) ∘ tx t)
        s (volume.restrict K) < ε

/-- Weak Ricci zero on the filled spacetime (used together with the Lorentzian
property off zero). We require the indicated coordinate
derivatives (including of Christoffels) to also serve as weak derivatives, so
the usual coordinate formula `Coord.ricci` represents the weak Ricci tensor.
Its terms are locally integrable (in particular the Christoffels are locally
square integrable). Vanishing a.e. is the L¹_loc description of distributional
vanishing. -/
structure WeakVacuum (g : Field) : Prop where
  metric (i : Fin 4) : WeakPD i g (pd i g)
  connection (i : Fin 4) :
    WeakPD i (Coord.christ g) (pd i (Coord.christ g))
  connection_sq (K : Set (V 4)) (hK : IsCompact K) :
    MemLp (Coord.christ g) 2 (volume.restrict K)
  ricci_loc : LocallyIntegrable (Coord.ricci g)
  ricci_zero : Coord.ricci g =ᵐ[volume] 0

/-! ### Criteria -/

/-- Smooth off the puncture. -/
def Smooth (g : Field) : Prop :=
  ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x

/-- Subpower estimates in the global chart. -/
def Bound (g : Field) : Prop :=
  ∀ j : ℕ, j ≤ 2 → ∀ δ : ℝ, 0 < δ → ∀ K : Set (V 4), IsCompact K → ∃ C : ℝ, ∀ x ∈ K, x ≠ 0 →
    (min 1 ‖x‖) ^ ((j : ℝ) + δ) * ‖iteratedFDeriv ℝ j g x‖ ≤ C

/-- Convergence with weights, through two derivatives. -/
def Weighted (f : ℕ → Field) (g : Field) : Prop :=
  ∀ j : ℕ, j ≤ 2 → ∀ δ : ℝ, 0 < δ → ∀ K : Set (V 4), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ x ∈ K, x ≠ 0 →
      (min 1 ‖x‖) ^ ((j : ℝ) + δ) *
        ‖iteratedFDeriv ℝ j (f n) x - iteratedFDeriv ℝ j g x‖ ≤ ε

end

open scoped FastInstances FastInstances.Elementwise

variable {n : ℕ}

/-! ## A subcritical majorant -/

def W (d : ℝ) (x : V n) := (min 1 ‖x‖) ^ (-d)

lemma W_nonneg (d : ℝ) (x : V n) : 0 ≤ W d x :=
  Real.rpow_nonneg (le_min zero_le_one (norm_nonneg _)) _

lemma W_add (a b : ℝ) {x : V n} (hx : x ≠ 0) :
    W (a + b) x = W a x * W b x := by
  unfold W
  rw [neg_add, Real.rpow_add (lt_min zero_lt_one (norm_pos_iff.mpr hx))]

lemma le_mul_W {a c d : ℝ} {x : V n} (hx : x ≠ 0)
    (h : (min 1 ‖x‖) ^ d * a ≤ c) :
    a ≤ c * W d x := by
  have h' := lt_min zero_lt_one (norm_pos_iff.mpr hx)
  rw [W, Real.rpow_neg h'.le, ← div_eq_mul_inv,
    le_div_iff₀' (Real.rpow_pos_of_pos h' _)]
  exact h

lemma memLp_W (hn : 0 < n) {p d : ℝ} (hp : 0 < p) (hd : p * d < n)
    {K : Set (V n)} (hK : IsCompact K) :
    MemLp (W d) (ENNReal.ofReal p) (volume.restrict K) := by
  let f (x : V n) := ‖x‖ ^ (-d)
  have hf : MemLp f (ENNReal.ofReal p) (volume.restrict K) := by
    have mf : Measurable f := measurable_id.norm.pow_const _
    apply (integrable_norm_rpow_iff mf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    have dim : Module.finrank ℝ (V n) = n := by simp [V]
    apply LocallyIntegrable.integrableOn_isCompact (μ := volume) _ hK
    apply locallyIntegrable_of_norm_le_rpow (by rw [dim]; exact hn) (C := 1)
      (α := p * d) (by rw [dim]; exact hd) _
      (mf.norm.pow_const _).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    unfold f
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (norm_nonneg x),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, neg_mul, mul_comm]
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have mw : Measurable (W d : V n → ℝ) := by unfold W; fun_prop
  apply (hf.add (memLp_const (1 : ℝ))).mono mw.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (W_nonneg d x)]
  apply le_trans _ (le_abs_self (f x + 1))
  rcases le_total 1 ‖x‖ with hx | hx
  · rw [W, min_eq_left hx, Real.one_rpow]
    exact le_add_of_nonneg_left (by unfold f; positivity)
  rw [W, min_eq_right hx]; exact le_add_of_nonneg_right zero_le_one

lemma choose_delta {p j N : ℝ} (hp : 0 < p) (hj : p * j < N) :
    ∃ δ : ℝ, 0 < δ ∧ p * (j + δ) < N := by
  obtain ⟨r, h1, h2⟩ := exists_between ((lt_div_iff₀' hp).mpr hj)
  exact ⟨r - j, sub_pos.mpr h1, by rw [add_sub_cancel]; exact (lt_div_iff₀' hp).mp h2⟩

lemma nonzero (hn : 0 < n) : ∀ᵐ x : V n, x ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  simp [ae_iff]

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

lemma small (E : Type) [NormedAddCommGroup E] (hn : 0 < n) {p d : ℝ}
    (hp : 0 < p) (hd : p * d < n) {K : Set (V n)} (hK : IsCompact K)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : V n → E,
      (∀ x ∈ K, x ≠ 0 → ‖f x‖ ≤ c * W d x) →
      eLpNorm' f p (volume.restrict K) < ε := by
  have hW := memLp_W hn hp hd hK
  obtain ⟨_, h1, h2⟩ := ENNReal.exists_pos_mul_lt hW.eLpNorm_lt_top.ne hε.ne'
  obtain ⟨c, _, hc, hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h1
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hW.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h2
  have hc₀ := ENNReal.ofReal_pos.mp hc
  refine ⟨c, hc₀, fun f hf => ?_⟩
  refine lt_of_le_of_lt (eLpNorm'_le_mul_eLpNorm'_of_ae_le_mul hW.aestronglyMeasurable ?_ hp)
    (lt_of_le_of_lt (mul_le_mul_left hc'.le _) h2)
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (nonzero hn)] with x hx hx0
  rw [← ofReal_norm, Real.enorm_of_nonneg (W_nonneg d x), ← ENNReal.ofReal_mul hc₀.le]
  exact ENNReal.ofReal_le_ofReal (hf x hx hx0)

/-- Continuous away from the puncture with growth of order j
(up to an arbitrarily small power). -/
structure Rate (j : ℝ) (f : V n → E) : Prop where
  cont (x) (hx : x ≠ 0) : ContinuousAt f x
  bound (δ : ℝ) (hδ : 0 < δ) (K : Set (V n)) (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, x ≠ 0 → ‖f x‖ ≤ c * W (j + δ) x

lemma aesm (hn : 0 < n) {f : V n → E} (hf : ∀ x, x ≠ 0 → ContinuousAt f x) :
    AEStronglyMeasurable f volume := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ x : V n, x ∈ ({0} : Set (V n))ᶜ from nonzero hn)]
  exact ContinuousOn.aestronglyMeasurable (fun x hx => (hf x hx).continuousWithinAt)
    (measurableSet_singleton _).compl

namespace Rate

variable {j p : ℝ} {f : V n → E} {K : Set (V n)}

lemma memLp (hf : Rate j f) (hn : 0 < n) (hp : 0 < p) (hj : p * j < n) (hK : IsCompact K) :
    MemLp f (ENNReal.ofReal p) (volume.restrict K) := by
  obtain ⟨δ, hδ, hd⟩ := choose_delta hp hj
  obtain ⟨c, _, hc⟩ := hf.bound δ hδ _ hK
  refine (memLp_W hn hp hd hK).of_le_mul (c := c) (aesm hn hf.cont).restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (nonzero hn)] with x hx hx0
  rw [Real.norm_of_nonneg (W_nonneg _ x)]
  exact hc x hx hx0

lemma loc (hf : Rate j f) (hn : 0 < n) (hj : j < n) : LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  simpa only [IntegrableOn, ENNReal.ofReal_one, memLp_one_iff_integrable] using
    hf.memLp hn zero_lt_one (by rwa [one_mul]) hK

lemma bilin [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {k : ℝ} {g : V n → F} (hf : Rate j f) (hg : Rate k g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Rate (j + k) (fun x => B (f x) (g x)) where
  cont x hx := (B.continuous.continuousAt.comp (hf.cont x hx)).clm_apply (hg.cont x hx)
  bound δ hδ K hK := by
    obtain ⟨a, ha, ha'⟩ := hf.bound _ (half_pos hδ) _ hK
    obtain ⟨b, hb, hb'⟩ := hg.bound _ (half_pos hδ) _ hK
    refine ⟨‖B‖ * a * b, by positivity, fun x hx hx0 => ?_⟩
    calc
      _ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (a * W (j + δ / 2) x) * (b * W (k + δ / 2) x) := by
        gcongr
        · exact mul_nonneg (norm_nonneg _) (mul_nonneg ha (W_nonneg _ _))
        · exact ha' x hx hx0
        · exact hb' x hx hx0
      _ = _ := by
        rw [show j + k + δ = (j + δ / 2) + (k + δ / 2) by rarith, W_add (j + δ / 2) _ hx0]
        rarith

lemma of_eq_add {g h : V n → E} (hg : Rate j g) (hh : Rate j h)
    (he : ∀ x, x ≠ 0 → f x = g x + h x) : Rate j f where
  cont x hx := ((hg.cont x hx).add (hh.cont x hx)).congr
    ((eventually_ne_nhds hx).mono fun y hy => (he y hy).symm)
  bound δ hδ K hK := by
    obtain ⟨a, ha, ha'⟩ := hg.bound δ hδ _ hK
    obtain ⟨b, hb, hb'⟩ := hh.bound δ hδ _ hK
    refine ⟨a + b, add_nonneg ha hb, fun x hx hx0 => ?_⟩
    rw [he x hx0, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha' x hx hx0) (hb' x hx hx0))

lemma from_bound {j : ℕ} {g : Field} (hb : Bound g) (hj : j ≤ 2) {h : V 4 → E}
    (hc : ∀ x, x ≠ 0 → ContinuousAt h x)
    (hm : ∀ x, x ≠ 0 → ‖h x‖ ≤ ‖iteratedFDeriv ℝ j g x‖) :
    Rate j h where
  cont := hc
  bound δ hδ K hK := by
    obtain ⟨c, hc'⟩ := hb _ hj δ hδ _ hK
    exact ⟨max 0 c, le_max_left _ _, fun x hx hx0 =>
      (hm x hx0).trans (le_mul_W hx0 ((hc' x hx hx0).trans (le_max_right _ _)))⟩

end Rate

lemma finite_le (k : ℕ) : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr le_top

lemma rate_pds {g : Field} (hg : Smooth g) (hb : Bound g)
    (J : List (Fin 4)) (hj : J.length ≤ 2) : Rate J.length (pds J g) :=
  Rate.from_bound hb hj
    (fun x hx => ((hg x hx).pds J (m := 0) (by rw [zero_add]; apply finite_le)).continuousAt)
    (fun x hx => norm_pds_le ((hg x hx).of_le (finite_le _)))

/-! ## Slicing -/

lemma tx_ne (t : ℝ) {x : V 3} (hx : x ≠ 0) : tx t x ≠ 0 := by
  intro he
  apply hx
  rw [← sp_tx t x, he]
  rfl

lemma W_tx (t : ℝ) {x : V 3} (hx : x ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    W d (tx t x) ≤ W d x := by
  apply Real.rpow_le_rpow_of_nonpos (lt_min zero_lt_one (norm_pos_iff.mpr hx))
    (min_le_min_left 1 ?_) (neg_nonpos.mpr hd)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    simpa using norm_le_pi_norm (tx t x) i.succ

lemma compact_tx {I : Set ℝ} (hI : IsCompact I) {K : Set (V 3)} (hK : IsCompact K) :
    IsCompact (txCLE 3 '' (I ×ˢ K)) :=
  (hI.prod hK).image (txCLE _).continuous

lemma continuous_tx (t : ℝ) : Continuous (tx t : V 3 → _) :=
  (txCLE _).continuous.comp (continuous_const.prodMk continuous_id)

namespace Rate
variable {j : ℝ} {f : V 4 → E}

lemma box (hf : Rate j f) (hj : 0 ≤ j) {δ : ℝ} (hδ : 0 < δ)
    {I : Set ℝ} (hI : IsCompact I) {K : Set (V 3)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ I, ∀ x ∈ K, x ≠ 0 → ‖f (tx t x)‖ ≤ c * W (j + δ) x := by
  obtain ⟨c, hc, hc'⟩ := hf.bound δ hδ _ (compact_tx hI hK)
  refine ⟨c, hc, fun t ht x hx hx0 => ?_⟩
  refine (hc' _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩ (tx_ne _ hx0)).trans ?_
  exact mul_le_mul_of_nonneg_left (W_tx _ hx0 (add_nonneg hj hδ.le)) hc

lemma slice (hf : Rate j f) (hj : 0 ≤ j) (t : ℝ) : Rate j (f ∘ tx t) where
  cont x hx := (hf.cont _ (tx_ne _ hx)).comp (continuous_tx t).continuousAt
  bound δ hδ K hK := by
    obtain ⟨c, hc, hc'⟩ := hf.box hj hδ (I := {t}) isCompact_singleton hK
    exact ⟨c, hc, hc' t rfl⟩

end Rate

/-! ## Strong convergence -/

lemma space_p {s : ℝ} (hs : s ∈ Ico 1 3) : 0 < s :=
  zero_lt_one.trans_le hs.1

lemma space_crit {k : ℕ} (hk : k ≤ 1) {s : ℝ} (hs : s ∈ Ico 1 3) :
    s * k < ((3 : ℕ) : ℝ) :=
  calc s * k ≤ s * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (space_p hs).le
       _ < _ := by simpa using hs.2

/-
The idea for strong convergence is domination by *small* multiples of the fixed Lᵖ
majorant; on slices this handles all times uniformly on compacta. No need for
equicontinuity hypotheses on the sequence.
-/

/-- From weighted convergence to the strong norm tests, on compacta. -/
public theorem strong {f : ℕ → Field} {g : Field} (hg : Smooth g)
    (hf : ∀ K : Set (V 4), IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K, x ≠ 0 → ContDiffAt ℝ ∞ (f m) x)
    (hw : Weighted f g) : StrongLimit f g := by
  have step (J : List (Fin 4)) (hj : J.length ≤ 2) (δ : ℝ) (hδ : 0 < δ)
      (K : Set (V 4)) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
      ∀ᶠ m in atTop, ∀ x ∈ K, x ≠ 0 →
        ‖pds J (f m) x - pds J g x‖ ≤ c * W (J.length + δ) x := by
    filter_upwards [hw _ hj δ hδ _ hK c hc, hf _ hK] with m hm hd x hx hx0
    refine (le_trans ?_ (le_mul_W hx0 (hm x hx hx0)))
    rw [pds_eq_iteratedFDeriv ((hd x hx hx0).of_le (finite_le _)),
      pds_eq_iteratedFDeriv ((hg x hx0).of_le (finite_le _)),
      ← sub_apply]
    exact norm_cmm_single_one_le _ _
  constructor
  · intro J hj p hp hcrit K hK
    have hp0 := zero_lt_one.trans_le hp
    obtain ⟨δ, hδ, hd⟩ := choose_delta hp0 hcrit
    refine tendsto_order.2 ⟨fun ε hε => (not_lt_of_ge bot_le hε).elim, fun ε hε => ?_⟩
    obtain ⟨c, hc, hc'⟩ := small (Mat 4 4) (n := 4) (by decide) hp0 (by simpa using hd) hK hε
    filter_upwards [step J hj δ hδ K hK c hc] with m hm
    exact hc' _ hm
  · intro J hj s hs I hI K hK ε hε
    obtain ⟨δ, hδ, hd⟩ := choose_delta (space_p hs) (space_crit hj hs)
    obtain ⟨c, hc, hc'⟩ := small (Mat 4 4) (by decide) (space_p hs) hd hK hε
    filter_upwards [step J (hj.trans (by decide)) δ hδ _ (compact_tx hI hK) c hc] with m hm t ht
    apply hc'
    intro x hx hx0
    exact (hm (tx t x) ⟨(t, x), ⟨ht, hx⟩, rfl⟩ (tx_ne _ hx0)).trans <|
      mul_le_mul_of_nonneg_left (W_tx _ hx0 (add_nonneg (Nat.cast_nonneg _) hδ.le)) hc.le

/-! ## Integration by parts through zero -/

/-- In dimension at least two, integrate by parts along lines missing the puncture. -/
lemma weakPD [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial (Fin n)]
    {i : Fin n} {f g : V n → E} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (hd : ∀ x, x ≠ 0 → HasLineDerivAt ℝ f (g x) x (Pi.single i 1)) :
    WeakPD i f g := by
  classical
  -- Cut out a null hyperplane containing all the problematic lines.
  obtain ⟨j, hj⟩ := exists_ne i
  let cut (f : V n → E) (x : V n) := if x j = 0 then 0 else f x
  have he (f) : f =ᵐ[volume] cut f := by
    have hh : ∀ᵐ x : V n, x j ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.pi_eval_preimage_null (i := j) (fun _ : Fin n => (volume : Measure ℝ))
        (measure_singleton 0)
    exact hh.mono fun _ hx => (ite_eq_right hx).symm
  have line (x) : HasLineDerivAt ℝ (cut f) (cut g x) x (Pi.single i 1) := by
    unfold HasLineDerivAt
    by_cases hx : x j = 0
    · simpa only [cut, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj,
        smul_zero, add_zero, hx, ite_true] using hasDerivAt_const (0 : ℝ) (0 : E)
    · simpa only [cut, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero,
        add_zero, ite_eq_right hx, HasLineDerivAt] using hd x (fun h => hx (by rw [h]; rfl))
  refine ⟨hf, hg, fun φ h hc => ?_⟩
  have replace (w : V n → ℝ) (f : V n → E) :
      ∫ x, w x • f x = ∫ x, w x • cut f x :=
    integral_congr_ae <| (he f).mono fun x hx => congrArg (w x • ·) hx
  rw [replace φ g, replace (pd i φ) f]
  have hc' : HasCompactSupport (pd i φ) := hc.fderiv_apply ℝ _
  have hf' := hf.congr (he f)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := φ) (f' := pd i φ)
    (g := cut f) (g' := cut g) (v := Pi.single i 1)
    (hf'.integrable_smul_left_of_hasCompactSupport
      (h.pd i (m := 0) (by decide)).continuous hc')
    ((hg.congr (he g)).integrable_smul_left_of_hasCompactSupport h.continuous hc)
    (hf'.integrable_smul_left_of_hasCompactSupport h.continuous hc)
    (fun x _ => (h.differentiable (by decide) x).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => line x)

/-! ## Time regularity

Dominated convergence with the spatial majorant, also for the time difference
quotient since the derivative itself has such a bound uniformly for nearby times.
-/

lemma slice_limit {K : Set (V 3)} (hK : IsCompact K)
    {p d : ℝ} (hp : 0 < p) (hd : p * d < (3 : ℕ))
    {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → V 3 → E}
    (hm : ∀ t, AEStronglyMeasurable (f t) volume)
    (c : ℝ) (hb : ∀ᶠ t in l, ∀ x ∈ K, x ≠ 0 → ‖f t x‖ ≤ c * W d x)
    (ht : ∀ x, x ≠ 0 → Tendsto (fun t => f t x) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (f t) (ENNReal.ofReal p) (volume.restrict K)) l (𝓝 0) := by
  have hz := (ENNReal.ofReal_pos.mpr hp).ne'
  have h : Tendsto (fun t => ∫⁻ x in K, ‖f t x‖ₑ ^ p) l
      (𝓝 (∫⁻ x in K, (0 : ℝ≥0∞))) := by
    apply tendsto_lintegral_filter_of_dominated_convergence' (fun x => ‖c * W d x‖ₑ ^ p)
    · exact Eventually.of_forall fun t =>
        ((hm t).restrict.enorm).pow_const _
    · filter_upwards [hb] with t hb'
      filter_upwards [ae_restrict_mem hK.measurableSet,
        ae_restrict_of_ae (nonzero (n := 3) (by decide))] with x hx hx0
      exact ENNReal.rpow_le_rpow ((enorm_le_iff_norm_le).mpr
        ((hb' x hx hx0).trans (le_abs_self _))) hp.le
    · simpa only [ENNReal.toReal_ofReal hp.le] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hz ENNReal.ofReal_ne_top
          ((memLp_W (by decide) hp hd hK).const_mul c).eLpNorm_lt_top).ne
    · apply ae_restrict_of_ae
      filter_upwards [nonzero (n := 3) (by decide)] with x hx0
      simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hp] using
        (ht x hx0).enorm.ennrpow_const p
  have form (t : ℝ) := eLpNorm_eq_lintegral_rpow_enorm_toReal hz
    ENNReal.ofReal_ne_top ((hm t).restrict (s := K))
  simp_rw [form, ENNReal.toReal_ofReal hp.le]
  simpa only [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
    h.ennrpow_const (1 / p)

lemma Rate.slice_aesm {j : ℝ} {f : V 4 → E} (hf : Rate j f) (t : ℝ) :
    AEStronglyMeasurable (f ∘ tx t) volume :=
  aesm (by decide) fun _ hx => (hf.cont _ (tx_ne _ hx)).comp (continuous_tx _).continuousAt

lemma cont_time {j : ℝ} {f : V 4 → E} (hf : Rate j f) (hj : 0 ≤ j)
    {p : ℝ} (hp : 0 < p) (h : p * j < (3 : ℕ))
    (t : ℝ) {K : Set (V 3)} (hK : IsCompact K) :
    Tendsto (fun t' => eLpNorm ((f ∘ tx t') - (f ∘ tx t))
      (ENNReal.ofReal p) (volume.restrict K)) (𝓝 t) (𝓝 0) := by
  obtain ⟨δ, hδ, hd⟩ := choose_delta hp h
  obtain ⟨I, hI, hn⟩ := exists_compact_mem_nhds t
  obtain ⟨c, _, hb⟩ := hf.box hj hδ hI hK
  apply slice_limit hK hp hd (fun _ => (hf.slice_aesm _).sub (hf.slice_aesm _)) (c + c)
  · filter_upwards [hn] with t' ht' x hx hx0
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add (hb _ ht' _ hx hx0)
      (hb _ (mem_of_mem_nhds hn) _ hx hx0))
  · intro x hx
    have hx' : Continuous (fun t => tx t x) :=
      (txCLE _).continuous.comp (continuous_id.prodMk continuous_const)
    have hy : Tendsto (fun t' => f (tx t' x)) (𝓝 t) (𝓝 (f (tx t x))) :=
      (hf.cont _ (tx_ne _ hx)).tendsto.comp (hx'.tendsto t)
    exact tendsto_sub_nhds_zero_iff.mpr hy

lemma deriv_tx (x : V 3) (t : ℝ) :
    HasDerivAt (fun t => tx t x) (Pi.single 0 1) t := by
  rw [show Pi.single 0 1 = tx 1 (0 : V 3) from (by ext i; cases i using Fin.cases <;> simp)]
  exact (txCLE 3).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma deriv_time [NormedSpace ℝ E] {f : V 4 → E}
    (hf : Rate 0 f) (hd : Rate 1 (pd 0 f)) (hf' : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x)
    {p : ℝ} (hp : p ∈ Ico 1 3)
    (t : ℝ) {K : Set (V 3)} (hK : IsCompact K) :
    Tendsto (fun t' => eLpNorm ((t' - t)⁻¹ • ((f ∘ tx t') - (f ∘ tx t)) - (pd 0 f ∘ tx t))
      (ENNReal.ofReal p) (volume.restrict K)) (𝓝[≠] t) (𝓝 0) := by
  have hd' (x) (hx : x ≠ 0) (u) :
      HasDerivAt (fun t' => f (tx t' x)) (pd 0 f (tx u x)) u :=
    (hf' _ (tx_ne u hx)).hasFDerivAt.comp_hasDerivAt u (deriv_tx x u)
  obtain ⟨δ, hδ, h⟩ := choose_delta (space_p hp)
    (show p * 1 < (3 : ℕ) by simpa using hp.2)
  let I := Metric.closedBall t 1
  have hn : I ∈ 𝓝 t := Metric.closedBall_mem_nhds _ zero_lt_one
  have ht := mem_of_mem_nhds hn
  obtain ⟨c, _, hb⟩ := hd.box zero_le_one hδ
    (show IsCompact I from isCompact_closedBall _ _) hK
  refine slice_limit hK (space_p hp) h (fun _ =>
    (((hf.slice_aesm _).sub (hf.slice_aesm _)).const_smul _).sub (hd.slice_aesm _)) (c + c) ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin]
      with t' ht' hne x hx hx0
    rw [add_mul]
    refine (norm_sub_le ..).trans (add_le_add ?_ (hb _ ht _ hx hx0))
    rw [Pi.smul_apply, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (show t' ≠ t from hne))), mul_comm]
    exact (convex_closedBall t 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd' x hx0 u).hasDerivWithinAt)
      (fun u hu => hb u hu x hx hx0) ht ht'
  · intro x hx
    have hs : Tendsto (fun t' => (t' - t)⁻¹ • (f (tx t' x) - f (tx t x)))
        (𝓝[≠] t) (𝓝 (pd 0 f (tx t x))) :=
      (hd' x hx t).tendsto_slope.congr (slope_def_module (fun t' => f (tx t' x)) t)
    exact tendsto_sub_nhds_zero_iff.mpr hs

/-! ## Regularity through the puncture -/

lemma rate_zero {g : Field} (hg : Smooth g) (hb : Bound g) : Rate 0 g := by
  simpa using rate_pds hg hb [] (by decide)

lemma rate_one {g : Field} (hg : Smooth g) (hb : Bound g) (i) : Rate 1 (pd i g) := by
  simpa only [List.length_singleton, Nat.cast_one, pds_cons, pds_nil]
    using rate_pds hg hb [i] (by simp)

lemma shift (t r : ℝ) (x : V 3) (i : Fin 3) :
    tx t (x + r • Pi.single i 1) = tx t x + r • Pi.single i.succ 1 := by
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Pi.single_apply]

/-- Regularity through the puncture from subpower estimates. -/
public theorem regular {g : Field} (hg : Smooth g) (hb : Bound g) : Regular g := by
  have h0 := rate_zero hg hb
  have h1 := rate_one hg hb
  have hg' x hx := (hg x hx).differentiableAt (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact weakPD (h0.loc (by decide) (by norm_num)) ((h1 _).loc (by decide) (by norm_num))
      fun x hx => (hg' x hx).hasFDerivAt.hasLineDerivAt _
  · intro i j
    have h2 : Rate 2 (pd i (pd j g)) := by
      simpa only [pds_cons, pds_nil, show [i, j].length = 2 from rfl, Nat.cast_ofNat]
        using rate_pds hg hb [i, j] (by simp)
    exact weakPD ((h1 _).loc (by decide) (by norm_num)) (h2.loc (by decide) (by norm_num))
      fun x hx =>
        let h := (hg x hx).pd j (m := 1) (by decide)
        (h.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt _
  · intro t i
    refine weakPD ((h0.slice le_rfl t).loc (by decide) (by norm_num))
      (((h1 _).slice zero_le_one t).loc (by decide) (by norm_num)) ?_
    intro x hx
    simp only [HasLineDerivAt, Function.comp_apply, shift]
    exact (hg' _ (tx_ne t hx)).hasFDerivAt.hasLineDerivAt _
  · exact fun J hj _ hp hc _ hK => (rate_pds hg hb J hj).memLp (by decide)
      (zero_lt_one.trans_le hp) (by simpa using hc) hK
  · exact fun J hj _ hs t _ hK =>
      ((rate_pds hg hb J (hj.trans (by decide))).slice (Nat.cast_nonneg _) t).memLp
        (by decide) (space_p hs) (space_crit hj hs) hK
  · exact fun J hj _ hs t _ hK =>
      cont_time (rate_pds hg hb J (hj.trans (by decide))) (Nat.cast_nonneg _)
        (space_p hs) (space_crit hj hs) t hK
  · exact fun _ hs t _ hK => deriv_time h0 (h1 _) hg' hs t hK

/-! ## Connection and weak Ricci -/

def upgrade [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (b : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  let L : (F →ₗ[ℝ] G) →ₗ[ℝ] F →L[ℝ] G := LinearMap.toContinuousLinearMap.toLinearMap
  LinearMap.toContinuousLinearMap (L.comp b)

def christSymbol : Mat 4 4 →L[ℝ] (V 4 →L[ℝ] Mat 4 4) →L[ℝ] T3 4 := by
  refine upgrade
    (LinearMap.mk₂ ℝ (fun a d i j k =>
      2⁻¹ * ∑ l, a i l *
        (d (Pi.single j 1) k l + d (Pi.single k 1) j l - d (Pi.single l 1) j k))
      ?_ ?_ ?_ ?_)
  all_goals
    intros
    funext i j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      add_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rarith

lemma christ_apply (g : Field) :
    Coord.christ g = fun x => christSymbol (g x)⁻¹ (fderiv ℝ g x) := rfl

lemma weak_product [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G)
    (i : Fin 4) {f : V 4 → E} {g : V 4 → F}
    (hf : Rate 0 f) (hg : Rate 1 g) (hf' : Rate 1 (pd i f)) (hg' : Rate 2 (pd i g))
    (df : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x)
    (dg : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x) :
    WeakPD i (fun x => B (f x) (g x)) (pd i (fun x => B (f x) (g x))) := by
  let h x := B (f x) (g x)
  have hd x hx := B.hasFDerivAt_of_bilinear (df x hx).hasFDerivAt (dg x hx).hasFDerivAt
  have h' : Rate 2 (pd i h) := by
    have h1 := hf.bilin hg' B
    have h2 := hf'.bilin hg B
    rw [zero_add] at h1
    rw [one_add_one_eq_two] at h2
    apply Rate.of_eq_add h1 h2
    intro x hx
    dsimp only [pd, h]
    rw [(hd x hx).fderiv]
    rfl
  exact weakPD ((hf.bilin hg B).loc (by decide) (by norm_num)) (h'.loc (by decide) (by norm_num))
    fun x hx => (hd x hx).differentiableAt.hasFDerivAt.hasLineDerivAt _

/-- No defect measure in the vacuum equation when filling the puncture.
The Christoffels are bilinear in the inverse metric and first metric derivatives;
the pointwise growth rates suffice even after another derivative. -/
public theorem weak {g : Field} (hg : Smooth g) (hb : Bound g)
    (hgi : Smooth (fun x => (g x)⁻¹)) (hbi : Bound (fun x => (g x)⁻¹))
    (hr : ∀ x, x ≠ 0 → Coord.ricci g x = 0) : WeakVacuum g := by
  have hd x hx := (hg x hx).fderiv_right (m := 1) (by decide)
  have hu := rate_zero hgi hbi
  have hv : Rate 1 (fderiv ℝ g) := by
    rw [← Nat.cast_one]
    exact Rate.from_bound hb (by decide) (fun x hx => (hd x hx).continuousAt)
      (fun _ _ => (norm_iteratedFDeriv_one _).symm.le)
  have hv' (i) : Rate 2 (pd i (fderiv ℝ g)) := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num]
    apply Rate.from_bound hb le_rfl
    · exact fun x hx => ((hd x hx).pd i (m := 0) (by decide)).continuousAt
    · intro x hx
      rw [← norm_iteratedFDeriv_fderiv (n := 1)]
      exact norm_pds_le (l := [i]) (by simpa using hd x hx)
  have hz : Coord.ricci g =ᵐ[volume] 0 :=
    (nonzero (n := 4) (by decide)).mono fun x hx => hr x hx
  refine ⟨(regular hg hb).weak, ?_, ?_, locallyIntegrable_zero.congr hz.symm, hz⟩
  · rw [christ_apply]
    exact fun i => weak_product _ i hu hv (rate_one hgi hbi _) (hv' i)
      (fun x hx => (hgi x hx).differentiableAt (by decide))
      (fun x hx => (hd x hx).differentiableAt one_ne_zero)
  · intro K hK
    rw [christ_apply, ← ENNReal.ofReal_ofNat]
    exact (hu.bilin hv _).memLp (by decide) zero_lt_two (by norm_num) hK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Bulk
