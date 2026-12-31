module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.Thickening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Topology.Metrizable.ContinuousMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth approximation by rational trigonometric polynomials

Used both for analytic data and elementary hardware dictionaries. The argument works in
any dimension, with or without periods, without derivative loss; the frequencies may range
over any additive subgroup.

1. C⁰ approximation by real polynomials in the generators via Stone–Weierstrass.
2. Smooth approximation via ordinary compactly supported convolution, which preserves
   trigonometric polynomials. More explicitly:
   * Smoothing the target approaches it in the Cᵏ sense by joint regularity through zero
     scale (as in our PDE mollification argument).
   * At a fixed nonzero scale we have continuity from C⁰ to smooth: locally represent the
     convolution using a smooth map to C(K, ℝ) and integration on K.
   * Diagonalize.
3. Replace coefficients by rationals.
4. On rectangular periods (`Per`), `exists_patch` gives simultaneous support control.
   Use Stone–Weierstrass a second time to build elementary smooth mask functions,
   then multiply.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Approx

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open Set _root_.Filter Topology
open scoped ContDiff

variable {n : ℕ} {G : AddSubgroup (V n)}
variable {f g : V n → ℝ}

public inductive Trig (G : AddSubgroup (V n)) : (V n → ℝ) → Prop where
  | cos (q : ℚ) (w : V n) (hw : w ∈ G) : Trig G (fun x => q * Real.cos (w ⬝ᵥ x))
  | sin (q : ℚ) (w : V n) (hw : w ∈ G) : Trig G (fun x => q * Real.sin (w ⬝ᵥ x))
  | add {f g : V n → ℝ} (hf : Trig G f) (hg : Trig G g) : Trig G (f + g)

inductive TrigR (G : AddSubgroup (V n)) : (V n → ℝ) → Prop where
  | cos (a : ℝ) (w : V n) (hw : w ∈ G) : TrigR G (fun x => a * Real.cos (w ⬝ᵥ x))
  | sin (a : ℝ) (w : V n) (hw : w ∈ G) : TrigR G (fun x => a * Real.sin (w ⬝ᵥ x))
  | add {f g : V n → ℝ} (hf : TrigR G f) (hg : TrigR G g) : TrigR G (f + g)

theorem Trig.real (h : Trig G f) : TrigR G f := by
  induction h <;> constructor <;> assumption

theorem dot_smooth (w : V n) : ContDiff ℝ ∞ (fun x => w ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

theorem TrigR.smooth (h : TrigR G f) : ContDiff ℝ ∞ f := by
  induction h with
  | cos => exact contDiff_const.mul (dot_smooth _).cos
  | sin => exact contDiff_const.mul (dot_smooth _).sin
  | add _ _ hf hg => exact hf.add hg

public theorem Trig.smooth (h : Trig G f) : ContDiff ℝ ∞ f := h.real.smooth

theorem TrigR.const (a : ℝ) : TrigR G (fun _ => a) := by
  simpa using TrigR.cos a 0 (zero_mem G)

public theorem Trig.zero (G : AddSubgroup (V n)) : Trig G 0 := by
  change Trig G (fun _ => 0)
  simpa using Trig.cos 0 0 (zero_mem G)

theorem TrigR.mul (hf : TrigR G f) (hg : TrigR G g) : TrigR G (f * g) := by
  induction hf with
  | add _ _ hf hg => rw [add_mul]; exact hf.add hg
  | cos a w hw =>
    induction hg with
    | add _ _ h h' => rw [mul_add]; exact h.add h'
    | cos b v hv =>
      convert (TrigR.cos (a * b / 2) (w + v) (add_mem hw hv)).add
        (TrigR.cos (a * b / 2) (w - v) (sub_mem hw hv)) using 1
      ext
      simp only [Pi.mul_apply, Pi.add_apply, add_dotProduct, sub_dotProduct,
        Real.cos_add, Real.cos_sub]
      ring
    | sin b v hv =>
      convert (TrigR.sin (a * b / 2) (w + v) (add_mem hw hv)).add
        (TrigR.sin (-(a * b / 2)) (w - v) (sub_mem hw hv)) using 1
      ext
      simp only [Pi.mul_apply, Pi.add_apply, add_dotProduct, sub_dotProduct,
        Real.sin_add, Real.sin_sub]
      ring
  | sin a w hw =>
    induction hg with
    | add _ _ h h' => rw [mul_add]; exact h.add h'
    | cos b v hv =>
      convert (TrigR.sin (a * b / 2) (w + v) (add_mem hw hv)).add
        (TrigR.sin (a * b / 2) (w - v) (sub_mem hw hv)) using 1
      ext
      simp only [Pi.mul_apply, Pi.add_apply, add_dotProduct, sub_dotProduct,
        Real.sin_add, Real.sin_sub]
      ring
    | sin b v hv =>
      convert (TrigR.cos (-(a * b / 2)) (w + v) (add_mem hw hv)).add
        (TrigR.cos (a * b / 2) (w - v) (sub_mem hw hv)) using 1
      ext
      simp only [Pi.mul_apply, Pi.add_apply, add_dotProduct, sub_dotProduct,
        Real.cos_add, Real.cos_sub]
      ring

@[expose] public def Invariant (G : AddSubgroup (V n)) (f : V n → ℝ) : Prop :=
  ∀ x y, (∀ w ∈ G, Real.cos (w ⬝ᵥ x) = Real.cos (w ⬝ᵥ y) ∧
    Real.sin (w ⬝ᵥ x) = Real.sin (w ⬝ᵥ y)) → f x = f y

theorem TrigR.invariant (h : TrigR G f) : Invariant G f := by
  intro x y hxy
  induction h with
  | cos a w hw => simp only [(hxy w hw).1]
  | sin a w hw => simp only [(hxy w hw).2]
  | add _ _ hf hg => exact congrArg₂ (· + ·) hf hg

public theorem Trig.invariant (h : Trig G f) : Invariant G f := h.real.invariant

/-! ## Continuous approximation -/

theorem smooth_approx_C0 (hf : Continuous f) (hi : Invariant G f)
    {K : Set (V n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, TrigR G g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ι := {g // TrigR G g}
  let ev (x : K) (i : ι) : ℝ := i.1 x
  have hc : Continuous ev :=
    continuous_pi fun i => i.2.smooth.continuous.comp continuous_subtype_val
  let : CompactSpace (range ev) := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let p : C(K, range ev) := ⟨rangeFactorization ev, hc.subtype_mk _⟩
  have hp : IsQuotientMap p :=
    p.continuous.isClosedMap.isQuotientMap p.continuous rangeFactorization_surjective
  let fK : C(K, ℝ) := ⟨_, hf.comp continuous_subtype_val⟩
  have hh : Function.FactorsThrough fK p := by
    intro x y e
    have eh {g} (hg : TrigR G g) : g x = g y :=
      congrFun (congrArg Subtype.val e) (⟨g, hg⟩ : ι)
    exact hi _ _ fun w hw =>
      ⟨by simpa using eh (.cos 1 w hw), by simpa using eh (.sin 1 w hw)⟩
  let S : Subalgebra ℝ C(range ev, ℝ) :=
    { carrier := {g | ∃ f, TrigR G f ∧ ∀ x : K, g (p x) = f x}
      add_mem' := by
        rintro _ _ ⟨_, h, he⟩ ⟨_, h', he'⟩
        exact ⟨_, h.add h', fun x => congrArg₂ (· + ·) (he x) (he' x)⟩
      mul_mem' := by
        rintro _ _ ⟨_, h, he⟩ ⟨_, h', he'⟩
        exact ⟨_, h.mul h', fun x => congrArg₂ (· * ·) (he x) (he' x)⟩
      algebraMap_mem' := fun r => ⟨_, TrigR.const r, fun _ => rfl⟩ }
  have hs : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i :=
      not_forall.mp (fun e => hxy (Subtype.ext (funext e)))
    let g : C(range ev, ℝ) := ⟨_, (continuous_apply i).comp continuous_subtype_val⟩
    exact ⟨_, ⟨g, ⟨_, i.2, fun _ => rfl⟩, rfl⟩, hi⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    S hs _ (hp.lift fK hh).continuous ε hε
  obtain ⟨t, ht, he⟩ := g.2
  refine ⟨t, ht, fun x hx => ?_⟩
  have he' : hp.lift fK hh (p ⟨x, hx⟩) = f x :=
    DFunLike.congr_fun (hp.lift_comp fK hh) ⟨x, hx⟩
  specialize hg (p ⟨x, hx⟩)
  rwa [he, he'] at hg

section Jet

-- Diagonal trick by embedding all ordinary derivatives in C⁰ spaces.

variable {k : ℕ∞ω} {h : ℕ → V n → ℝ}

abbrev Jets (n : ℕ) (k : ℕ∞ω) :=
  (i : {i : ℕ // i ≤ k}) → C(V n, (V n [×(i : ℕ)]→L[ℝ] ℝ))

def jets (hf : ContDiff ℝ k f) : Jets n k := fun i => ⟨_, hf.continuous_iteratedFDeriv i.2⟩

theorem jets_iff (hf : ContDiff ℝ k f) (hh : ∀ m, ContDiff ℝ k (h m)) :
    Tendsto (fun m => jets (hh m)) atTop (𝓝 (jets hf)) ↔ TendsCOn k atTop h f univ := by
  simp only [tendsto_pi_nhds, ContinuousMap.tendsto_iff_eval]
  exact ⟨fun h x _ => ⟨hf.contDiffAt, fun hi _ =>
    .of_forall fun z => ((hh z.1).of_le hi).contDiffAt, fun i hi => h ⟨i, hi⟩ x⟩,
    fun h i x => (h x (mem_univ _)).tendsto_jet i.1 i.2⟩

def Approximable (k : ℕ∞ω) (G : AddSubgroup (V n)) (f : V n → ℝ) : Prop :=
  ∃ h : ℕ → _, (∀ m, Trig G (h m)) ∧ TendsCOn k atTop h f univ

theorem approximable_limit (hk : k ≤ ∞) (hl : TendsCOn k atTop h f univ)
    (ha : ∀ m, Approximable k G (h m)) : Approximable k G f := by
  have hf : ContDiff ℝ k f :=
    contDiff_iff_contDiffAt.mpr fun x => (hl x (mem_univ _)).contDiffAt
  choose p hp hp' using ha
  have hh (m) : ContDiff ℝ k (h m) :=
    contDiff_iff_contDiffAt.mpr fun x => (hp' m x (mem_univ _)).contDiffAt
  let j (q : {q // Trig G q}) : Jets n k := jets (q.2.smooth.of_le hk)
  have hf' : jets hf ∈ closure (range j) :=
    isClosed_closure.mem_of_tendsto ((jets_iff hf hh).mpr hl) <|
      .of_forall fun m => mem_closure_iff_seq_limit.mpr
        ⟨fun i => j ⟨_, hp m i⟩, fun _ => mem_range_self _,
          (jets_iff (hh m) (fun i => (hp m i).smooth.of_le hk)).mpr (hp' m)⟩
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hf'
  choose p hp using hs
  exact ⟨fun i => (p i).1, fun i => (p i).2, (jets_iff hf (fun i =>
    (p i).2.smooth.of_le hk)).mp (ht.congr fun i => (hp i).symm)⟩

theorem TrigR.approximable (hk : k ≤ ∞) (hf : TrigR G f) : Approximable k G f := by
  induction hf with
  | cos a w hw =>
    obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto a
    exact ⟨_, fun i => Trig.cos (q i) w hw, fun _ _ =>
      (tendsCAt_const hq).mul ((dot_smooth w).cos.of_le hk).contDiffAt.tendsCAt⟩
  | sin a w hw =>
    obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto a
    exact ⟨_, fun i => Trig.sin (q i) w hw, fun _ _ =>
      (tendsCAt_const hq).mul ((dot_smooth w).sin.of_le hk).contDiffAt.tendsCAt⟩
  | add _ _ h h' =>
    obtain ⟨_, hf, hf'⟩ := h
    obtain ⟨_, hg, hg'⟩ := h'
    exact ⟨_, fun i => (hf i).add (hg i), fun x hx => (hf' x hx).add (hg' x hx)⟩

end Jet
open MeasureTheory

/-! ## Smoothing via a fixed kernel -/

open scoped FastInstances

def weight : V n → ℝ := (default : ContDiffBump (0 : V n)).normed volume

theorem smooth_weight : ContDiff ℝ ∞ (weight (n := n)) :=
  ContDiffBump.contDiff_normed _

theorem compact_weight : HasCompactSupport (weight (n := n)) :=
  ContDiffBump.hasCompactSupport_normed _

def conv (s : ℝ) (f : V n → ℝ) (x : V n) : ℝ :=
  ∫ y, weight y * f (x - s • y)

theorem conv_zero : conv 0 f = f := by
  ext x
  simp only [conv, zero_smul, sub_zero]
  exact ContDiffBump.integral_normed_smul ..

def integrate (K : Set (V n)) [CompactSpace K] : C(K, ℝ) →L[ℝ] ℝ := by
  let μ : Measure K := Measure.comap Subtype.val volume
  have hm : IsFiniteMeasure μ := by
    constructor
    have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
    simp [μ, (MeasurableEmbedding.subtype_coe hk.measurableSet).comap_apply, hk.measure_lt_top]
  have hi (f : C(K, ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_smul c _ }
  refine L.mkContinuous (μ.real (univ : Set K)) fun f => ?_
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)

theorem integrate_eq {K : Set (V n)} [CompactSpace K]
    (p : C(K, ℝ)) (v : V n → ℝ) (he : ∀ y : K, p y = v y) (hn : ∀ y ∉ K, v y = 0) :
    integrate K p = ∫ y, v y := by
  change ∫ y, p y ∂(Measure.comap Subtype.val volume) = _
  simp_rw [he]
  rw [integral_subtype_comap (isCompact_iff_compactSpace.mpr inferInstance).measurableSet v]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hn

variable {k : ℕ∞ω}

theorem tends_conv (hk : k ≤ ∞) (hf : ContDiff ℝ k f)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    TendsCOn k atTop (fun i => conv (s i) f) f univ := by
  let K := tsupport (weight (n := n))
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact_weight
  let γ : C(K, V n) := ⟨_, continuous_subtype_val⟩
  let r (v : ℝ) (z : V n × V n) := weight z.2 * f (z.1 - v • z.2)
  have he (v) (x : V n) :
      integrate K (ContinuousMap.mkD (fun y => r v (x, γ y)) 0) = conv v f x := by
    refine integrate_eq _ _ (fun y => ?_) (fun y hy => ?_)
    · have hc : Continuous (fun y => r v (x, γ y)) :=
        (smooth_weight.continuous.comp γ.continuous).mul
          (hf.continuous.comp
            (continuous_const.sub ((continuous_const (y := v)).smul γ.continuous)))
      rw [ContinuousMap.mkD_of_continuous hc]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  intro x _
  have h (z) : TendsCAt k atTop (fun i => r (s i)) (r 0) z :=
    ((smooth_weight.of_le hk).comp contDiff_snd).contDiffAt.tendsCAt.mul <|
      (contDiffAt_fst.tendsCAt.sub ((tendsCAt_const hs).smul contDiffAt_snd.tendsCAt)).andThen
        hf.contDiffAt.tendsCAt
  have hw : k ≠ ω := (hk.trans_lt (by simp)).ne
  exact ((TendsCAt.mkD (γ := γ) (fun _ => h _) hw).clm (integrate K)).congr
    (.of_forall fun z => he _ _) (.of_forall fun y => (he 0 y).trans (congrFun conv_zero _))

theorem conv_change {s : ℝ} (hs : s ≠ 0) (x : V n) :
    conv s f x = ∫ y, weight (s⁻¹ • x - y) * f (s • y) := by
  unfold conv
  rw [← integral_sub_left_eq_self _ _ (s⁻¹ • x)]
  simp_rw [smul_sub, smul_inv_smul₀ hs, sub_sub_cancel]

theorem tends_conv_fixed {f : C(V n, ℝ)} {g : ℕ → C(V n, ℝ)}
    (hg : Tendsto g atTop (𝓝 f)) {s : ℝ} (hs : s ≠ 0) :
    TendsCOn ∞ atTop (fun i => conv s (g i)) (conv s f) univ := by
  intro x _
  let K := (fun z : V n × V n => s⁻¹ • z.1 - z.2) ''
    (Metric.closedBall x 1 ×ˢ tsupport weight)
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (((isCompact_closedBall _ _).prod compact_weight).image (by fun_prop))
  let γ : C(K, V n) := ⟨_, continuous_subtype_val⟩
  let u : C(K, V n) := ⟨_, continuous_const (y := s) |>.smul γ.continuous⟩
  have hu : Tendsto (fun i => (g i).comp u) atTop (𝓝 (f.comp u)) :=
    ContinuousMap.tendsto_iff_eval.mpr fun _ => (hg.comp tendsto_fst).eval
      (u.continuous.continuousAt.tendsto.comp tendsto_snd)
  let p (z : V n × V n) := weight (s⁻¹ • z.1 - z.2)
  have hp : ContDiff ℝ ∞ p := smooth_weight.comp (by fun_prop)
  have he (f : C(V n, ℝ)) {z : V n} (hz : z ∈ Metric.closedBall x 1) :
      integrate K (ContinuousMap.mkD (fun y => p (z, γ y)) 0 * f.comp u) = conv s f z := by
    have hc : Continuous (fun y => p (z, γ y)) :=
      hp.continuous.comp (continuous_const.prodMk γ.continuous)
    rw [conv_change hs, ContinuousMap.mkD_of_continuous hc]
    refine integrate_eq _ _ (fun _ => rfl) fun y hy => ?_
    have hv : s⁻¹ • z - y ∉ tsupport weight := fun hv =>
      hy ⟨(z, s⁻¹ • z - y), ⟨hz, hv⟩, sub_sub_cancel _ _⟩
    rw [image_eq_zero_of_notMem_tsupport hv, zero_mul]
  have hK : ∀ᶠ z in 𝓝 x, z ∈ Metric.closedBall x 1 := Metric.closedBall_mem_nhds x zero_lt_one
  exact (((TendsCAt.mkD (γ := γ) (fun _ => hp.contDiffAt.tendsCAt) (by simp)).mul
    (tendsCAt_const hu)).clm (integrate K)).congr
      ((tendsto_snd.eventually hK).mono fun _ hz => he _ hz) (hK.mono fun _ => he _)

theorem ing (hf : Continuous f) : Integrable (fun y => weight y * f y) :=
  (smooth_weight.continuous.mul hf).integrable_of_hasCompactSupport compact_weight.mul_right

theorem conv_split {s : ℝ} {w : V n} (hw : w ∈ G) {u v : V n → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x y, f (x - s • y) = u y * Real.cos (w ⬝ᵥ x) + v y * Real.sin (w ⬝ᵥ x)) :
    TrigR G (conv s f) := by
  convert (TrigR.cos (∫ y, weight y * u y) w hw).add
    (TrigR.sin (∫ y, weight y * v y) w hw) using 1
  funext x
  rw [Pi.add_apply]
  dsimp only [conv]
  simp_rw [he, mul_add, ← mul_assoc]
  rw [integral_add ((ing hu).mul_const _) ((ing hv).mul_const _),
    integral_mul_const, integral_mul_const]

theorem TrigR.conv_closed (h : TrigR G f) (s : ℝ) : TrigR G (conv s f) := by
  have hc (w : V n) : Continuous (fun y => w ⬝ᵥ (s • y)) :=
    (dot_smooth w).continuous.comp (by fun_prop)
  induction h with
  | cos a w hw =>
    refine conv_split hw ((Real.continuous_cos.comp (hc w)).const_mul a)
      ((Real.continuous_sin.comp (hc w)).const_mul a) fun x y => ?_
    rw [dotProduct_sub, Real.cos_sub]
    simp only [Function.comp_apply]; ring
  | sin a w hw =>
    refine conv_split hw ((Real.continuous_sin.comp (hc w)).const_mul (-a))
      ((Real.continuous_cos.comp (hc w)).const_mul a) fun x y => ?_
    rw [dotProduct_sub, Real.sin_sub]
    simp only [Function.comp_apply]; ring
  | add hf hg hf' hg' =>
    convert hf'.add hg' using 1
    ext x
    simp only [conv, Pi.add_apply, mul_add]
    exact integral_add (ing (hf.smooth.continuous.comp (by fun_prop)))
      (ing (hg.smooth.continuous.comp (by fun_prop)))

public theorem exists_trig (hk : k ≤ ∞) (hf : ContDiff ℝ k f) (hi : Invariant G f) :
    ∃ g : ℕ → _, (∀ m, Trig G (g m)) ∧ TendsCOn k atTop g f univ := by
  let s (i : ℕ) := 1 / ((i:ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i) : 0 < s i := by unfold s; positivity
  choose t ht he using fun (i : ℕ) => smooth_approx_C0 hf.continuous hi
    (isCompact_closedBall 0 i) (hp i)
  let g (i) : C(V n, ℝ) := ⟨_, (ht i).smooth.continuous⟩
  have hg : Tendsto g atTop (𝓝 ⟨_, hf.continuous⟩) := by
    rw [ContinuousMap.tendsto_iff_eval]
    intro x
    have hd : Tendsto (fun z : ℕ × V n => t z.1 z.2 - f z.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hs.comp tendsto_fst)
      filter_upwards [(tendsto_snd.eventually ((continuous_norm.tendsto x).eventually
        (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 from lt_add_one _)))),
        tendsto_fst.eventually (tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (‖x‖ + 1)))] with z hz hz'
      exact (he _ _ (mem_closedBall_zero_iff.mpr (le_trans (le_of_lt hz) hz'))).le
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using!
      hd.add ((hf.continuous.tendsto x).comp tendsto_snd)
  refine approximable_limit hk (tends_conv hk hf hs) fun i =>
    approximable_limit hk (fun x hx => (tends_conv_fixed hg (hp i).ne' x hx).of_le hk)
      (fun j => ((ht j).conv_closed _).approximable hk)

/-! ## Prescribed periods -/

open scoped Real

variable {p : V n}

@[expose] public def freq (p : V n) : AddSubgroup (V n) where
  carrier := {w | ∀ i, ∃ z : ℤ, w i = z * (2 * π / p i)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro _ _ h h' i
    obtain ⟨z, hz⟩ := h i
    obtain ⟨z', hz'⟩ := h' i
    exact ⟨z + z', by simp [hz, hz', add_mul]⟩
  neg_mem' := by
    intro _ h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨-z, by simp [hz]⟩

@[expose] public def shift (p : V n) (z : Fin n → ℤ) : V n := fun i => z i * p i

public theorem shift_neg (p : V n) (z) : shift p (-z) = -shift p z := by
  ext; simp [shift]

@[expose] public def Per {α : Type*} (p : V n) (u : V n → α) : Prop :=
  ∀ x z, u (x + shift p z) = u x

public theorem Per.sub_shift {α : Type*} {u : V n → α} (h : Per p u) (x) (z) :
    u (x - shift p z) = u x := by rw [sub_eq_add_neg, ← shift_neg, h _ _]

public theorem Per.sub {E : Type*} [Sub E] {u v : V n → E}
    (hu : Per p u) (hv : Per p v) : Per p (u - v) :=
  fun _ _ => congrArg₂ (· - ·) (hu ..) (hv ..)

public theorem Per.comp {α β : Type*} {u : V n → α} (h : Per p u) (v : α → β) :
    Per p (v ∘ u) := fun _ _ => congrArg v (h ..)

public theorem Per.invariant (h : Per p f) (hp : ∀ i, 0 < p i) :
    Invariant (freq p) f := by
  intro x y hxy
  have he (i) : ∃ z : ℤ, y i + z * p i = x i := by
    let w : V n := Pi.single i (2 * π / p i)
    have hw : w ∈ freq p := by
      intro j
      by_cases hij : i = j
      · subst j; exact ⟨1, by simp [w]⟩
      · exact ⟨0, by simp [w, Ne.symm hij]⟩
    have hz : Real.cos (w ⬝ᵥ x - w ⬝ᵥ y) = 1 := by
      rw [Real.cos_sub, (hxy w hw).1, (hxy w hw).2, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hz
    refine ⟨z, ?_⟩
    dsimp [w] at hz
    rw [single_dotProduct, single_dotProduct, ← mul_sub, div_mul_eq_mul_div] at hz
    have h0 := (eq_div_iff (hp i).ne').mp hz
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linear_combination h0
  choose z hz using he
  rw [← h y z, show y + shift p z = x from funext hz]

public theorem Invariant.per (h : Invariant (freq p) f) (hp : ∀ i, 0 < p i) :
    Per p f := by
  intro x z
  apply h
  intro w hw
  choose q hq using hw
  have he : w ⬝ᵥ shift p z = (↑(∑ i, q i * z i) : ℝ) * (2 * π) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq i, shift, Int.cast_mul]
    have hpi := hp i
    field_simp
  rw [dotProduct_add, he]
  exact ⟨Real.cos_add_int_mul_two_pi .., Real.sin_add_int_mul_two_pi ..⟩

public theorem Trig.per (h : Trig (freq p) f) (hp : ∀ i, 0 < p i) : Per p f :=
  h.invariant.per hp

public theorem exists_shift (hp : ∀ i, 0 < p i) (x : V n) :
    ∃ z, x + shift p z ∈ Icc (-(fun i => p i / 2)) (fun i => p i / 2) := by
  have he (i) := existsUnique_add_zsmul_mem_Ico (hp i) (x i) (-(p i / 2))
  choose z hz using fun i => (he i).exists
  simp only [zsmul_eq_mul, show ∀ x : ℝ, -(x/2) + x = x/2 by intro; ring] at hz
  exact ⟨z, fun i => (hz i).1, fun i => (hz i).2.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V n → E}

public theorem Per.jnorm_per (h : Per p u) (j : ℕ) : Per p (jnorm j u) := by
  intro x z
  have he : (fun y => u (y + shift p z)) = u := funext fun y => h y z
  have hi (i) : iteratedFDeriv ℝ i u (x + shift p z) = iteratedFDeriv ℝ i u x := by
    rw [← iteratedFDeriv_comp_add_right, he]
  exact eq_of_forall_ge_iff (fun _ => by simp [jnorm_le_iff, hi])

public theorem eventually_jnorm_sub_lt {I : Type*} {l : Filter I} {v : I → V n → E}
    (hp : ∀ i, 0 < p i) (hu : Per p u) (hv : ∀ i, Per p (v i))
    (hl : TendsCOn k l v u univ) {j : ℕ} (hj : j ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, jnorm j (v i - u) x < ε := by
  let K := Icc (-(fun i => p i / 2)) (fun i => p i / 2)
  have hK : TendsCOn k l v u K := fun _ _ => hl _ (mem_univ _)
  obtain ⟨_, ht, _, hK, h⟩ := mem_prod_iff.mp
    ((hK.tendsto_jnorm_sub isCompact_Icc hj).eventually (gt_mem_nhds hε))
  filter_upwards [ht] with i hi x
  obtain ⟨z, hz⟩ := exists_shift hp x
  rw [← ((hv i).sub hu).jnorm_per j x z]
  exact h (a := (i, _)) ⟨hi, subset_of_mem_nhdsSet hK hz⟩

@[expose] public def ratFreq (n : ℕ) : AddSubgroup (V n) where
  carrier := {w | ∀ i, ∃ q : ℚ, w i = q}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro _ _ h h' i
    obtain ⟨z, hz⟩ := h i
    obtain ⟨z', hz'⟩ := h' i
    exact ⟨z + z', by simp [hz, hz']⟩
  neg_mem' := by
    intro _ h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨-z, by simp [hz]⟩

public theorem invariant_ratFreq (f : V n → ℝ) : Invariant (ratFreq n) f := by
  intro x y hxy
  congr 1
  funext i
  have h (t : ℝ) : Real.cos (t * (x i - y i)) = 1 := by
    refine Rat.denseRange_cast.induction_on t
      (isClosed_eq (by fun_prop) continuous_const) fun q => ?_
    let w : V n := Pi.single i (q:ℝ)
    have hw : w ∈ ratFreq n := by
      intro j
      by_cases hij : i = j
      · subst j; exact ⟨q, by simp [w]⟩
      · exact ⟨0, by simp [w, Ne.symm hij]⟩
    have hz : Real.cos (w ⬝ᵥ x - w ⬝ᵥ y) = 1 := by
      rw [Real.cos_sub, (hxy w hw).1, (hxy w hw).2, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    simpa [w, mul_sub] using hz
  by_contra hn
  specialize h (π / (x i - y i))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn), Real.cos_pi] at h
  exact (by norm_num : (-1 : ℝ) ≠ 1) h

/-! ## Cutoffs -/

public theorem exists_trig_close (hf : Continuous f) (hi : Invariant G f)
    {K : Set (V n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Trig G g ∧ ∀ x ∈ K, |g x - f x| < ε := by
  obtain ⟨g, hg, he⟩ := exists_trig zero_le (contDiff_zero.mpr hf) hi
  have hk : TendsCOn 0 atTop g f K := fun _ _ => he _ (mem_univ _)
  obtain ⟨_, ht, _, hk, h⟩ := mem_prod_iff.mp
    ((hk.tendsto_jnorm_sub hK (k := 0) (by simp)).eventually (gt_mem_nhds hε))
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem ht
  refine ⟨g i, hg _, fun x hx => ?_⟩
  have : jnorm 0 (g i - f) x < ε :=
    h (a := (i, x)) ⟨hi, subset_of_mem_nhdsSet hk hx⟩
  simpa [jnorm_zero] using this

open Metric

@[expose] public def step (f : V n → ℝ) : V n → ℝ :=
  Real.smoothTransition ∘ f

public theorem Trig.smooth_step (h : Trig G f) : ContDiff ℝ ∞ (step f) :=
  Real.smoothTransition.contDiff.comp h.smooth

def maskModel (S : Set (V n)) (ε : ℝ) (x : V n) :=
  2 - 4 * infDist x S / ε

theorem maskModel_continuous (S : Set (V n)) (ε) : Continuous (maskModel S ε) := by
  unfold maskModel
  exact continuous_const.sub ((continuous_const.mul (continuous_infDist_pt _)).div_const _)

theorem mask {S K : Set (V n)} {ε : ℝ} (hε : 0 < ε)
    (approx : S.Nonempty → ∃ t, Trig G t ∧ ∀ x ∈ K, |t x - maskModel S ε x| < 1) :
    ∃ t, Trig G t ∧ (∀ x ∈ S ∩ K, step t x = 1) ∧
      tsupport (step t) ∩ K ⊆ thickening ε S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hz : step (n := n) 0 = 0 := funext fun _ =>
      Real.smoothTransition.zero_of_nonpos le_rfl
    exact ⟨0, Trig.zero _, by simp, by simp [hz]⟩
  obtain ⟨t, ht, he⟩ := approx hS
  refine ⟨t, ht, fun x hx => Real.smoothTransition.one_of_one_le ?_, ?_⟩
  · have := (abs_lt.mp (he x hx.2)).1
    simp only [maskModel, infDist_zero_of_mem hx.1, mul_zero, zero_div, sub_zero] at this
    linarith
  · rintro x ⟨hx, hk⟩
    have hs : Function.support (step t) ⊆ {x | 0 ≤ t x} :=
      fun _ hx => le_of_not_gt fun e => hx (Real.smoothTransition.zero_of_nonpos e.le)
    have hz : 0 ≤ t x :=
      closure_minimal hs (isClosed_le continuous_const ht.smooth.continuous) hx
    rw [mem_thickening_iff_infDist_lt hS]
    have hb := (abs_lt.mp (he x hk)).2
    unfold maskModel at hb
    have h' : 4 * infDist x S / ε < 3 := by linarith
    linarith [(div_lt_iff₀ hε).mp h']

public theorem rat_mask (S : Set (V n)) {K : Set (V n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Trig (ratFreq n) t ∧ (∀ x ∈ S ∩ K, step t x = 1) ∧
      tsupport (step t) ∩ K ⊆ thickening ε S :=
  mask hε fun _ => exists_trig_close (maskModel_continuous ..) (invariant_ratFreq _) hK zero_lt_one

public theorem Per.mask {S : Set (V n)} (hS : Per p (fun x => x ∈ S))
    (hp : ∀ i, 0 < p i) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Trig (freq p) t ∧ (∀ x ∈ S, step t x = 1) ∧
      tsupport (step t) ⊆ thickening ε S := by
  suffices ∃ t, Trig (freq p) t ∧ (∀ x ∈ S ∩ univ, step t x = 1) ∧
      tsupport (step t) ∩ univ ⊆ thickening ε S by simpa
  apply Approx.mask hε
  intro hne
  have hle (x z) : infDist (x + shift p z) S ≤ infDist x S := by
    refine (le_infDist hne).mpr fun y hy => ?_
    have hy' : y + shift p z ∈ S := (hS y z).mpr hy
    simpa only [dist_add_right] using infDist_le_dist_of_mem (x := x + shift p z) hy'
  have hper : Per p (maskModel S ε) := by
    intro x z
    have hge := hle (x + shift p z) (-z)
    rw [shift_neg, add_neg_cancel_right] at hge
    unfold maskModel
    rw [le_antisymm (hle x z) hge]
  let K := Icc (-(fun i => p i / 2)) (fun i => p i / 2)
  obtain ⟨t, ht, he⟩ := exists_trig_close (maskModel_continuous S ε)
    (hper.invariant hp) (K := K) isCompact_Icc zero_lt_one
  refine ⟨_, ht, fun x _ => ?_⟩
  obtain ⟨z, hz⟩ := exists_shift hp x
  specialize he _ hz
  rwa [ht.per hp x z, hper x z] at he

/-! ## Localized periodic approximation -/

omit [NormedSpace ℝ E] in
public theorem Per.tsupport_per (hu : Per p u) :
    Per p (fun x => x ∈ tsupport u) := by
  have h (x z) (hx : x ∈ tsupport u) : x + shift p z ∈ tsupport u := by
    have hc : IsClosed ((· + shift p z) ⁻¹' tsupport u) :=
      (isClosed_tsupport _).preimage (continuous_id.add continuous_const)
    exact closure_minimal (fun y hy => subset_tsupport _ (a := y + shift p z)
      (by simpa only [Function.mem_support, hu y z] using hy)) hc hx
  exact fun x z => propext ⟨fun hx => by
    simpa only [shift_neg, add_neg_cancel_right] using h _ (-z) hx,
    fun hx => h _ _ hx⟩

@[expose] public def Patch (p : V n) (u : V n → ℝ) : Prop :=
  ∃ t g, Trig (freq p) t ∧ Trig (freq p) g ∧ u = step t * g

public theorem Patch.smooth (h : Patch p f) : ContDiff ℝ ∞ f := by
  obtain ⟨_, _, ht, hg, rfl⟩ := h
  exact ht.smooth_step.mul hg.smooth

public theorem Patch.per (h : Patch p f) (hp : ∀ i, 0 < p i) : Per p f := by
  obtain ⟨t, g, ht, hg, rfl⟩ := h
  intro x z
  simp only [Pi.mul_apply, step, Function.comp_apply, ht.per hp x z, hg.per hp x z]

private theorem cast_le (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (j : ℕ∞)))

theorem exists_patch_eps {j : ℕ} (hp : ∀ i, 0 < p i) (hf : Per p f)
    (hc : ContDiff ℝ j f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Patch p g ∧ tsupport g ⊆ thickening ε (tsupport f) ∧
      ∀ x, jnorm j (g - f) x < ε := by
  obtain ⟨t, ht, he, hs⟩ := hf.tsupport_per.mask hp hε
  have he' : step t * f = f := by
    ext x
    by_cases hx : f x = 0
    · simp [hx]
    · rw [Pi.mul_apply, he x (subset_tsupport _ hx), one_mul]
  obtain ⟨g, hg, hg'⟩ := exists_trig (cast_le _) hc (hf.invariant hp)
  have hp' (i) : Patch p (step t * g i) := ⟨_, _, ht, hg _, rfl⟩
  have hl : TendsCOn j atTop (fun i => step t * g i) f univ := by
    rw [← he']
    exact fun x hx => (ht.smooth_step.of_le (cast_le _)).contDiffAt.tendsCAt.mul (hg' x hx)
  obtain ⟨i, hi⟩ := (eventually_jnorm_sub_lt hp hf (fun i => (hp' i).per hp) hl le_rfl hε).exists
  refine ⟨_, hp' i, Subset.trans ?_ hs, hi⟩
  exact closure_mono fun x hx h => hx (by rw [Pi.mul_apply, h, zero_mul])

public theorem exists_patch {k : ℕ∞} (hp : ∀ i, 0 < p i) (hf : Per p f)
    (hc : ContDiff ℝ k f) :
    ∃ g : ℕ → _, (∀ i, Patch p (g i) ∧
        tsupport (g i) ⊆ thickening (1 / (i + 1)) (tsupport f)) ∧
      TendsCOn k atTop g f univ := by
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℕ → ℕ, (∀ i, j i ≤ k) ∧
      ∀ l : ℕ, l ≤ k → ∀ᶠ i in atTop, l ≤ j i := by
    cases k using ENat.recTopCoe with
    | top => exact ⟨id, fun _ => le_top, fun _ _ => eventually_ge_atTop _⟩
    | coe k => exact ⟨fun _ => k, fun _ => le_rfl,
        fun _ hl => .of_forall fun _ => Nat.cast_le.mp hl⟩
  have hd (i) : ContDiff ℝ (j i) f :=
    hc.of_le (WithTop.coe_le_coe.mpr (hj i))
  choose g hg hs he using fun i => exists_patch_eps hp hf (hd i)
    (show (0:ℝ) < 1 / (i + 1) by positivity)
  refine ⟨g, fun i => ⟨hg i, hs i⟩, fun x _ => ?_⟩
  have ht (l : ℕ) (hl : l ≤ k) : TendsCAt l atTop g f x := by
    refine .of_tendsto_jnorm_sub (hc.of_le (WithTop.coe_le_coe.mpr hl)).contDiffAt
      (.of_forall fun z => ((hg _).smooth.of_le (cast_le _)).contDiffAt) ?_
    refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
    exact (tendsto_fst.eventually (hj' l hl)).mono fun _ h =>
      (jnorm_mono h).trans (he _ _).le
  cases k using ENat.recTopCoe with
  | top => exact .infty fun l => ht l le_top
  | coe k => exact ht k le_rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Approx
