module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Base
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Sobolev
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Packet
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Evolution and observables of (possibly mixed) states

Position by the squared amplitude law. Momentum by Fourier followed by the
same. Husimi by the Gaussian packet transform followed by the same.

We verify compatibility with density operators, then show that
arbitrary initial laws can be realized even by pure states.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Real

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[expose] public section

/-- State after time `t` under Schrödinger evolution with Planck constant `h`.
See `Hamilton.WellPosed` for specification. -/
def System.evolve (S : System E) (h t : ℝ) (ψ : State E) : State E :=
  ψ.map (Hamilton.evolution S.pot h t).toLinearIsometry

/-- Sharp position distribution. -/
def posLaw (ψ : State E) : ProbabilityMeasure E := ψ.law

/-- Sharp momentum distribution. -/
def momLaw (h : ℝ) (ψ : State E) : ProbabilityMeasure E :=
  (ψ.map (fourierH h).toLinearIsometry).law

/-- Analysis isometry in `L²` for any normalized window. -/
def Packet.isometry (h : ℝ) (w : Wave E) (hw : ‖w‖ = 1) :
    Wave E →ₗᵢ[ℂ] Wave (E × E) where
  toLinearMap := (Packet.transform h w).toLinearMap
  norm_map' v := by
    change ‖Packet.transform h w v‖ = _
    rw [Packet.norm_transform, hw, one_mul]

/-- Packet probability for a given normalized window. -/
def packetLaw (h : ℝ) (w : Wave E) (hw : ‖w‖ = 1) (ψ : State E) : ProbabilityMeasure (E × E) :=
  (ψ.map (Packet.isometry h w hw)).law

/-- Husimi probability (Gaussian window as in §1). -/
def husimi (h : ℝ) : State E → ProbabilityMeasure (E × E) :=
  packetLaw h (Packet.gaussian h) (Packet.norm_gaussian h)

theorem System.evolve_pure (S : System E) (h t : ℝ) (v : Wave E) (hv : ‖v‖ = 1) :
    S.evolve h t (Ensemble.pure v hv) =
      Ensemble.pure (Hamilton.evolution S.pot h t v)
        (((Hamilton.evolution S.pot h t).norm_map v).trans hv) :=
  Ensemble.map_pure v hv _

theorem packetLaw_pure (h : ℝ) (w : Wave E) (hw : ‖w‖ = 1) (v : Wave E) (hv : ‖v‖ = 1) :
    (packetLaw h w hw (Ensemble.pure v hv) : Measure (E × E)) =
      sqLaw (Packet.transform h w v) := by
  unfold packetLaw
  rw [Ensemble.map_pure, Ensemble.law_pure]
  rfl

/-!
## Ensembles and density matrices

Verification that the formalism in terms of `Ensemble` includes all density operators, subject
to no further assumption. We state traces by summing diagonal entries in orthonormal bases
(for the trace-one hypothesis on a positive operator we can also use real parts).

* `Ensemble.exists_density`: Given any positive operator with trace one in an ONB, construct an
  ensemble representing it (from columns of a square root).
* Conversely, `density_isPositive`, `density_trace`: The density operator of an ensemble is
  positive and has trace one in every ONB.
* Compatibility: `density_map` (so in particular applicable to `System.evolve`), `weight_as_trace`
  (so also the squared-amplitude law via `weight_onSet`), `trace_product`
  (purified overlap, including expectations).
* `husimi_withDensity`: The Husimi law as defined above has the density of §1
  (continuous by `tendsto_packet`).

Thus it is immaterial which ensemble represents a given mixed state.
-/

namespace Ensemble

open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*}
  (ψ : Ensemble H)

/-- Density operator of an ensemble. -/
def density : H →L[ℂ] H :=
  ∑' n, InnerProductSpace.rankOne ℂ (ψ.vec n) (ψ.vec n)

theorem hasSum_density : HasSum (fun n => InnerProductSpace.rankOne ℂ (ψ.vec n) (ψ.vec n))
    ψ.density :=
  Summable.hasSum <| Summable.of_norm <| by
    simpa only [InnerProductSpace.norm_rankOne, sq] using ψ.mass_one.summable

theorem hasSum_density_apply (x : H) :
    HasSum (fun n => ⟪ψ.vec n, x⟫_ℂ • ψ.vec n) (ψ.density x) := by
  simpa only [apply_apply, InnerProductSpace.rankOne_apply] using
    (apply ℂ H x).hasSum ψ.hasSum_density

private theorem hasSum_diag (x : H) :
    HasSum (fun n => (↑(‖⟪x, ψ.vec n⟫_ℂ‖ ^ 2) : ℂ)) ⟪x, ψ.density x⟫_ℂ := by
  refine ((innerSL ℂ x).hasSum (ψ.hasSum_density_apply x)).congr_fun fun n => ?_
  rw [innerSL_apply_apply, inner_smul_right, Complex.ofReal_pow, ← Complex.conj_mul',
    inner_conj_symm]

theorem hasSum_density_diag (x : H) :
    HasSum (fun n => ‖⟪x, ψ.vec n⟫_ℂ‖ ^ 2) (⟪x, ψ.density x⟫_ℂ).re :=
  -- Prevent costly expected-type propagation here.
  (Complex.hasSum_re (ψ.hasSum_diag x) : _)

theorem density_isPositive : ψ.density.IsPositive := by
  refine (isPositive_iff_complex _).mpr fun x => ?_
  rw [← inner_conj_symm]
  have h : ((⟪x, ψ.density x⟫_ℂ).re : ℂ) = _ :=
    (Complex.ofRealCLM.hasSum (ψ.hasSum_density_diag x)).unique (ψ.hasSum_diag x)
  rw [← h, Complex.conj_ofReal]
  exact ⟨rfl, (ψ.hasSum_density_diag x).nonneg fun _ => sq_nonneg _⟩

omit [CompleteSpace H] in
theorem density_pure (v : H) (hv : ‖v‖ = 1) :
    (pure v hv).density = InnerProductSpace.rankOne ℂ v v := by
  rw [density, tsum_eq_single 0]
  · rw [vec_pure, ite_eq_left rfl]
  · intro n hn
    rw [vec_pure, ite_eq_right hn, map_zero]

theorem density_map (L : H →ₗᵢ[ℂ] K) :
    (ψ.map L).density =
      L.toContinuousLinearMap ∘L ψ.density ∘L dag L.toContinuousLinearMap := by
  let B := L.toContinuousLinearMap
  ext x
  rw [comp_apply, comp_apply]
  refine (hasSum_density_apply _ _).unique ?_
  refine (B.hasSum (ψ.hasSum_density_apply _)).congr_fun fun n => ?_
  rw [map_smul, B.adjoint_inner_right]
  rfl

/-- Purified overlap after applying two operators. -/
def pair (A B : H →L[ℂ] K) : ℂ :=
  ∑' n, ⟪A (ψ.vec n), B (ψ.vec n)⟫_ℂ

omit [CompleteSpace H] [CompleteSpace K] in
theorem pair_eq (A B : H →L[ℂ] K) :
    ψ.pair A B = ⟪LP.lift A ψ.purify, LP.lift B ψ.purify⟫_ℂ :=
  (LP.hasSum_inner (LP.lift A ψ.purify) (LP.lift B ψ.purify)).tsum_eq

omit [CompleteSpace H] [CompleteSpace K] in
theorem pair_self (B : H →L[ℂ] K) : ψ.pair B B = (ψ.weight B : ℂ) := by
  rw [pair_eq, weight_eq, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/-- Overlap as trace on the target space. -/
theorem pair_as_trace (A B : H →L[ℂ] K) (e : HilbertBasis ι ℂ K) :
    HasSum (fun i => ⟪e i, B (ψ.density (dag A (e i)))⟫_ℂ) (ψ.pair A B) := by
  have parseval (x : K) : HasSum (fun i => ‖⟪e i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, e.repr.norm_map,
      e.repr_apply_apply] using lp.hasSum_norm (by simp) (e.repr x)
  have sqs (L : H →L[ℂ] K) :
      Summable (fun p : ℕ × ι => ‖⟪e p.2, L (ψ.vec p.1)⟫_ℂ‖ ^ 2) := by
    rw [summable_prod_of_nonneg (by exact fun _ => sq_nonneg _)]
    refine ⟨fun n => (parseval (L (ψ.vec n))).summable, ?_⟩
    exact (ψ.hasSum_weight L).summable.congr (fun n => (parseval (L (ψ.vec n))).tsum_eq.symm)
  have hf : Summable (fun p : ℕ × ι =>
      ⟪A (ψ.vec p.1), e p.2⟫_ℂ * ⟪e p.2, B (ψ.vec p.1)⟫_ℂ) := by
    refine ((sqs A).add (sqs B)).of_norm_bounded fun p => ?_
    rw [norm_mul, norm_inner_symm]
    apply le_trans _ (two_mul_le_add_sq ..)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) one_le_two) (norm_nonneg _)
  obtain ⟨c, hc⟩ := hf
  rw [pair, (hc.prod_fiberwise
    (fun n => e.hasSum_inner_mul_inner (A (ψ.vec n)) (B (ψ.vec n)))).tsum_eq]
  refine ((Equiv.prodComm ι ℕ).hasSum_iff.mpr hc).prod_fiberwise fun i => ?_
  refine ((innerSL ℂ (e i)).hasSum
    (B.hasSum (ψ.hasSum_density_apply _))).congr_fun fun n => ?_
  rw [map_smul, innerSL_apply_apply, inner_smul_right, A.adjoint_inner_right]
  rfl

/-- Trace against one operator (on the source). -/
theorem trace (B : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) :
    HasSum (fun i => ⟪e i, ψ.density (B (e i))⟫_ℂ) (ψ.pair (.id ..) B) := by
  simpa only [adjoint_adjoint, id_apply, pair, B.adjoint_inner_left] using
    ψ.pair_as_trace (dag B) (.id ..) e

/-- Overlap as expectation of `Aᴴ B`. -/
theorem trace_product (A B : H →L[ℂ] K) (e : HilbertBasis ι ℂ H) :
    HasSum (fun i => ⟪e i, ψ.density (dag A (B (e i)))⟫_ℂ) (ψ.pair A B) := by
  simpa only [pair, comp_apply, id_apply, A.adjoint_inner_right] using
    ψ.trace (dag A ∘L B) e

/-- Measurement weight via a positive trace. -/
theorem weight_as_trace (B : H →L[ℂ] K) (e : HilbertBasis ι ℂ K) :
    HasSum (fun i => ⟪e i, B (ψ.density (dag B (e i)))⟫_ℂ) (ψ.weight B : ℂ) := by
  rw [← pair_self]
  exact ψ.pair_as_trace B B e

theorem density_trace (e : HilbertBasis ι ℂ H) :
    HasSum (fun i => ⟪e i, ψ.density (e i)⟫_ℂ) 1 := by
  simpa only [pair_self, id_apply, weight, ψ.mass_one.tsum_eq, Complex.ofReal_one] using
    ψ.trace (.id ..) e

/-- Re-index a countably supported family by natural numbers without changing sums. -/
private theorem reindex {X Y : Type*} [Zero X] [AddCommMonoid Y] [TopologicalSpace Y]
    (v : ι → X) {g : Function.support v → ℕ} (hg : Function.Injective g)
    (F : X → Y) (h0 : F 0 = 0) {a : Y} (ha : HasSum (fun i => F (v i)) a) :
    HasSum (fun n => F (Function.extend g (fun i => v i) (fun _ => 0) n)) a := by
  have hs : Function.support (fun i => F (v i)) ⊆ Function.support v :=
    fun i hi e => hi ((congrArg F e).trans h0)
  refine (hg.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [Function.extend_apply' _ _ _ hn]
    exact h0
  · exact ((hasSum_subtype_iff_of_support_subset hs).mpr ha).congr_fun fun i =>
      congrArg F (hg.extend_apply _ _ _)

/-- Every positive trace-one operator can be represented. -/
theorem exists_density (ρ : H →L[ℂ] H) (hp : ρ.IsPositive) (e : HilbertBasis ι ℂ H)
    (ht : HasSum (fun i => (⟪e i, ρ (e i)⟫_ℂ).re) 1) :
    ∃ ψ : Ensemble H, ψ.density = ρ := by
  obtain ⟨B, hB, -, rfl⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hp.isSelfAdjoint hp.spectrumRestricts
  let v i := B (e i)
  have hs (i) (x) : ⟪v i, x⟫_ℂ = ⟪e i, B x⟫_ℂ := hB.isSymmetric _ _
  have hm : HasSum (fun i => ‖v i‖ ^ 2) 1 := ht.congr_fun fun i => by
    change _ = (⟪e i, B (v i)⟫_ℂ).re
    rw [← hs]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hc : Countable (Function.support v) :=
    hm.summable.countable_support.mono (fun i hi =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr hi))
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Function.support v)
  refine ⟨⟨_, reindex v hg (fun y => ‖y‖ ^ 2) (by simp) hm⟩, ?_⟩
  ext x
  refine (hasSum_density_apply ..).unique ?_
  refine reindex v hg (fun y => ⟪y, x⟫_ℂ • y) (smul_zero _) ?_
  simpa only [map_smul, e.repr_apply_apply, hs] using! B.hasSum (e.hasSum_repr (B x))

end Ensemble

open Packet

theorem husimi_withDensity {h : ℝ} (hh : 0 < h) (ψ : State E) :
    (husimi h ψ : Measure (E × E)) =
      volume.withDensity (fun z =>
        let g := packet h (gaussian h) z
        ENNReal.ofReal (((2 * π * h) ^ Module.finrank ℝ E)⁻¹ * (⟪g, ψ.density g⟫_ℂ).re)) := by
  let w : Wave E := gaussian h
  let u n := transform h w (ψ.vec n)
  have hm := fun n => ((u n).measurable.norm.pow_const (2 : ℕ)).ennreal_ofReal
  refine (withDensity_tsum hm).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr fun n => transform_ae hh w (ψ.vec n)] with z hz
  rw [ENNReal.tsum_apply, ← dilateScale_sq (by positivity)]
  have hd : HasSum (fun n => ‖u n z‖ ^ 2) _ :=
    ((ψ.hasSum_density_diag (packet h w z)).mul_left (fourierScale E h ^ 2)).congr_fun fun n => by
      unfold u
      rw [hz n, amp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hd.summable, hd.tsum_eq]
  rfl

end

open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction

namespace Packet
namespace Realization

local notation "lim0" => 𝓝[>] (0 : ℝ)

/-! ### Superposing waves concentrating at prescribed points -/

variable (X H : Type) [MetricSpace X] [MeasureSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An isometric analysis transform and a supply of concentrating waves. -/
structure Cloud where
  T (h : ℝ) : H →ₗᵢ[ℂ] Wave X
  packet (h : ℝ) (x : X) : H
  norm (h x) : ‖packet h x‖ = 1
  single (x) (f : X →ᵇ ℂ) :
    Tendsto (fun h => ∫ y, f y ∂sqLaw (T h (packet h x))) lim0 (𝓝 (f x))

variable {X H}

theorem norm_tendsto {Y : Type} [SeminormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {v : ℝ → Y} {z : ℂ} (ht : Tendsto (fun h => ⟪v h, v h⟫_ℂ) lim0 (𝓝 z)) :
    Tendsto (fun h => ‖v h‖) lim0 (𝓝 (√(z.re))) := by
  have hr := ((RCLike.continuous_re.tendsto z).comp ht).sqrt
  simpa only [Function.comp_def, inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] using! hr

theorem mem_test (f : X →ᵇ ℂ) : MemLp f ∞ :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)

theorem adj_test (f : X →ᵇ ℂ) (u v : Wave X) :
    ⟪mult f u, v⟫_ℂ = ⟪u, mult ⇑(star f) v⟫_ℂ :=
  mult_inner (mem_test f) u v

namespace Cloud

variable (A : Cloud X H)

def out (h : ℝ) (x : X) := A.T h (A.packet h x)

omit [BorelSpace X] in
theorem out_unit (h : ℝ) (x : X) : ‖A.out h x‖ = 1 := by
  rw [out, LinearIsometry.norm_map, A.norm]

theorem diag (x : X) (f : X →ᵇ ℂ) :
    Tendsto (fun h => ⟪A.out h x, mult f (A.out h x)⟫_ℂ) lim0 (𝓝 (f x)) :=
  (A.single x f).congr fun _ => integral_sqLaw_eq_inner (mem_test f) _

/-- Vanishing at the center forces small norm after multiplication. -/
theorem vanishes (x : X) (f : X →ᵇ ℂ) (hx : f x = 0) :
    Tendsto (fun h => ‖mult f (A.out h x)‖) lim0 (𝓝 0) := by
  have ht := A.diag x (star f * f)
  rw [BoundedContinuousFunction.mul_apply, hx, mul_zero] at ht
  have hs : Tendsto (fun h => ⟪mult f (A.out h x), mult f (A.out h x)⟫_ℂ) lim0 (𝓝 0) := by
    refine ht.congr fun h => ?_
    rw [adj_test, ← mult_mul (mem_test (star f)) (mem_test f)]
    rfl
  simpa only [Complex.zero_re, Real.sqrt_zero] using norm_tendsto hs

omit [MeasureSpace X] [BorelSpace X] in
theorem split_test {x y : X} (hne : x ≠ y) (f : X →ᵇ ℂ) :
    ∃ g k : X →ᵇ ℂ, g x = 0 ∧ k y = 0 ∧ f = g + k := by
  obtain ⟨b, hx, hy, -⟩ := exists_bounded_zero_one_of_closed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  let g := (BoundedContinuousFunction.comp _ Complex.isometry_ofReal.lipschitzWith b) * f
  refine ⟨g, f - g, ?_, ?_, (add_sub_cancel g f).symm⟩
  · change (b x : ℂ) * _ = _
    rw [hx (Set.mem_singleton x), Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  · change f y - (b y : ℂ) * _ = _
    rw [hy (Set.mem_singleton y), Pi.one_apply, Complex.ofReal_one, one_mul, sub_self]

/-- Cross terms vanish: split the test into one vanishing at the first point (move to the
first slot using the adjoint) and one vanishing at the second. -/
theorem cross {x y : X} (hne : x ≠ y) (f : X →ᵇ ℂ) :
    Tendsto (fun h => ⟪A.out h x, mult f (A.out h y)⟫_ℂ) lim0 (𝓝 0) := by
  obtain ⟨g, k, hx, hy, rfl⟩ := split_test hne f
  have ht := (A.vanishes x (star g)
    (by rw [BoundedContinuousFunction.star_apply, hx, star_zero])).add (A.vanishes y k hy)
  rw [add_zero] at ht
  refine squeeze_zero_norm (fun h => ?_) ht
  have hg := adj_test (star g) (A.out h x) (A.out h y)
  rw [star_star] at hg
  change ‖⟪_, mult (fun x => g x + k x) _⟫_ℂ‖ ≤ _
  rw [mult_add (mem_test g) (mem_test k), inner_add_right, ← hg]
  refine (norm_add_le_of_le (norm_inner_le_norm ..) (norm_inner_le_norm ..)).trans ?_
  rw [A.out_unit, A.out_unit, mul_one, one_mul]

theorem tendsto_diag_sum {ι : Type} (s : Finset ι) (a : ι → ι → ℝ → ℂ) (b : ι → ℂ)
    (hdiag : ∀ x, Tendsto (a x x) lim0 (𝓝 (b x)))
    (hcross : ∀ x y, x ≠ y → Tendsto (a x y) lim0 (𝓝 0)) :
    Tendsto (fun h => ∑ x ∈ s, ∑ y ∈ s, a x y h) lim0 (𝓝 (∑ x ∈ s, b x)) := by
  classical
  refine tendsto_finsetSum s fun x hx => ?_
  rw [← Finset.sum_ite_eq_of_mem s x b hx]
  refine tendsto_finsetSum s fun y _ => ?_
  by_cases he : x = y
  · rw [ite_eq_left he, he]; exact hdiag y
  · rw [ite_eq_right he]; exact hcross x y he

/-- The square-root weighted sum gives the right law in the limit. -/
theorem superposition (μ : ProbabilityMeasure X) (s : Finset X)
    (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ (s : Set X)) :
    ∃ v : ℝ → H, ∀ f : X →ᵇ ℂ,
      Tendsto (fun h => ⟪A.T h (v h), mult f (A.T h (v h))⟫_ℂ)
        lim0 (𝓝 (∫ x, f x ∂μ)) := by
  let c (x : X) : ℂ := Real.sqrt ((μ : Measure X).real {x})
  refine ⟨fun h => ∑ x ∈ s, c x • A.packet h x, fun f => ?_⟩
  have he := setIntegral_finset s (f.integrable (μ : Measure X)).integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hs] at he
  rw [he]
  -- Expand sums before pulling out the scalars.
  simp only [map_sum, map_smul, sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left]
  simp only [inner_smul_right]
  refine tendsto_diag_sum s (fun x y h => conj (c x) *
    (c y * ⟪A.out h x, mult f (A.out h y)⟫_ℂ)) _ ?_ ?_
  · intro x
    have ht := ((A.diag x f).const_mul (c x)).const_mul (conj (c x))
    have hc : conj (c x) * (c x * f x) = (μ : Measure X).real {x} • f x := by
      unfold c
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt measureReal_nonneg, Complex.real_smul]
    rwa [hc] at ht
  · intro x y hne
    simpa only [mul_zero] using ((A.cross hne f).const_mul (c y)).const_mul (conj (c x))

abbrev UnitVec (Y : Type) [Norm Y] := {v : Y // ‖v‖ = 1}

theorem normalize (fallback : UnitVec H) {v : ℝ → H}
    (hv : Tendsto (fun h => ‖v h‖) lim0 (𝓝 1)) :
    ∃ u : ℝ → UnitVec H, ∃ c : ℝ → ℂ, Tendsto c lim0 (𝓝 1) ∧
      ∀ᶠ h in lim0, (u h).val = c h • v h := by
  classical
  let c (h) : ℂ := (‖v h‖ : ℂ)⁻¹
  have hc (h) (hne : ‖v h‖ ≠ 0) : ‖c h • v h‖ = 1 := by
    dsimp only [c]
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne]
  refine ⟨fun h => if hn : ‖v h‖ ≠ 0 then ⟨_, hc h hn⟩ else fallback, c, ?_, ?_⟩
  · have ht := hv.ofReal
    rw [Complex.ofReal_one] at ht
    simpa only [inv_one] using ht.inv₀ one_ne_zero
  · filter_upwards [hv.eventually_ne one_ne_zero] with h hn
    rw [dite_eq_left hn]

def law (h : ℝ) (v : UnitVec H) : ProbabilityMeasure X :=
  ⟨sqLaw (A.T h v.val),
    isProbabilityMeasure_sqLaw (((A.T h).norm_map v.val).trans v.property)⟩

def Realizes (μ : ProbabilityMeasure X) : Prop :=
  ∃ v : ℝ → UnitVec H, Tendsto (fun h => A.law h (v h)) lim0 (𝓝 μ)

def reference [Nonempty X] : UnitVec H :=
  ⟨A.packet 0 Classical.ofNonempty, A.norm ..⟩

theorem realizes_finite [Nonempty X] (μ : ProbabilityMeasure X) (s : Finset X)
    (hs : ∀ᵐ x ∂(μ : Measure X), x ∈ (s : Set X)) : A.Realizes μ := by
  obtain ⟨v, hv⟩ := A.superposition μ s hs
  have hn : Tendsto (fun h => ‖v h‖) lim0 (𝓝 1) := by
    have ht := hv (BoundedContinuousFunction.const X 1)
    change Tendsto (fun h => ⟪A.T h (v h), mult (fun _ => 1) (A.T h (v h))⟫_ℂ) _
      (𝓝 (∫ _ : X, (1 : ℂ) ∂μ)) at ht
    simp only [mult_const, one_smul, integral_const, probReal_univ] at ht
    simpa only [LinearIsometry.norm_map, Complex.one_re, Real.sqrt_one] using norm_tendsto ht
  obtain ⟨u, c, hc, hu⟩ := normalize A.reference hn
  refine ⟨u, (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun f => ?_⟩
  have ht := hc.star.mul (hc.mul (hv f))
  rw [star_one, one_mul, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hu] with h hh
  change _ = ∫ x, f x ∂sqLaw (A.T h (u h).val)
  rw [integral_sqLaw_eq_inner (mem_test f), hh, map_smul, map_smul,
    inner_smul_left, inner_smul_right]
  rfl

/-- Arbitrary laws by approximation by finite laws. -/
theorem realizes [Nonempty X] [SecondCountableTopology X] (μ : ProbabilityMeasure X) :
    A.Realizes μ := by
  have hi : StronglyMeasurable (fun x : X => x) := measurable_id.stronglyMeasurable
  let q := hi.approx
  let z (n) := μ.map (q n)
  have hz : Tendsto z atTop (𝓝 μ) := by
    have he : μ.map id = μ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [← he]
    exact (tendstoInDistribution_of_ae_tendsto
      (fun n => (q n).measurable.aemeasurable) measurable_id.aemeasurable
      (.of_forall hi.tendsto_approx)).tendsto
  suffices ha : ∀ n, A.Realizes (z n) by
    choose v hv using ha
    obtain ⟨m, _, hm⟩ := diagonal_tendsto tendsto_id _ hv hz
    exact ⟨fun h => v (m h) h, hm⟩
  refine fun n => A.realizes_finite (z n) (q n).range ?_
  dsimp only [z]
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff (p := fun x => x ∈ ((q n).range : Set X))
      (q n).measurable.aemeasurable (q n).range.measurableSet]
  exact .of_forall fun x => SimpleFunc.mem_range.mpr ⟨x, rfl⟩

end Cloud

/-! ### Covariance and localization of coherent states -/

variable {h : ℝ}

theorem packet_shift (h : ℝ) (w : Wave E) (z a : E × E) :
    packet h (packet h w a) z = cisH h ⟪z.2, a.1⟫_ℝ • packet h w (z + a) := by
  rcases z with ⟨x, p⟩
  rcases a with ⟨t, q⟩
  change _ = cisH h ⟪p, t⟫_ℝ • packet h w (x + t, p + q)
  apply Lp.ext
  refine (packet_rep h _ x p (packet_ae h w t q)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [packet_ae h w (x + t) (p + q)] with y hy
  rw [Pi.smul_apply, hy, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← cisH_add, ← cisH_add,
    inner_add_left, ← sub_sub, ← add_assoc, inner_sub_right p (y - x) t, add_sub_cancel]

theorem packet_inner (h : ℝ) (w v : Wave E) (z : E × E) :
    ⟪packet h w z, packet h v z⟫_ℂ = ⟪w, v⟫_ℂ := by
  rw [packet, packet, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]

theorem norm_amp_shift (h : ℝ) (w v : Wave E) (z a : E × E) :
    ‖amp h w (packet h v z) (z + a)‖ = ‖amp h w v a‖ := by
  rw [amp, amp, ← packet_inner h _ v z, packet_shift, inner_smul_left,
    mul_left_comm _ (conj _), norm_mul (conj _), RCLike.norm_conj, norm_cisH, one_mul]

theorem packet_dilate (hh : 0 < h) (w : Wave E) (a : E × E) :
    packet h (dilate (√h) w) (√h • a) = dilate (√h) (packet 1 w a) := by
  have hr := Real.sqrt_pos.mpr hh
  rcases a with ⟨x, p⟩
  apply Lp.ext
  refine (packet_rep h _ (√h • x) (√h • p) (dilate_ae hr w)).trans ?_
  refine EventuallyEq.trans ?_ (dilate_rep hr _ (packet_ae 1 w x p)).symm
  filter_upwards with y
  have he : y - √h • x = √h • ((√h)⁻¹ • y - x) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']
  rw [he, cisH_sqrt, inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne', mul_left_comm]

theorem amp_coherent_sq (hh : 0 < h) (z a : E × E) :
    (√h) ^ Module.finrank ℝ (E × E) *
      ‖amp h (gaussian h) (packet h (gaussian h) z) (z + √h • a)‖ ^ 2 =
    ‖amp 1 (gaussian 1) (gaussian 1) a‖ ^ 2 := by
  rw [norm_amp_shift, gaussian_dilate hh, amp, packet_dilate hh,
    LinearIsometryEquiv.inner_map_map, amp, Module.finrank_prod, pow_add]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← mul_assoc, ← sq, ← mul_pow, mul_comm _ (fourierScale E h), fourierScale_sqrt hh]

theorem expectation_amp (hh : 0 < h) (w v : Wave E) (f : E × E → ℂ) :
    (∫ z, f z ∂sqLaw (transform h w v)) = ∫ z, (‖amp h w v z‖ ^ 2) • f z := by
  rw [integral_sqLaw]
  apply integral_congr_ae
  filter_upwards [transform_ae hh w v] with z hz
  rw [hz]

/-- The law at `(h,z)` is the affine image of a fixed law. -/
theorem expectation_coherent (hh : 0 < h) (z : E × E) (f : E × E → ℂ) :
    (∫ y, f y ∂sqLaw (transform h (gaussian h) (packet h (gaussian h) z))) =
    ∫ a, f (z + √h • a) ∂sqLaw (transform 1 (gaussian 1) (gaussian 1)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (E × E)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [expectation_amp hh, expectation_amp zero_lt_one, ← integral_add_left_eq_self _ z,
    integral_scale (Real.sqrt_pos.mpr hh), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  rw [smul_smul, amp_coherent_sq hh]

theorem coherent_single (z : E × E) (f : E × E →ᵇ ℂ) :
    Tendsto (fun h => ∫ y, f y ∂sqLaw (transform h (gaussian h) (packet h (gaussian h) z)))
      lim0 (𝓝 (f z)) := by
  let μ := sqLaw (transform 1 (gaussian 1 : Wave E) (gaussian 1))
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_sqLaw (by rw [norm_transform, norm_gaussian, one_mul])
  have ht : Tendsto (fun h => ∫ a, f (z + √h • a) ∂μ) lim0 (𝓝 (∫ _, f z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
      (.of_forall fun h => (f.continuous.comp
        ((continuous_const (y := z)).add (continuous_const_smul (√h)))).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _) ?_
    filter_upwards with a
    have ha := (tendsto_sqrt_h.smul_const a).const_add z
    rw [zero_smul, add_zero] at ha
    exact (f.continuous.tendsto z).comp ha
  rw [integral_const, probReal_univ, one_smul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using (expectation_coherent hh z f).symm

variable (E) in
def coherent : Cloud (E × E) (Wave E) where
  T h := isometry h _ (norm_gaussian h)
  packet h := packet h (gaussian h)
  norm h x := by rw [norm_packet, norm_gaussian]
  single := coherent_single

end Realization

/-- Every probability on phase space arises as a limit of Husimi laws of pure states. -/
public theorem realization (μ : ProbabilityMeasure (E × E)) :
    ∃ v : ℝ → Wave E, ∃ hv : ∀ h, ‖v h‖ = 1,
      Tendsto (fun h => husimi h (Ensemble.pure (v h) (hv h))) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
  obtain ⟨v, ht⟩ := (Realization.coherent E).realizes μ
  refine ⟨fun h => (v h).val, fun h => (v h).property, ht.congr fun h => ?_⟩
  exact ProbabilityMeasure.toMeasure_injective
    (packetLaw_pure h _ (norm_gaussian h) _ (v h).property).symm

/-- Specifically, the coherent state centered at a phase-space point realizes its Dirac law. -/
public theorem coherent_limit (z : E × E) :
    Tendsto (fun h => husimi h (Ensemble.pure (packet h (gaussian h) z)
      (by rw [norm_packet, norm_gaussian]))) (𝓝[>] (0 : ℝ))
      (𝓝 (⟨Measure.dirac z, inferInstance⟩ : ProbabilityMeasure _)) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun f => ?_
  rw [ProbabilityMeasure.coe_mk, integral_dirac]
  refine (Realization.coherent_single z f).congr fun h => ?_
  rw [husimi, packetLaw_pure]

end Packet
end OAI.MathematicalPhysics.NewtonianGravity.Five
