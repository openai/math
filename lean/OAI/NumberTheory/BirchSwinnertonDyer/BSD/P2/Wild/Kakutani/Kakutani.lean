module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani.Cantor
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Kakutani representation

Realize countably many depths simultaneously in probability L¹, with every L¹ variable
representing a depth.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani
open MeasureTheory Topology
open scoped CompactlySupported

variable {E : Type*} [CostSpace E]

namespace Tree

variable {h : E} (T : Tree h)

def functional : C_c(Ω,ℝ) →ₚ[ℝ] ℝ :=
  let incl : C_c(Ω,ℝ) →ₗ[ℝ] C(Ω,ℝ) :=
    ⟨⟨fun f => f.toContinuousMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  .mk₀ (cost.toLinearMap.comp (T.encode.comp incl)) (fun f hf => by
    change 0 ≤ cost (T.encode (incl f))
    rw [← posPart_eq_self.mpr (show 0 ≤ incl f from hf), encode_posPart]
    exact cost_nonneg (posPart_nonneg _))

def prob : Measure Ω := RealRMK.rieszMeasure T.functional

lemma integral_prob (f : C(Ω,ℝ)) : ∫ ω, f ω ∂T.prob = cost (T.encode f) :=
  RealRMK.integral_rieszMeasure T.functional ⟨f, HasCompactSupport.of_compactSpace _⟩

instance : IsFiniteMeasure T.prob := by unfold prob; infer_instance

lemma probability (hc : cost T.base = 1) : IsProbabilityMeasure T.prob := by
  constructor
  have eq := T.integral_prob 1
  rw [encode_one, hc] at eq
  have eq' : T.prob.real Set.univ = 1 := by simpa using eq
  simpa using congrArg ENNReal.ofReal eq'

def approx : C(Ω,ℝ) →ₗ[ℝ] Lp ℝ 1 T.prob := (ContinuousMap.toLp 1 T.prob ℝ).toLinearMap

lemma dense : DenseRange T.approx := ContinuousMap.toLp_denseRange ℝ _ ℝ ENNReal.one_ne_top

lemma ae (f : C(Ω,ℝ)) : (T.approx f : Ω → ℝ) =ᵐ[T.prob] f :=
  ContinuousMap.coeFn_toLp _ _

lemma norm_encode (f : C(Ω,ℝ)) : ‖T.encode f‖ = ‖T.approx f‖ := by
  have e : T.encode |f| = |T.encode f| := by
    rw [← posPart_add_negPart f, ← posPart_neg, map_add, encode_posPart,
      encode_posPart, map_neg, posPart_neg, posPart_add_negPart]
  rw [← norm_abs_eq_norm, norm_eq_cost (abs_nonneg _), ← e,
    ← integral_prob, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [T.ae f] with ω hω
  rw [hω]
  rfl

def decode : Lp ℝ 1 T.prob →L[ℝ] E := LinearMap.extendOfNorm T.encode T.approx

lemma decode_approx (f : C(Ω,ℝ)) : T.decode (T.approx f) = T.encode f :=
  LinearMap.extendOfNorm_eq T.dense ⟨1, by simp [T.norm_encode]⟩ _

lemma cost_decode (f : Lp ℝ 1 T.prob) : cost (T.decode f) = ∫ ω, f ω ∂T.prob := by
  refine T.dense.induction_on f (isClosed_eq (by fun_prop) continuous_integral) ?_
  intro g
  rw [decode_approx, ← integral_prob]
  exact integral_congr_ae (T.ae g).symm

lemma norm_decode (f : Lp ℝ 1 T.prob) : ‖T.decode f‖ = ‖f‖ :=
  T.dense.induction_on f (isClosed_eq (by fun_prop) continuous_norm)
    (by simp [decode_approx, norm_encode])

lemma positive_decode (f : Lp ℝ 1 T.prob) : T.decode f⁺ = (T.decode f)⁺ := by
  refine T.dense.induction_on f (isClosed_eq ?_ ?_) ?_
  · exact T.decode.continuous.comp (continuous_id.sup continuous_const)
  · exact T.decode.continuous.sup continuous_const
  intro g
  have e : T.approx g⁺ = (T.approx g)⁺ := by
    apply Lp.ext
    refine (T.ae g⁺).trans ?_
    refine (Lp.coeFn_sup _ _).trans ?_ |>.symm
    filter_upwards [T.ae g, Lp.coeFn_zero ℝ 1 T.prob] with ω hg h0
    rw [Pi.sup_apply, hg, h0]
    rfl
  rw [← e, decode_approx, decode_approx, encode_posPart]

def isometry : Lp ℝ 1 T.prob →ₗᵢ[ℝ] E where
  __ := T.decode.toLinearMap
  norm_map' := T.norm_decode

end Tree

public theorem representation {x : ℕ → E} (hx : ∀ i, 0 ≤ x i) (hne : ∃ i, x i ≠ 0) :
    ∃ (μ : Measure Ω) (read : Lp ℝ 1 μ →ₗᵢ[ℝ] E),
      IsProbabilityMeasure μ ∧
      (∀ f, cost (read f) = ∫ ω, f ω ∂μ) ∧
      (∀ f, read f⁺ = (read f)⁺) ∧
      (∀ i, x i ∈ Set.range read) := by
  obtain ⟨h,e,hh,hc,hp,gen⟩ := freudenthal hx hne
  let T : Tree h := ⟨h, hh, le_rfl, e, hp⟩
  refine ⟨T.prob, T.isometry, T.probability hc, T.cost_decode, T.positive_decode,
    gen (LinearMap.range T.isometry.toLinearMap)
      T.isometry.isometry.isClosedEmbedding.isClosed_range ?_⟩
  intro i
  refine ⟨T.approx (Tree.bit i), ?_⟩
  change T.decode _ = _
  rw [T.decode_approx, T.encode_bit]
  exact inf_eq_left.mpr (sub_nonneg.mp (hp i).right)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani
