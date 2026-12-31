module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.FRepHom
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Triangle from three representation moments
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open _root_.MeasureTheory Filter
open Complex
open scoped InnerProductSpace TensorProduct

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ]

namespace MomentTriangle

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def Mean (μ : Measure G) (f : G → E) (c : ℂ) (v : E) : Prop :=
  Continuous f ∧ (∫ x, f x ∂μ) = c • v

variable {f g : G → E} {c : ℂ} {v w : E}

omit [FiniteDimensional ℂ E] in
lemma Mean.int (h : Mean μ f c v) : Integrable f μ :=
  h.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℂ E] in
lemma Mean.add (h : Mean μ f c v) (k : Mean μ g c w) :
    Mean μ (fun x => f x + g x) c (v+w) :=
  ⟨h.1.add k.1, by rw [integral_add h.int k.int,h.2,k.2,smul_add]⟩

lemma Mean.map (h : Mean μ f c v) (L : E →ₗ[ℂ] F) :
    Mean μ (fun x => L (f x)) c (L v) :=
  ⟨L.continuous_of_finiteDimensional.comp h.1,
    (L.toContinuousLinearMap.integral_comp_comm h.int).trans (by rw [h.2,map_smul]; rfl)⟩

lemma inner_toLp (f g : C(G,E)) :
    ⟪ContinuousMap.toLp 2 μ ℂ f, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ =
      ∫ x, ⟪f x, g x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) μ,
    g.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with x hx hx'
  rw [hx,hx']

lemma norm_sq_toLp {a : ℝ} (f : C(G,E)) (h : ∀ x, ‖f x‖ = a) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 = a ^ 2 := by
  rw [← ofReal_inj, ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ContinuousMap.toLp 2 μ ℂ f)).symm.trans ?_
  rw [inner_toLp]
  simp [inner_self_eq_norm_sq_to_K, h]

lemma edge (f g : C(G,E)) {r : G → E}
    (fn : ∀ x, ‖f x‖ = ‖v‖) (gn : ∀ x, ‖g x‖ = ‖v‖)
    (h : Mean μ r c v) (e : ∀ x, ⟪f x, g x⟫_ℂ = ⟪v, r x⟫_ℂ) :
    dist (ContinuousMap.toLp 2 μ ℂ f) (ContinuousMap.toLp 2 μ ℂ g) =
      Real.sqrt (1-c.re) * Real.sqrt (2*‖v‖^2) := by
  rw [← Real.sqrt_sq dist_nonneg,dist_eq_norm,norm_sub_sq (𝕜 := ℂ),
    norm_sq_toLp f fn,norm_sq_toLp g gn,inner_toLp,
    ← Real.sqrt_mul' _ (by positivity)]
  simp_rw [e, integral_inner h.int,h.2,inner_smul_right,inner_self_eq_norm_sq_to_K]
  congr 1
  simp [← ofReal_pow]
  ring

lemma triangle {r : G → E} {a b : ℂ} (hv : v ≠ 0)
    (fn : ∀ x, ‖f x‖ = ‖v‖) (gn : ∀ x, ‖g x‖ = ‖v‖)
    (hf : Mean μ f a v) (hr : Mean μ r b v) (hg : Mean μ g c v)
    (e : ∀ x, ⟪f x, g x⟫_ℂ = ⟪v, r x⟫_ℂ) :
    |Real.sqrt (1-a.re) - Real.sqrt (1-b.re)| ≤ Real.sqrt (1-c.re) ∧
    Real.sqrt (1-c.re) ≤ Real.sqrt (1-a.re) + Real.sqrt (1-b.re) := by
  let X : C(G,E) := ContinuousMap.const _ v
  let Y : C(G,E) := ⟨f,hf.1⟩
  let Z : C(G,E) := ⟨g,hg.1⟩
  have e1 := edge X Y (fun _ => rfl) fn hf (fun _ => rfl)
  have e2 := edge Y Z fn gn hr e
  have e3 := edge X Z (fun _ => rfl) gn hg (fun _ => rfl)
  have p : 0 < Real.sqrt (2*‖v‖^2) := by positivity
  constructor
  · rw [← mul_le_mul_iff_left₀ p, ← abs_of_pos p, ← abs_mul]
    rw [abs_of_pos p, sub_mul, ← e1, ← e2, ← e3, dist_comm _ (ContinuousMap.toLp 2 μ ℂ Z)]
    apply abs_dist_sub_le
  · rw [← mul_le_mul_iff_left₀ p, add_mul, ← e1, ← e2, ← e3]
    exact dist_triangle ..

lemma left {X : G → Module.End ℂ E}
    (h : ∀ x, Mean μ (fun g => X g x) c x)
    (q : E ⊗[ℂ] F) :
    Mean μ (fun g => TensorProduct.map (X g) LinearMap.id q) c q := by
  induction q with
  | tmul x y =>
    simp_rw [TensorProduct.map_tmul]
    exact (h x).map ((TensorProduct.mk ℂ E F).flip y)
  | add x y hx hy =>
    simp_rw [map_add]
    exact hx.add hy

lemma right {Y : G → Module.End ℂ F}
    (h : ∀ x, Mean μ (fun g => Y g x) c x)
    (q : E ⊗[ℂ] F) :
    Mean μ (fun g => TensorProduct.map LinearMap.id (Y g) q) c q := by
  induction q with
  | tmul x y =>
    simp_rw [TensorProduct.map_tmul]
    exact (h y).map (TensorProduct.mk ℂ E F x)
  | add x y hx hy =>
    simp_rw [map_add]
    exact hx.add hy

lemma tensor {a b : ℂ}
    (X : G → E →ₗᵢ[ℂ] E) (Y : G → F →ₗᵢ[ℂ] F)
    (hx : ∀ x, Mean μ (fun g => X g x) a x)
    (hy : ∀ y, Mean μ (fun g => Y g y) b y)
    {q : E ⊗[ℂ] F} (hq : q ≠ 0)
    (hz : Mean μ (fun g => TensorProduct.map
      (X g).toLinearMap (Y g).toLinearMap q) c q) :
    |Real.sqrt (1-a.re) - Real.sqrt (1-b.re)| ≤ Real.sqrt (1-c.re) ∧
    Real.sqrt (1-c.re) ≤ Real.sqrt (1-a.re) + Real.sqrt (1-b.re) := by
  refine triangle hq ?_ ?_
    (left (X := fun g => (X g).toLinearMap) hx q)
    (right (Y := fun g => (Y g).toLinearMap) hy q) hz ?_
  · intro g
    exact (TensorProduct.mapIsometry (X g) .id).norm_map q
  · intro g
    exact (TensorProduct.mapIsometry (X g) (Y g)).norm_map q
  · intro g
    have h := TensorProduct.map_map (X g).toLinearMap (.id : Module.End ℂ F)
      (.id : Module.End ℂ E) (Y g).toLinearMap q
    rw [LinearMap.id_comp, LinearMap.comp_id] at h
    rw [← h]
    exact (TensorProduct.mapIsometry (X g) .id).inner_map_map q _

end MomentTriangle

open scoped Analysis.Langlands.Frobenius
open MomentTriangle

variable [Group G] [IsTopologicalGroup G] {X Y T : UDual G}

public lemma IsCentralMeasure.integral_act (h : IsCentralMeasure μ) (X : UDual G) (v : X.Space) :
    (∫ g, X.act g v ∂μ) = charMoment μ X • v := by
  let L : X.Mat →ₗ[ℂ] Module.End ℂ X.Space := (Matrix.toLpLinAlgEquiv 2).toLinearEquiv.toLinearMap
  refine ((L.flip v).toContinuousLinearMap.integral_comp_comm (X.integrable_ρ μ)).trans ?_
  rw [h.integral_ρ,map_smul]
  have e : L 1 = 1 := map_one (Matrix.toLpLinAlgEquiv 2)
  change _ • (L 1) v = _
  rw [e, Module.End.one_apply]

lemma moment (h : IsCentralMeasure μ) (X : UDual G) (v : X.Space) :
    Mean μ (fun g => X.act g v) (charMoment μ X) v :=
  ⟨X.urep.continuous_act v,h.integral_act X v⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
private lemma tensor_map (hm : 0 < (X.val * Y.val).mult T) :
    ∃ (f : T.Space →ₗ[ℂ] (X.Space ⊗[ℂ] Y.Space)) (v : T.Space), f v ≠ 0 ∧
      ∀ g, f (T.act g v) = TensorProduct.map (X.act g) (Y.act g) (f v) := by
  let Z := X.val * Y.val
  have hn : 0 < T.rep.homDim (X.rep.tensor Y.rep) := hm.trans_eq
    (T.val.rep_iso.symm.homDim (Z.rep_iso.symm.trans (X.val.rep_mul Y.val)))
  obtain ⟨f,hf⟩ := (FRep.homDim_pos ..).mp hn
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  refine ⟨f.toLinearMap,v,hv,fun g => ?_⟩
  have e : f (T.rep.ρ g v) = (X.rep.tensor Y.rep).ρ g (f v) := DFunLike.congr_fun (f.2 g) v
  exact e

/-- Vector triangle for the three character moments, using a unitary tensor model. -/
public lemma IsCentralMeasure.moment_triangle (h : IsCentralMeasure μ)
    (hm : 0 < (X.val * Y.val).mult T) :
    let d ρ := Real.sqrt (1 - (charMoment μ ρ).re)
    |d X - d Y| ≤ d T ∧ d T ≤ d X + d Y := by
  obtain ⟨f,v,hv,e⟩ := tensor_map hm
  refine tensor (fun g => (X.isom g).toLinearIsometry)
    (fun g => (Y.isom g).toLinearIsometry) (moment h X) (moment h Y) hv ?_
  have k := (moment h T v).map f
  simp_rw [e] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections
