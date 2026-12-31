module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Uplift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Crest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Crisp

/-!
# From a crest to Euclidean-width prices

Given motor data preserving asymptotic ranks.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands

open scoped Ac _root_.Topology
open Filter MeasureTheory Spindle

variable {I : Type} {c : Clock I} {D : Ac.{0}} [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {F : Frame c D}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Crest F E)

lemma dist_eq [PairAPI.{0}] (h : F.Valid) (x y : E) :
    dist x y = (g.put x).d (g.put y) := by
  have hx := g.gaussian x
  have hy := g.gaussian y
  obtain ⟨p⟩ := (PairAPI.pair h hx hy).wedge
  have s := p.gaussian (p.add_mem p.u_mem p.v_mem)
  rw [p.put_add p.u_mem p.v_mem, p.put_u, p.put_v, ← g.add] at s
  have a := p.norm_u h hx
  have b := p.norm_v h hy
  have d := p.d_put p.u_mem p.v_mem
  rw [p.put_u, p.put_v] at d
  rw [d, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [parallelogram_law_with_norm ℝ x y,
    parallelogram_law_with_norm ℝ p.u p.v, s.unique h (g.gaussian (x+y))]

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

variable (M : Motor (kit C) F)
include g in
public theorem fall [FiniteDimensional ℝ E] [QLinear C]
    [SingAPI D] [PairAPI.{0}] [KernelAPI]
    (duel : Junction.PlainTheorem) (hf : F.Valid) (l : M.Law) (cr : Crisp M) :
    Mountain C E := by
  have mass (X : Arbor c (kit C)) : len D (M.obj X) = X.mass := by
    have h := cr X X rfl (fun _ ↦ aid _)
    simp only [l.id, Length.rk_aid] at h
    exact (tendsto_nhds_unique h X.valid.size_limit)
  refine uplift ((glaze M g.put).deck_law l mass obs_law (fun x ↦ (g.gaussian x).toCharge)
    (scan M g.put g.zero cr)) rfl ((glaze M g.put).wire_law l hf (fun x ↦ ⟨_, g.gaussian x⟩)
      (dist_eq g hf)) ?_
  exact duel C (kit C) c.timer (obs c) (fun _ ↦ rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ trivial) obs_law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
