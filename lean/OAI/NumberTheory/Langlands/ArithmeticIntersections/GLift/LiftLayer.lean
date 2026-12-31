module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PersistenceSky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.Layer
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.LMS.Sequence

/-! # Evaluating all dyadic factors together, even for general states -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith EN Filter _root_.Topology

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
  (G : GLift N) [G.Sound]

set_option backward.isDefEq.respectTransparency.types false in
/-- There is one layer (here defined using multiplier 1) for use as
a.e. representative at all multipliers. In particular use it
simultaneously for the countable list of dyadic readings. -/
theorem layer {v : R.Place} {A : Lab K} (x : State (N.loc v) A) (t) :
    ∀ᵐ e ∂v.law, v.sections.rep (G.loc t v x) e =
      G.fiber t e ((G.horizon v).layer e x) := by
  have h := G.horizon_valid v
  obtain ⟨u,hu,hux⟩ := mem_closure_iff_seq_limit.mp (h.good.dense_reg A x)
  obtain ⟨f,hf,hx⟩ := h.layer_tendsto hux
  obtain ⟨g,hg,hy⟩ := v.sections.subseq_tendsto
    (((G.loc t v).continuous A).continuousAt.tendsto.comp (hux.comp hf))
  filter_upwards [hx,hy] with e hx hy
  refine tendsto_nhds_unique hy ?_
  refine (((G.fiber t e).continuous A).continuousAt.tendsto.comp
    (hx.comp hg.tendsto_atTop)).congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [h.layer (hu _)]
  exact (G.eval t e _ (hu _)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
