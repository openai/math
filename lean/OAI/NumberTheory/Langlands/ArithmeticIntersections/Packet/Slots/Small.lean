module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Micro
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport

/-!
# Small tests from stitching
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

namespace Fan

variable (h : A.Fan P Q R F)
include h

variable [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G] [Infinite ι]

theorem knot_limit (f : Profile G) :
    Tendsto (fun i => (A.knot f ((lens G).f i) P Q R).gap (A.row f P Q R F) / zMass i)
      thinU.f (𝓝 0) := by
  have row : A.row f P Q R F =
      (A.box R Q).cyl (A.obj (P.cut F)) (A.tri R Q f) := by
    rw [Slots.row, Ivl.corect_comm, box_comm, tri_dual, Ivl.cyl_eq (A.has_tri ..)]
    rfl
  rw [row]
  have px : A.Prism P R F := ⟨h.toSeams, h.pr, h.rp, h.cut, h.cut.trans_lt h.room⟩
  have z (P R Q : Chart G ι) :=
    (A.zRep_zObj 1 Q).ampSub (A.box P R) (A.tri P R f)
  have v := (z P Q R).inf (((A.zRep_zObj 1 R).amp (A.obj P)).cyl
    (A.zRep_zObj 1 Q) (A.zRep_hi_delta 1 P R))
  have w := z R Q (P.cut F)
  have e := Cut.gap_eq_zero.mpr (px.slide h.pq h.qr.symm f)
  have := (ZRank.cls_eq_zero_iff (v.bdd_gap w)).mp ((v.gap w).symm.trans e)
  simp only [pow_one] at this
  exact this

theorem smallTests : h.SmallTests := by
  intro f δ η hd he
  obtain ⟨i, hi, hm, hgap⟩ := ((tendsto_zMass.eventually (gt_mem_nhds hd)).and
    (((lens G).big_lim.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).and
      ((h.knot_limit f).eventually (gt_mem_nhds (half_pos he))))).exists
  change zMass i < δ at hi
  have hp := zMass_pos i
  have hm' : 1/2 * zMass i < ((lens G).big i).mass := (lt_div_iff₀ hp).mp hm
  refine ⟨_,_,_, ?_, ((lens G).tiny_le i).trans hi.le, (by linarith),
    ((lens G).big_le i).trans_lt hi,
    ((div_lt_iff₀ hp).mp hgap).le.trans ?_⟩
  · rw [← (lens G).symm i, test_dual]
    exact (lens G).test i
  · rw [show η/2*zMass i = η*(1/2*zMass i) by ring]
    exact mul_le_mul_of_nonneg_left hm'.le he.le

end Fan

theorem Scene.micro [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G]
    [Infinite ι] [A.DetectionLaws] [A.DivisorAlgebra] (h : A.Scene) :
    A.Micro :=
  h.micro_of_small fun fan => fan.smallTests

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
