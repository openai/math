module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.DryDock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-! # Geometry of elliptic pools -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
open Common Plate AlgebraicGeometry
open scoped Common.Analytic

variable (E : EC ℚ) (p : E.qp.Pool)

public lemma integral : AlgebraicGeometry.IsIntegral E.qp.space.scheme.left :=
  E.integral_of_smooth_conn

public lemma pool_connected : ConnectedSpace p.obj.space.scheme.left := by
  have := integral E
  obtain ⟨y,_⟩ := p.range_ι.symm.subset p.genericPoint_mem
  have : Nonempty p.obj.space.scheme.left := ⟨y⟩
  have := isIntegral_of_isOpenImmersion p.ι.hom.scheme.left
  infer_instance

public lemma pool_paths : PathConnectedSpace (p.obj.pt archQ) := by
  have := integral E
  have : IsDominant p.ι.hom.scheme.left := by
    rw [isDominant_iff,DenseRange,p.range_ι]
    exact p.opens.2.dense ⟨_,p.genericPoint_mem⟩
  have : ConnectedSpace (E.qp.space.pt archQ) := E.connected_pt _
  have := p.ι.connected_pt_of_dense_open archQ
  have := p.obj.space.locallyPathConnected_pt archQ
  exact (pathConnectedSpace_iff_connectedSpace).mpr ‹_›

public lemma pool_le (h : p ≤ E.sap) : p.obj.BQ.LE 1 := by
  apply PathMark.Waterline.low_of_miss
  rw [← QP.Pool.commute h]
  rintro ⟨x,e⟩
  exact PathMark.Waterline.sap_miss E ⟨(QP.Pool.homOfLE h).pt archQ x,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
