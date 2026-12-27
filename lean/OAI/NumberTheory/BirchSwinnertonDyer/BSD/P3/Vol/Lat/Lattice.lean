module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Compatibility with intrinsic closedness and lattice criterion
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable [P.Saturated]

section

variable (X : Lat P)

theorem lattice : LCLattice (Subobject.mk X.incl) :=
  (IsLatticeMap.iff_lattice.mp X.isLatticeMap).1

theorem closed_lat : X.arch.gauge.Closed X.L := by
  have h := (X.finite.isLC.isClosed_iff _).mpr X.lattice.closed
  rwa [Balls.IsClosed, Subobject.part_mk] at h

theorem discrete_limit : Tendsto X.dcost (𝓝[>] 0) (𝓝 0) :=
  X.discrete.limit_image X.finite.isLC X.incl X.isForm.image_closed

theorem compact_limit : Tendsto X.ccost atTop (𝓝 0) := by
  have h := X.arch.gauge.compact_limit _ X.lattice.compact
  rw [Subobject.part_mk] at h
  exact h

theorem closed_preimage_L {Y : Ban ℝ P} (hy : Y.Finite) (f : Y.obj ⟶ X.arch.obj) :
    Y.gauge.Closed (X.L.preimage f) := by
  have h := (hy.isLC.isClosed_iff _).mpr (hy.lc.closed_pull f _ X.lattice.closed)
  rwa [Balls.IsClosed, Subobject.part_pull, Subobject.part_mk] at h

theorem dcost_ne_top (r : ℝ) : X.dcost r ≠ ∞ := by
  have hd := X.lattice.discrete
  have h := (X.finite.isLC.discrete_sub_iff
    ((X.finite.isLC.isClosed_iff _).mpr X.lattice.closed) (Real.exp_pos r)).mp hd
  rw [Subobject.part_mk] at h
  exact ne_top_of_le_ne_top h (X.dcost_mono (by linarith [Real.add_one_le_exp r]))

theorem ccost_ne_top {r : ℝ} (hr : 0 < r) : X.ccost r ≠ ∞ := by
  have h := (X.finite.isLC.compact_quot_iff
    ((X.finite.isLC.isClosed_iff _).mpr X.lattice.closed) hr).mp X.lattice.compact
  rw [Subobject.part_mk] at h
  exact h

end

namespace HasBox

open BoxData

variable {A : Type} {X : A → Lat P}

theorem closed_H (hx : HasBox X) : (BoxData.arch X).gauge.Closed (H X) :=
  Balls.Closed.iInf fun j ↦ (X j).closed_preimage_L (BoxData.finite X hx) (π X j)

theorem lattice (hx : HasBox X) : IsLatticeMap (BoxData.incl X) := by
  have := hx.countable
  have hf := BoxData.finite X hx
  refine IsLatticeMap.iff_lattice.mpr ⟨(hf.isLC.lattice_iff _).mpr ?_,hf⟩
  rw [Balls.IsClosed, Subobject.part_mk, hx.image]
  have hd : (BoxData.arch X).dcost (H X) 1 ≠ ∞ :=
    (dcost_H X 1).trans_ne (hx.sum_dcost_ne_top 1)
  have hc := ne_top_of_le_ne_top (hx.sum_ccost_ne_top zero_lt_one) (ccost_H X 1)
  exact ⟨hx.closed_H, ⟨1,zero_lt_one,hd⟩, ⟨1,zero_lt_one,hc⟩⟩

end HasBox
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
