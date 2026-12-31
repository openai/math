module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
public import OAI.NumberTheory.Langlands.Port.PortObserve
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.Port.PortTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-! # Equal heights for weft joins -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire

open Arith

variable [Port.Observe]
  [EpochAmplification] {B : Base} [B.Valid] [B.R.Ambient] {P : PrimePlaces B.R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] {m : PrimeMotion P G}
  {Q Q' : EpochWire B.R G} {w : ℝ}
  {C : B.R.Bundle} {ι : Sort*}

set_option backward.isDefEq.respectTransparency.types false in
theorem Good.height_weft
    (h : Q.Good m w) (h' : Q'.Good m w)
    (hm : m.Valid) (hh : m.Horizon) (hr : Q.bundle.rank = Q'.bundle.rank)
    (hc : 0 < C.rank)
    (f : ι → Profile G) (Y : ι → C.Cut) :
    (Q.bundle.tensor C).height (⨆ i, (Q.slot (f i)).tensor (Y i)) =
      (Q'.bundle.tensor C).height (⨆ i, (Q'.slot (f i)).tensor (Y i)) := by
  obtain ⟨A,p,q,hA,ha,hpq⟩ := EpochAmplification.match_slots hm hh h h'
  have rk (A : B.R.Bundle) : (A.tensor C).rank = A.rank * C.rank := B.R.rank_tensor ..
  have deg (A : B.R.Bundle) (hA : A.Neutral) : (A.tensor C).deg = A.rank * C.deg := by
    rw [show A.rank = _ from (B.R.rank_iso A.iso).symm]
    exact (B.R.deg_tensor A.obj C.obj).trans (by rw [hA.obj.deg, zero_mul, add_zero]; rfl)
  have pos : 0 < (A.tensor C).rank := by rwa [rk, ha, one_mul]
  have aux (Q : EpochWire B.R G) (h : Q.Good m w) (p : BPort Q.bundle A) :
      (Q.bundle.tensor C).d (⨆ i, (Q.slot (f i)).tensor (Y i)) =
        (Q.bundle.rank : EReal) *
        (A.tensor C).d (⨆ i, (p.cut (Q.slot (f i))).tensor (Y i)) := by
    have hs : (A.tensor C).deg * (Q.bundle.tensor C).rank =
        (Q.bundle.tensor C).deg * (A.tensor C).rank := by
      rw [deg _ hA, deg _ h.neutral, rk, rk]; ac_rfl
    have setup : (p.tensor (.refl C.inB)).cut (⨆ i, (Q.slot (f i)).tensor (Y i)) =
        ⨆ i, (p.cut (Q.slot (f i))).tensor (Y i) := by
      simp only [Port.cut_iSup, Port.cut_tensor, Port.cut_refl]
    rw [← setup, Port.d_cut_of_slope _ hs pos, ← mul_assoc, ← EReal.coe_mul, rk, rk,
      mul_div_mul_right _ _ hc.ne', mul_div_cancel₀ _ h.rank_pos.ne', ha, EReal.coe_one, one_mul]
  unfold Bundle.height
  rw [aux Q h p, aux Q' h' q, hr]
  simp only [hpq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire
