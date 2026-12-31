module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Charge
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Lower price bound with savings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum.Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)

/-- The charge predicate with probe seed `V ⊗ R`. -/
abbrev Charge (R D : Cut S) (debt : ℝ) :=
  (T.gauge j).Charge (coinScale z) (fun s => P.V s ⊗ᵤ R) D debt

variable {P} {R D F H : Cut S} {debt r : ℝ}

theorem charge_mono (h : P.Charge R D debt) (le : R ≤ H) : P.Charge H D debt :=
  h.mono (.of_forall fun _ => Cut.tensor_mono le_rfl le)

variable [T2Space G]

theorem saving (h : P.Charge R D debt)
    (a : Apart p.wire R) (b : Apart p.wire H) (le : R ≤ H) (k : (T.gauge j).Paid H)
    (f : (T.gauge j).Flat F) (hr : 0 ≤ r)
    (d : ∀ᶠ s in thin z, Disjoint (P.X s ⊗ᵤ R) F)
    (bud : ∀ᶠ s in thin z, (T.gauge j).Budget r (fun W => W.cut (P.X s ⊗ᵤ R) ≤ W.cut F)) :
    scale z * D.gap F + r * (2 * R.rk - H.rk) ≤
      (T.gauge j).cash H + p.size * scale z * H.rk + scale z * debt := by
  have est := h.saving f hr (.of_forall fun s =>
    ⟨Cut.tensor_mono (P.v_sub s) le, P.packet_paid s k b⟩)
    (d.mono fun s dis => dis.mono_left (Cut.tensor_mono (P.v_le s) le_rfl))
    (bud.mono fun s bs => bs.mono fun W w =>
      (W.cut_mono (Cut.tensor_mono (P.v_le s) le_rfl)).trans w)
  apply (massScale z).le_const_iff.mp
  have m := (((P.seed_mass a).const_mul 2).sub (P.packet_mass b)).const_mul r
  refine ((est.of_coin.add m.ge).add (P.packet_upper k b)).transfer (.of_forall fun s => ?_)
  unfold coin
  exact le_of_eq (by ring)

theorem pay (h : P.Charge R D debt)
    (a : Apart p.wire R) (b : Apart p.wire H) (le : R ≤ H) (k : (T.gauge j).Paid H) :
    scale z * D.rk ≤ (T.gauge j).cash H + p.size * scale z * H.rk + scale z * debt := by
  simpa only [Cut.gap_bot, zero_mul, add_zero] using
    saving h a b le k (RawPP.Height.flat_bot _) le_rfl
      (.of_forall fun _ => disjoint_bot_right)
      (.of_forall fun _ => Space.Gauge.Budget.of_nonpos le_rfl)

theorem bid_lower (h : P.Charge R D 0) (a : Apart p.wire R) :
    scale z * D.rk ≤ (T.gauge j).bid (p.size * scale z) R := by
  have hd := mul_nonneg p.size_pos.le (scale_pos z).le
  obtain ⟨H, m⟩ := (T.gauge j).best_exists hd R
  have b : Apart p.wire H := a.mono (fun _ _ => m.supports)
  simpa only [m.cash_eq hd, mul_zero, add_zero] using pay h a b m.le m.paid

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
