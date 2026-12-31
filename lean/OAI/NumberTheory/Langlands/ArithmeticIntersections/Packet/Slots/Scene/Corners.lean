module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Abundance

/-!
# Climbing after lossless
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
  {P Q : Chart G ι} {X Y : Cut S}
  {d e : ℝ} {W K : Chart G ι → Cut S}

namespace Scene

variable [Uncountable ι] [A.DetectionLaws] [A.DivisorAlgebra]

open scoped Abundance in
theorem corners (h : A.Scene) : A.Corners where
  inv_whole := h.inv_whole
  inv_cell := h.inv_cell
  readout hw hk f := h.readout hw hk f
  dual := A.corner_dual
  edge := h.edge
  nonneg hw hk := h.nonneg_corner hw hk
  le_edge hw hk := h.le_edge hw hk
  budget hk := h.budget hk
  climb {f b t} hl hb _ B {d d' e} hd hd' he := by
    obtain ⟨g,mg⟩ := exists_profile_mass G (sub_nonneg.mpr hd'.le)
    let X (i : ι) := A.slotDivisor (.single i g)
    have deg (i) : (X i).deg = d' - d := by simp [X, mg]
    have small (i) : (X i).deg < d' := by rw [deg]; linarith
    have null (c : ℝ) (hc : d' - d < c - b) :
        ∀ᶠ i in cocountable, A.corner f c e (X i) B = 0 := by
      filter_upwards [hl B c e (by linarith) he] with i hi
      rw [show (X i).val = A.cell (.single i g) from funext (A.slotDivisor_apply _)]
      exact hi g (mg.trans_lt hc)
    have l := null d' (by linarith)
    constructor
    · obtain ⟨i,xi⟩ := l.exists
      have r := h.whole_bound (B.invariant e) f _ (small i)
      rwa [xi, sub_zero, deg, sub_sub_cancel] at r
    intro D hD
    obtain ⟨i,xi,xi'⟩ := (l.and (null (d'-D.deg) (by linarith))).exists
    -- Adding X first costs no rank by xi.
    -- Adding it last, either: cost bounded by xi'.
    have e₁ := h.increments (B.invariant e) f _ D (small i)
    rw [xi, deg, sub_sub_cancel] at e₁
    have e₂ := (h.increments (B.invariant e) f D (X i) (d := d') (by linarith)).1
    rw [xi', add_comm] at e₂
    have e₃ := h.div_mono (B.invariant e) f (show D ≤ X i + D from le_add_self) d'
    obtain ⟨r,s⟩ := e₁
    constructor <;> linarith

end Scene
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
