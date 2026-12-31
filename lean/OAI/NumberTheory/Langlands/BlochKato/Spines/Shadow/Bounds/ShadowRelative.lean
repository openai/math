module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder

import OAI.NumberTheory.Langlands.CutWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Relative comparison on a horizontal interval
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
variable {T : Stage G ℝ S} {p : Pack} {W : S.Window}
    {B : ℝ → Cut S} {D : ℝ → Cut W.dst}

theorem Bounds.relative {I V : Ivl S} (b : Bounds T p I.hi W B D)
    (hD : D W.scale = W.cut I.hi) (lo : V.lo = ⊥)
    (has : V.Has (B W.scale)) (sz : V.size (B W.scale) = W.scale)
    (bare : V.Bare) (apart : Apart I V) (a : Apart I (B W.scale))
    {X Y} (h : Shadow T p I.hi W B D X Y) (low : (I ⊗ᵥ V).lo ≤ X) :
    (W.interval I).size Y ≤ (I ⊗ᵥ V).size (X ⊓ V.cyl I (B W.scale)) := by
  have clip := b.rank (b.clip hD h)
  rw [Ivl.tensor_comm] at low ⊢
  have s := Ivl.size_cyl' has bare apart a
  have r := (V ⊗ᵥ I).size_sup_add_size_inf X (V.cyl I (B W.scale))
  have u := (V ⊗ᵥ I).size_sup_add_size_inf X (I.hi ⊗ᵤ B W.scale)
  have eq : X ⊔ V.cyl I (B W.scale) = X ⊔ I.hi ⊗ᵤ B W.scale := by
    rw [Ivl.cyl,Ivl.rect,sup_comm _ (V ⊗ᵥ I).lo,← sup_assoc,
      sup_of_le_left low,Cut.tensor_comm]
  rw [eq,s,sz] at r
  have k : (I.hi ⊗ᵤ B W.scale).rk = I.hi.rk * W.scale := by
    rw [Cut.rk_tensor (bare.has has) a.symm.hiK]
    congr 1
    simpa [Ivl.size,lo] using sz
  simp only [Ivl.size,Ivl.rk,k] at u r
  simp [Ivl.size]
  linarith only [clip,r,u]

end OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow
