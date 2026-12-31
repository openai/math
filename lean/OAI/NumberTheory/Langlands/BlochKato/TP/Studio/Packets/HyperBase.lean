module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Input
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets

variable (P : Packets K) (b : ℕ → ℝ)

def bar : Bar (Pole K) (Seam K) ℝ where
  bed := P.bed b
  null := P.null.toAddSubgroup
  sep p q := p.Apart 1 q

@[simp] lemma bar_bed : (P.bar b).bed = P.bed b := rfl

lemma bar_null (d : Paint K) : (P.bar b).Null d ↔ P.Null d := Iff.rfl

lemma bar_ok (hb : 0 ≤ b) : (P.bar b).OK where
  bed := P.ok hb
  rug _ := rfl
  gratis := allows_of_null
  exchange {x bill} _ h := by
    change P.Allows x bill.1 bill.2 at h
    obtain ⟨q,hq,h⟩ := h
    have u (i) : (P.bar b).Piece x (arm q i) (q i true) :=
      ⟨hq.nonneg _ _, le_add_of_nonneg_right (hq.nonneg _ _), hq.plus i⟩
    exact ⟨arm q false, arm q true, _, _,
      ⟨hq.arm_nonneg _, hq.arm_nonneg _, hq.arm_mem _, hq.arm_mem _, hq.apart⟩,
      u _, u _, h⟩

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
