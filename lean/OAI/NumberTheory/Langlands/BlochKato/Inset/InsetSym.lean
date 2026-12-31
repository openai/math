module

public import OAI.NumberTheory.Langlands.BlochKato.Inset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Badge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Spectators of compressed triangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset
open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} (A : Slots G ι S)
  (P : Chart G ι) (Q : Pack)

variable {A} (h : A.Mobile)
include h

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem smul_unit (g : Sym) (X) : g • unit A Q X = unit A (g • Q) X := by
  simp [unit,h g]


theorem smul_tile (g : Sym) (j s t) :
    g • tile A P Q j s t = tile A (g • P) (g • Q) j s t := by
  unfold tile Ivl.badge
  rw [Cut.smul_sup, Cut.smul_tensor, h.smul_slot, smul_unit Q h, ← h.smul_obj]
  rfl

omit h in
private theorem span_sym (g : Sym) {ι : Type} (X : ι → Cut S)
    (b : BddAbove (Set.range X)) :
    g • Cut.span X = Cut.span (fun i => g • X i) := by
  refine Eq.symm (Cut.span_eq ⟨?_, ?_⟩)
  · rintro _ ⟨i,rfl⟩
    exact (Cut.smul_le_smul g).mpr (Cut.le_span b i)
  · intro Y hy
    rw [← Cut.smul_le_smul g⁻¹, inv_smul_smul]
    apply Cut.span_le
    intro i
    rw [← Cut.smul_le_smul g, smul_inv_smul]
    exact hy (Set.mem_range_self i)

variable (m : A.MDS)
include m

theorem smul_tri (g : Sym) (f) :
    g • tri A P Q f = tri A (g • P) (g • Q) f := by
  unfold tri
  rw [Cut.smul_sup, span_sym]
  · rw [← h.smul_obj]
    simp only [smul_tile P Q h]
    rfl
  · exact ⟨_, by rintro _ ⟨_,rfl⟩; exact (has_tile P Q m ..).2⟩

theorem smul_triangle (g : Sym) (f) :
    g • triangle A P Q f = triangle A (g • P) (g • Q) f := by
  unfold triangle
  rw [span_sym]
  · simp only [smul_tri P Q h m]
  · exact ⟨_, by rintro _ ⟨_,rfl⟩; exact (has_tri P Q m _).2⟩

end Inset
end OAI.NumberTheory.Langlands.BlochKato
