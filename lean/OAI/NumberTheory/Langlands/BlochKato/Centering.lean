module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form

/-!
# Centering divisors

We may adjust a divisor by a principal to center both degrees.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

lemma Section.DivSys.pr_deg (D : DivSys) (w : Width) : ∃ p : D.pr, D.deg p = w := by
  obtain ⟨p,-,hp⟩ := D.axis false zero_le_one
  obtain ⟨q,-,hq⟩ := D.axis true zero_le_one
  refine ⟨w false • p + w true • q, ?_⟩
  rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    map_add, map_smul, map_smul, hp, hq]
  funext i
  cases i <;> simp [wp]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem Surface.denseRange_center (B : Surface G) (h : DenseRange B.score.vec) :
    DenseRange (fun d : {d | B.D.deg d = 0} => B.cls d.val) := by
  apply (B.denseRange_cls h).mono
  rintro _ ⟨d, rfl⟩
  obtain ⟨p,hp⟩ := B.D.pr_deg (B.D.deg d)
  exact ⟨⟨d - p, show B.D.deg _ = 0 by rw [map_sub, hp, sub_self]⟩, by simp⟩

end OAI.NumberTheory.Langlands.BlochKato
