module

public import OAI.NumberTheory.Langlands.BlochKato.Fresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex
public import OAI.NumberTheory.Langlands.FreshChart

/-!
# Fresh charts as Early charts
-/

@[expose] public section

noncomputable section




namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart

open BlochKato
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

abbrev dawn (P : Chart G Early) : Chart G ℝ := P.reindex Subtype.val
abbrev young (P : Chart G ℝ) : Chart G Early := P.reindex (Function.invFun Subtype.val)

theorem fresh_dawn (P : Chart G Early) : P.dawn.Fresh 0 := by
  intro i h
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact j.2

theorem dawn_single (P : Chart G Early) (i : Early) (f) :
    (P.cut (.single i f)).dawn = P.dawn.cut (.single i.val f) := by
  rw [dawn, reindex_cut, Finsupp.mapDomain_single]

theorem young_dawn (P : Chart G Early) : P.dawn.young = P := by
  have e : Function.invFun Subtype.val ∘ (Subtype.val : Early → ℝ) = id :=
    funext (Function.leftInverse_invFun Subtype.val_injective)
  rw [young, dawn, reindex_reindex, e, reindex_id]

theorem dawn_young {P : Chart G ℝ} (h : P.Fresh 0) : P.young.dawn = P := by
  obtain ⟨Q,e⟩ : ∃ Q : Chart G Early, Q.dawn = P :=
    exists_reindex Subtype.val_injective (fun i hi => ⟨⟨i, h i hi⟩, rfl⟩)
  rw [← e, young_dawn]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart
