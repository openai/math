module

public import OAI.Analysis.Langlands.Energy.MeshAPI
import OAI.Analysis.Langlands.Energy.Control
import OAI.Analysis.Langlands.Energy.Edit
import OAI.Analysis.Langlands.Energy.CleanRate

/-! Mesh costs via jumps. -/

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

public theorem meshAPI : MeshAPI := by
  constructor
  intro A hA
  let C := editCost (A * (1+2))
  have hC : 0 ≤ C := editCost_nonneg (by positivity)
  refine ⟨C,hC,?_⟩
  intro G G₀ _ _ _ _ _ _ _ _ _ _ _ _ _ F Ω p _ he hp ht
  let E : Profile G → _ := fun f ↦ F f.signal
  have hb {α} {l : TimeGroup G₀ → α} {D b} (h : Rate l D b) :
      MeshBudget E (l ∘ TimeGroup.map p) b (editCost (A * (D+2))) := by
    have hq : Ω {z | |z.1.toAdd| ≤ 1 ∧ (1 : G →ₜ* Unit) z.2 ≠ 1} ≤
        ENNReal.ofReal (A * (1+0)) := by simp
    have hh := (h.clean hp hA ht le_rfl hq).budget he
    rw [add_zero] at hh
    exact hh.coarsen (fun _ _ h ↦ congrArg Prod.fst h)
  have hm : MeshLaw E p C := ⟨fun h ↦ hb h.rate⟩
  refine ⟨BoxLaw.of_budgets hC hm ?_, hm,
    fun _ _ hd hq ↦ ⟨fun h ↦ (h.rate.clean hp hA ht hd hq).budget he⟩⟩
  intro B γ
  let D := max 1 ((1+B)/γ)
  have hD : 1 ≤ D := le_max_left ..
  exact ⟨editCost (A * (D+2)), editCost_nonneg (by positivity), fun {_} h ↦ hb (rate_thin h)⟩

end OAI.Analysis.Langlands.Energy
