module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Dual flags

Duality operation on workshop filtrations per `FlagGeneration.Pin.Arena`.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags Matrix

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

def dualF (F : ModuleFlag K I) : ModuleFlag K I := fun i => dotPerp (F (1-i))

lemma dualF_dualF (F : ModuleFlag K I) : dualF (dualF F) = F := by
  funext i
  simp only [dualF, dotPerp_dotPerp, sub_sub_cancel]

lemma dualF_jump (n : ℤ) :
    dualF (ModuleFlag.jump n : ModuleFlag K I) = ModuleFlag.jump (-n) := by
  funext i
  unfold dualF ModuleFlag.jump
  split_ifs <;> first | exact dotPerp_top | exact dotPerp_bot | omega

lemma dualF_map (F : ModuleFlag K I) (A : Matrix J I K) :
    dualF (F.map A) = (dualF F).comap Aᵀ :=
  funext fun _ => dotPerp_map ..

lemma dualF_comap (F : ModuleFlag K I) (A : Matrix I J K) :
    dualF (F.comap A) = (dualF F).map Aᵀ :=
  funext fun _ => dotPerp_comap ..

lemma dualF_good {F : ModuleFlag K I} (h : F.Good) : (dualF F).Good where
  anti := fun _ _ he => dotPerp_anti (h.anti (by omega))
  top := by
    obtain ⟨i,e⟩ := h.bot
    exact ⟨1-i, by rw [dualF, sub_sub_cancel, e]; exact dotPerp_bot⟩
  bot := by
    obtain ⟨i,e⟩ := h.top
    exact ⟨1-i, by rw [dualF, sub_sub_cancel, e]; exact dotPerp_top⟩

lemma dualF_plus (F : ModuleFlag K I) (G : ModuleFlag K J) :
    dualF (F.plus G) = (dualF F).plus (dualF G) := by
  ext i v
  simp only [ModuleFlag.mem_plus, dualF, mem_dotPerp]
  constructor
  · intro h
    constructor
    · intro w hw
      simpa [dotProduct, Fintype.sum_sum_type] using
        h (Sum.elim w 0) ⟨hw, Submodule.zero_mem (G _)⟩
    · intro w hw
      simpa [dotProduct, Fintype.sum_sum_type] using
        h (Sum.elim 0 w) ⟨Submodule.zero_mem (F _), hw⟩
  · rintro ⟨hl,hr⟩ w ⟨hw,hx⟩
    rw [dotProduct, Fintype.sum_sum_type]
    change (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) = 0
    rw [hl _ hw, hr _ hx, add_zero]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
