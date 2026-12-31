module

public import OAI.NumberTheory.Langlands.RSModel
public import OAI.NumberTheory.Langlands.RS.Packet
public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.HilbRep.LocalSmooth

/-!
# Family of local fibers from a family of local representation classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AutoFamily

open RS

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutoFamily F n)

/-- Family in the Rankin–Selberg fiber format at all places. -/
abbrev toFamily : Family n F
  | .finite v => (π (.finite v)).rep.sm.fiber
  | .infinite v => (π (.infinite v)).rep.archFiber

/-- Inclusion of local vectors. -/
def fiberVal : ∀ v, (π.toFamily v).V →ₗ[ℂ] (π v).rep
  | .finite v => (π (.finite v)).rep.smVal
  | .infinite v => (π (.infinite v)).rep.sVal.toLinearMap

theorem fiberVal_injective (v) : Function.Injective (π.fiberVal v) := by
  cases v with
  | finite v => exact (π (.finite v)).rep.smVal_injective
  | infinite _ => exact HilbRep.Smooth.val_injective

theorem fiberVal_act (v) (g) (x) :
    π.fiberVal v ((π.toFamily v).act g x) = (π v).rep.ρ g (π.fiberVal v x) := by
  cases v <;> rfl

theorem range_fiberVal (v) :
    (π.fiberVal v).range = (π v).rep.localSmooth := by
  cases v with
  | finite v =>
    rw [HilbRep.localSmooth_nonarch]
    exact Submodule.range_subtype _
  | infinite _ =>
    rw [HilbRep.localSmooth_arch]
    rfl

theorem fiberVal_mem (v) (x) :
    π.fiberVal v x ∈ (π v).rep.localSmooth := by
  rw [← π.range_fiberVal]
  exact ⟨x, rfl⟩

end OAI.NumberTheory.Langlands.AutoFamily
