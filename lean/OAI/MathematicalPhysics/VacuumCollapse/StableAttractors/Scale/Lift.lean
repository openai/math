module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Lifting symbols from K to S

Immediate lift of the derivative bounds since K-subpower losses
are also S-subpower when K is at most polynomial in S.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift

set_option autoImplicit false

public section

variable {K S : Scale}
variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}

theorem sym (h : Lift K S) (hf : K.g.Sym k f x c s m) : S.g.Sym k f x c s m :=
  ⟨hf.uc, fun w hw hm => h.dom (hf.bound w hw hm)⟩

theorem drift (h : Lift K S) (hf : K.g.Drift k f x c s m) : S.g.Drift k f x c s m :=
  ⟨hf.uc, fun w hn hw hm => h.dom (hf.bound w hn hw hm)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
