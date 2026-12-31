module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Domain

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

def high : Wing → ℝ
  | .past => 7/5
  | .future => 1

/-- Strict interior in the cylinder. -/
def core (w : Wing) (A : ℝ) : Set Pt :=
  {p | w.start A < Real.exp p.t ∧ p.x ∈ Ioo 0 w.high ∧ p.q ≠ 0}

theorem core_domain {w : Wing} {A : ℝ} {p : Pt} (hp : p ∈ w.core A) : w.domain A p := by
  refine ⟨hp.1.le, ?_, hp.2.2⟩
  cases w
  · exact ⟨hp.2.1.1.le, hp.2.1.2.le⟩
  · exact ⟨hp.2.1.1, hp.2.1.2.le⟩

theorem isOpen_core (w : Wing) (A : ℝ) : IsOpen (w.core A) :=
  (isOpen_lt continuous_const (Real.continuous_exp.comp continuous_fst.fst)).inter
    ((isOpen_Ioo.preimage continuous_fst.snd).inter
      (isOpen_ne_fun continuous_snd continuous_const))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
