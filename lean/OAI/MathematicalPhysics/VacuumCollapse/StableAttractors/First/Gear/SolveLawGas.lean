module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing

/-!
# Gear for gas
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

variable {d : ℕ}

def gasChannel : Channel (X d → X 3 → ℝ) :=
  ⟨_, _, ⟨pack, fun _ _ => pack_add⟩, fun t _ => pack_smul t⟩

abbrev gasLaw (w : ℕ) : @Lawful (X d → X 3 → ℝ) (gasGear w) _ _ :=
  letI : Gear (X d → X 3 → ℝ) := gasGear w
  show Lawful (X d → X 3 → ℝ) from {
    Tap := Unit
    ch _ := gasChannel
    valid_iff _ f := ⟨fun h => ⟨⟨h.1, trivial⟩, fun _ => h.2⟩, fun h => ⟨h.1.1, h.2 ()⟩⟩
    size_le _ _ _ := ⟨fun h _ => h, fun h => h ()⟩
    ext h k e := h.1.ext k.1 (e ())
    origin {f} h _ := by change pack f 0 = 0; exact mul_eq_zero_of_right _ (h.1.zeroX _)
    scale_ch _ t ht _ := pack_scale t ht
    rep_zero := ⟨.zero, trivial⟩
    rep_add h k := ⟨h.1.add k.1, trivial⟩
    rep_smul r _ h := ⟨h.1.smul r, trivial⟩
    rep_scale {t} _ {_} h := ⟨h.1.scale t, trivial⟩
    scale_add _ _ _ := rfl
    scale_smul _ _ _ := rfl
    scale_one f := funext fun x => congrArg f (one_smul ℝ x)
    scale_scale t s f := funext fun x => congrArg f (mul_smul s t x).symm
  }

instance : Lawful GasDir := gasLaw 2
instance : Lawful Br := gasLaw 4

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
