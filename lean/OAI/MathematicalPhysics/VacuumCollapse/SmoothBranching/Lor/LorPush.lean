module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Push-up (interface)

`PushUp` on a set says a causal trip with at least one timelike leg
can be replaced by a timelike trip with the same endpoints.
`PushOn` gives this on open subregions. These conditions isolate a step
in causal theory that holds for C¹ metrics but is not automatic in C⁰;
the rough conformal edge will need special estimates here.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open scoped Topology
variable {M : Mfd 4}

/-- Push-up for the causal and chronological relations within `U`. -/
structure PushUp (g : Lor M) (U : Set M) : Prop where
  left {x y z} : g.Chron U x y → g.Causal U y z → g.Chron U x z
  right {x y z} : g.Causal U x y → g.Chron U y z → g.Chron U x z

/-- Push-up in all open subregions. -/
def PushOn (g : Lor M) (U : Set M) : Prop :=
  ∀ V, IsOpen V → V ⊆ U → g.PushUp V

theorem PushOn.mono {g : Lor M} {U V : Set M} (h : g.PushOn U) (hVU : V ⊆ U) : g.PushOn V :=
  fun _ o s => h _ o (s.trans hVU)

theorem PushOn.pushUp {g : Lor M} {U : Set M} (h : g.PushOn U) (o : IsOpen U) : g.PushUp U :=
  h U o Set.Subset.rfl

class PushAPI : Prop where
  pushOn {M : Mfd 4} {g : Lor M} {U : Set M} : g.Regular 1 U → g.PushOn U
  of_locally {M : Mfd 4} {g : Lor M} {U : Set M} :
    g.GoodOn U → (∀ x ∈ U, ∃ S ∈ 𝓝 x, g.PushOn S) → g.PushOn U

namespace PushOn
export PushAPI (of_locally)
end PushOn

namespace Regular
export PushAPI (pushOn)

theorem pushUp [PushAPI] {g : Lor M} {U : Set M} (h : g.Regular 1 U) : g.PushUp U :=
  h.pushOn.pushUp h.isOpen

end Regular

variable {g h : Lor M} {U : Set M}

theorem PushUp.change (p : g.PushUp U) (s : g.SameCones h) : h.PushUp U where
  left := by rw [← s.chron, ← s.causal_rel]; exact p.left
  right := by rw [← s.chron, ← s.causal_rel]; exact p.right

theorem SameCones.pushUp (s : g.SameCones h) : g.PushUp = h.PushUp :=
  funext fun _ => propext ⟨fun p => p.change s, fun p => p.change s.symm⟩

theorem SameCones.pushOn (s : g.SameCones h) : g.PushOn = h.PushOn := by
  unfold PushOn
  rw [s.pushUp]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
