module

public import OAI.NumberTheory.Langlands.ReplicationAmbient
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Mark.Place

/-!
# Stabilized geometry on finite registers

Paper 9 SW-R1. We define the data by choice at API level; the
specification identifies states on any placement with a locus in
the ambient system. Valid under the hypotheses of the stabilization
theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet Mark Lab EN

namespace Ambient

structure System (X : Type) where
  G : Geo finiteKit
  realize {A : Lab finiteKit} : Place A → State G A → X

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]

/-- Characterizing properties. -/
structure IsStabilization (M : Ambient X) (G : Geo finiteKit)
    (r : ∀ {A : Lab finiteKit}, Place A → State G A → X) : Prop where
  dist_eval {A : Lab finiteKit} (p) (x y : State G A) : dist (r p x) (r p y) = dist x y
  on {A : Lab finiteKit} (p) (x : State G A) : On p.wires (r p x)
  parallel {A : Lab finiteKit} (p) (x : State G A) : M.Parallel p.wires (r p x)
  surj (A : Lab finiteKit) (p : Place A) (x : X) :
    Holds p.wires x → M.Parallel p.wires x → ∃ y : State G A, r p y = x
  zero (A : Lab finiteKit) (p : Place A) : r p (0 : State G A) = 0
  anchor (A : Lab finiteKit) (p : Place A) (t) :
    r p (anchor G A t) = M.line p.wires t
  sends {A : Lab finiteKit} {p q : Place A} {c : Circuit} (h : p.Sends q c) (x : State G A) :
    c • r p x = r q x
  push {A B : Lab finiteKit} (p : Place B) (e : Gate A B) (x : State G A) :
    r p (push e x) = r (p.trans e.toEquiv.symm) x
  tens {A B : Lab finiteKit} (p : Place A) (q : Place B) (h) (x : State G A) (y : State G B) :
    r (p.prod q h) (x ⊗ₑ y) = M.tensor (r p x) (r q y)

theorem nonempty_geo (K : LabelKit) : Nonempty (Geo K) := by
  exact ⟨{
    carrier := fun _ => Unit
    complete := fun _ => inferInstance
    cat := fun _ => ⟨fun _ _ _ _ _ => ⟨(), fun _ => by simp⟩⟩
    unit := inferInstance
    act := fun _ _ => ()
    prod := fun _ _ => ()
    rate := fun _ => 0
    translate := fun _ _ => ()
    longitude := fun _ => 0
    act_refl := fun _ => rfl
    act_trans := fun _ _ _ => rfl
    act_zero := fun _ => rfl
    dist_act := fun _ _ _ => rfl
    act_prod := fun _ _ _ _ => rfl
    act_assoc := fun _ _ _ => rfl
    act_swap := fun _ _ => rfl
    act_unit := fun _ => rfl
    prod_zero := fun _ _ => rfl
    dist_prod := fun _ _ _ _ => by simp
    longitude_zero := fun _ => rfl
    translate_add := fun _ _ _ => rfl
    dist_translate := fun _ _ _ => by simp
    act_translate := fun _ _ _ => rfl
    translate_prod := fun _ _ _ => rfl
    anchor_control := fun _ _ _ _ _ => rfl
  }⟩

def sys (M : Ambient X) : System X :=
  letI : Nonempty (System X) := ⟨⟨Classical.choice (nonempty_geo _), fun _ _ => 0⟩⟩
  Classical.epsilon fun s => M.IsStabilization s.G s.realize

variable (M : Ambient X)

/-- The stabilized geometry. -/
def stab : Geo finiteKit := M.sys.G

/-- Realize on any placement. -/
def eval {A : Lab finiteKit} : Place A → State M.stab A → X := M.sys.realize

/-- Return an ambient point to a register. Effective on the locus
characterized in `IsStabilization.surj`. -/
def lift (A : Lab finiteKit) (p : Place A) (x : X) : State M.stab A :=
  Classical.epsilon fun y => M.eval p y = x

/-- The stabilization specification. -/
abbrev StabSpec : Prop := M.IsStabilization M.stab M.eval

end Ambient
end OAI.NumberTheory.Langlands.BlochKato
