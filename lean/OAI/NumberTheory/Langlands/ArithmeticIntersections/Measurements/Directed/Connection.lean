module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Connecting output to subsequent input

Processes are composed by `Runs`. A process can be presented
with output before input of the same wire type at matched time
by a 2-stage decomposition: `Connection`. Any spectator ports
(earlier outputs and later inputs) can be carried along as
identity boxes in `Runs`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] (A B Z : Ports C)

def Connection (f : Mor (A ⊗ₚ Z).obj (B ⊗ₚ Z).obj) (g : Mor A.obj B.obj) : Prop :=
  ∃ (M : Ports C), ∃ p q, Runs A (M ⊗ₚ Z) p ∧ Runs (M ⊗ₚ Z) B q ∧
    f = opened p q ∧ g = p ≫ₐ q

variable {A B Z}

namespace Connection
variable {f : Mor (A ⊗ₚ Z).obj (B ⊗ₚ Z).obj} {g : Mor A.obj B.obj}

lemma props (h : Connection A B Z f g) :
    Runs (A ⊗ₚ Z) (B ⊗ₚ Z) f ∧ Runs A B g ∧ Feedback Z.obj f g := by
  obtain ⟨M, p, q, hp, hq, rfl, rfl⟩ := h
  refine ⟨?_, hp.seq hq, ⟨_, _, _, rfl, rfl⟩⟩
  apply (hp.tensor (.id _)).seq
  apply (Runs.rewire (.assoc ..)).seq
  apply ((Runs.id _).tensor (.rewire (.braid ..))).seq
  apply (Runs.rewire (.symm (.assoc ..))).seq
  exact hq.tensor (.id _)

end Connection

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}

lemma Price.Law.connection (hp : p.Law good)
    (ha : A.Good good) (hb : B.Good good) (hz : Z.Good good)
    {L : Type} [Finite L] {F : Format (H × ℝ) L} {s}
    {f : L → Mor (A ⊗ₚ Z).obj (B ⊗ₚ Z).obj} {g : L → Mor A.obj B.obj}
    (hs : F.LocalSum s)
    (h : ∀ i, Connection A B Z (f i) (g i)) :
    p.val A B F s g ≤ p.val (A ⊗ₚ Z) (B ⊗ₚ Z) F s f :=
  hp.feedback ⟨ha.pair hz, hb.pair hz, hs, fun i => (h i).props.1⟩
    (fun i => (h i).props.2.1) (fun i => (h i).props.2.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
