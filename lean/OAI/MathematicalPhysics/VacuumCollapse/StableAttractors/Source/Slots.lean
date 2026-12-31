module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase

/-!
# Wave slot indexing [V] F3

Configuration-dependent slots with no other data dependencies. The non-leading
coefficient slots are indexed by non-root nodes of a fixed finite tree (the
error-cancellation tree). Each node also specifies a spatial word to apply to
the message.

In indexing terms of the local wave operator we replace time derivatives by the
comoving derivative `D_*` of [V] F2. Put spatial derivatives on the outside,
e.g., the mixed term uses `∂ᵢ D_*`. Expand coefficients in Taylor to degree D.
After removing the indicial term, each remaining Taylor term gives an edge type.

Giving an edge cost 1 + (number of v multipliers), prune the tree at cumulative
cost D. This controls the number of moments needed: indeed this edge cost
equals the contribution to Word.cost. Also, every edge gain is at least
0.1 * common angular weight * cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- Labels for differential terms (not including their coefficients). -/
inductive Op
  | time2
  | mixed (i : Fin 3)
  | space2 (i j : Fin 3)
  | time
  | space (i : Fin 3)
  | value
deriving DecidableEq, Fintype

/-- Spatial derivative indices. -/
def Op.dx : Op → List (Fin 3)
  | .mixed i | .space i => [i]
  | .space2 i j => [i, j]
  | _ => []

/-- Taylor term index: differential term and spatial monomial.
We use words, hence may have many terms for one multiindex. -/
abbrev Term (c : Config) := Op × TapeIdx (Fin 3) c.D

variable {c : Config}

def Term.vars (i : Term c) : List (Fin 3) := i.2.val

def Term.word (i : Term c) : Word :=
  i.vars.map Letter.mul ++ i.1.dx.map Letter.diff

/-- Taylor terms kept in `L − indicial`. Other coefficients vanish by alignment. -/
def Term.keep (t : Term c) : Bool :=
  let w := t.vars
  match t.1 with
  | .mixed i | .space i => !(i == 0 && w.isEmpty)
  | .space2 i j =>
      if i = 0 ∧ j = 0 then
        !((0 ∉ w && w.length ≤ c.N+1) || w == [0])
      else
        !((i == 0 || j == 0) && 0 ∉ w && w.length ≤ c.N)
  | _ => true

abbrev Edge (c : Config) := {t : Term c // t.keep}

def Edge.word (i : Edge c) : Word := .prim :: i.val.word

def pathWord (l : List (Edge c)) : Word := l.flatMap Edge.word

/-- Tree node, leaf-end first. -/
@[ext] structure Node (c : Config) where
  val : List (Edge c)
  property : (pathWord val).cost ≤ c.D
deriving DecidableEq

def root (c : Config) : Node c := ⟨[], Nat.zero_le _⟩

def Node.word (n : Node c) : Word := pathWord n.val

theorem pathWord_cost_cons (e : Edge c) (l : List (Edge c)) :
    (pathWord (e :: l)).cost = e.word.cost + (pathWord l).cost := by
  simp only [Word.cost, pathWord, List.flatMap_cons, List.map_append, List.sum_append]

theorem length_le_pathWord_cost (l : List (Edge c)) :
    l.length ≤ (pathWord l).cost := by
  induction l with
  | nil => exact le_rfl
  | cons i l h =>
    rw [List.length_cons, pathWord_cost_cons, Nat.add_comm]
    exact add_le_add (by simp [Word.cost, Edge.word, Letter.cost]) h

theorem Node.length_le (n : Node c) : n.val.length ≤ c.D :=
  (length_le_pathWord_cost _).trans n.property

instance : Fintype (Node c) :=
  let f (n : Node c) : TapeIdx (Edge c) c.D := ⟨n.val, n.length_le⟩
  Fintype.ofInjective f (fun _ _ h => Node.ext (congrArg TapeIdx.val h))

/-- Non-root node. -/
abbrev Twig (c : Config) := {n : Node c // n ≠ root c}

/-- Real slot indices: each of two columns has four lift freedoms and
one tensor-valued coefficient per non-root node. -/
inductive Tone (c : Config)
  | lead (j : Fin 2) (i : Fin 4)
  | high (n : Twig c) (j : Fin 2) (i : ER.IdS)
deriving DecidableEq, Fintype

/-- Wave slots. -/
abbrev Voices (c : Config) := Tone c → ℝ

/-- All slots. -/
abbrev Slots (c : Config) := Frame c × Voices c

def Voices.lead (w : Voices c) (j : Fin 2) : X 4 := fun i => w (.lead j i)

def Voices.high (w : Voices c) (n : Twig c) (j : Fin 2) : Ten ℝ :=
  fun i => w (.high n j i)

abbrev Slots.Valid (s : Slots c) := s.1.Valid
def Slots.pose (s : Slots c) : Pose c := s.1.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
