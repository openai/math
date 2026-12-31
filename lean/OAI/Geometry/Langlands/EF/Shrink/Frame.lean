module

public import OAI.Geometry.Langlands.EF.Shrink.Links

/-!
# EF Shrink: frames

The payload state at an intermediate layer: slot geometry replicated in a deck of
upper lanes, terminal tensor along row-links, small dictionary labels controlling the
table and widths at each cell.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Page

/-- The upper cube in the page-node indices. -/
structure Fibration (s : Scale) (u : ℕ) where
  B : Type
  [finite : Fintype B]
  node : B × Face u ≃ Node s

attribute [instance] Fibration.finite

variable {s : Scale} {u : ℕ}

/-- Joint shift in upper and row lanes. -/
def Fibration.twist (f : Fibration s u) (h : Face u × Row s) (v : Cell s) : Cell s :=
  let a := f.node.symm v.1
  (f.node (a.1, a.2 + h.1), v.2 + h.2)

/-- Frame geometry: live nodes and link geometry symmetric under upper+row translation.
Pin slots need not respect upper symmetry. -/
structure Rack (f : Fibration s u) (p d : ℕ) (P : Type) where
  live : Node s → Bool
  links : Links s (Fin d)
  pins : Pins s p P
  lives (v i) : live (links.pull (v, i)).1 = live v
  live_twist (h v) : live (f.twist h v).1 = live v.1
  src_twist (h v i) :
    links.src (f.twist h v, i) = (f.twist h (links.src (v, i)).1, (links.src (v, i)).2)

/-- Live cells (those of the active shape). -/
abbrev Rack.Active {f : Fibration s u} {p d : ℕ} {P : Type} (r : Rack f p d P) :=
  {v : Cell s // r.live v.1 = true}

/-- Dictionaries, with symbolic bounds specified separately. -/
structure Schema (s : Scale) (d u : ℕ) where
  fib : Fibration s u
  P : Type
  [finP : Fintype P]
  X : Type
  [finX : Fintype X]
  width : X → Fin d → ℕ
  table : X → (P → Wire) → Table d
  small (x z a b) : |table x z a b| ≤ 1

attribute [instance] Schema.finP Schema.finX

namespace Schema

variable {p d : ℕ}

abbrev Floor (S : Schema s d u) (p : ℕ) := Rack S.fib p d S.P

/-- Complexity bound on slots, labels, and local arity (excluding pin slots). -/
structure Fits (S : Schema s d u) (v : ℕ) : Prop where
  pins : Fintype.card S.P ≤ v
  states : Fintype.card S.X ≤ 2^v
  width (x i) : S.width x i ≤ s.f * v

def widthAt (S : Schema s d u) (live : Bool) (x : S.X) (i : Fin d) : ℕ :=
  if live then S.width x i else 0

def tableAt (S : Schema s d u) (live : Bool) (x : S.X) : (S.P → Wire) → Table d :=
  if live then S.table x else fun _ _ _ => 1

/-- Width vector on active network; this is the input to energy boxes. -/
def widths (S : Schema s d u) (r : S.Floor p) (x : Cell s → S.X) :
    r.Active × Fin d → ℕ :=
  fun a => S.width (x a.1.1) a.2

/-- Evaluate; inactive cells do not interact, have zero widths and contribute one. -/
def tensor (S : Schema s d u) (r : S.Floor p) (x : Cell s → S.X) : (Fin p → Packet s) → ℤ :=
  terminalTensor r.links r.pins
    (fun a => S.widthAt (r.live a.1.1) (x a.1) a.2)
    (fun v => S.tableAt (r.live v.1) (x v))

end Schema

end OAI.Geometry.Langlands.EF.Shrink
