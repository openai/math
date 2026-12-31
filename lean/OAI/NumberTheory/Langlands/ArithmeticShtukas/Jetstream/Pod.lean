module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Dose
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease

/-!
# Cabin assays

At each badge of a motion we read a *single* column of the motion,
at the vertex grade given by that badge (no spectators). Differential
entries are acting by the corresponding hop walk.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable {i : I}

-- Anchored hop coordinates

@[instance_reducible]
def seat (q : Hop M i n) (base : Grade) (v : Vtx n) : Atom (M.N i) Grade :=
  ⟨base + q.gain v, q.ped⟩

def leg (q : Hop M i n) (base : Grade) (mask : M.Mask i) (v w) (g : Edge v w) :
    Ent (M.R i) (M.bench i).A (seat q base v) (seat q base w) :=
  (q.walk mask g.le).regrade (add_sub_add_left_eq_sub ..).symm

variable (o : Office M D)

/-- Annual payload arena for each anchored motion. Uses file receipts. -/
@[instance_reducible]
def pod (q : Hop M i n) (base : Grade) (yaw : Vtx n → D) : Arena (o.lamp i).C n where
  obj v := (o.lamp i).eval (M.base i (seat q base v))
  edge v w g := (o.lamp i).eye.map (leg q base (o.mask i) v w g).eval
  hi v := (o.duo.hi (yaw v)).atom i _ (Office.file M i (word (seat q base v)))
  lo v := (o.duo.lo (yaw v)).atom i _ (Office.file M i (word (seat q base v)))

def Fare (s : Station I) (width : Vtx n → Qty) (yaw : Vtx n → D)
    (q : Motion M n) (k : ℕ) :=
  ∀ base m A, BadgeCube s width q base m A →
    Small s o.lamp m (fun i => (pod o (q i) (base i) yaw).hole k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
