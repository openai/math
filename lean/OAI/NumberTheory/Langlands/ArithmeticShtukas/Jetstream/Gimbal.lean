module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Pod

/-!
# Episode gimbal

Yearly lift-frame and dose to clear it. In use `room` is an ambient column,
`hi` and `lo` its cuts. For each assay we choose any lifts we can
of the entries acting on these rooms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}


structure Arc (M : Machine I) (i : I) (n : ℕ) where
  spot (v : Vtx n) : Atom (M.N i) Grade
  step (v w) (g : Edge v w) : Ent (M.R i) (M.bench i).A (spot v) (spot w)

@[instance_reducible]
def route (q : Hop M i n) (mask : M.Mask i) (base : Grade) : Arc M i n where
  spot := seat q base
  step := leg q base mask

@[instance_reducible]
def direct (q : Hop M i n) (mask : M.Mask i) : Arc M i n where
  spot := q.atV
  step _ _ g := q.walk mask g.le

structure Gimbal (M : Machine I) (D : Type) (C : I → Ac.{0}) [∀ i, Abel (C i)] where
  mask (i : I) : M.Mask i
  room {i : I} (x : Atom (M.N i) Grade) : C i
  takes {i : I} {x y} : Ent (M.R i) (M.bench i).A x y → Mor (room x) (room y) → Prop
  high {i : I} (yaw : D) (x) : Sb (@room i x)
  low {i : I} (yaw : D) (x) : Sb (@room i x)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)


def Arrow (r : Arc M i n) :=
  ∀ v w, Edge v w → Mor (p.room (r.spot v)) (p.room (r.spot w))

def Flies (r : Arc M i n) (e : p.Arrow r) :=
  ∀ v w g, p.takes (r.step v w g) (e v w g)

@[instance_reducible]
def assay (r : Arc M i n) (yaw : Vtx n → D) (e : p.Arrow r) : Arena (C i) n where
  obj v := p.room (r.spot v)
  hi v := p.high (yaw v) (r.spot v)
  lo v := p.low (yaw v) (r.spot v)
  edge := e

@[instance_reducible]
def arc (q : Hop M i n) := route q (p.mask i)

def Ok (q : Hop M i n) :=
  ∀ base v w g, ∃ f, p.takes ((p.arc q base).step v w g) f

open Classical in
def choose (q : Hop M i n) (base) : p.Arrow (p.arc q base) :=
  fun v w g => if h : p.Ok q then (h base v w g).choose else 0

theorem choose_flies {q : Hop M i n} (h : p.Ok q) (base) :
    p.Flies _ (p.choose q base) := by
  intro v w g
  unfold choose
  rw [dite_eq_left h]
  exact (h ..).choose_spec

@[instance_reducible]
def panel (q : Hop M i n) (base : Grade) (yaw : Vtx n → D) : Arena (C i) n :=
  p.assay _ yaw (p.choose q base)

variable [∀ i, Measured (C i)]

def dose (factor : I → ℝ) : Dose M D where
  score i q base yaw k := factor i * (p.panel q base yaw).cost (len _) k
  ok _ := p.Ok

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
