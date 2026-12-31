module

public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Three (Knobs Setting Grid Virtual VirtualFor hierarchy)
open Filter NC
open scoped FastNormed FastBox FastVolume

variable {P : Problem} {α : Type}

/-- Readings made available (first three for the representative
seat and its levels; also coarse information to start up the
layout prediction). -/
structure Observed (S : Late P.Outer α) (q : α → P.Query)
    (c : α → Seat P.D.p P.D.d) : Prop where
  rep : Cheap S (fun i => (c i).rep)
  energy : Cheap S (fun i => (c i).gr.resetEnergy (q i).e)
  ang : Cheap S (fun i => (c i).gr.resetAng (q i).ang)
  seen : Seen S q

namespace Query

variable (q : P.Query)

/-- Guards to request the passage. -/
def eligible : Set (Tile P.D) :=
  {x | x.1.gr ∈ Gr.box P.D.d ∧ ‖x.1.xi‖ ≤ Real.sqrt q.w ∧
    ‖x.1.beta‖ ≤ Real.sqrt q.w ∧ ‖x.2‖ ≤ 1/4 ∧
    Predict.Clear q.cuts x.1.gr.zeta q.L⁻¹}

def setting (x : Tile P.D) := (q.panel x.1.gr.zeta).setting

def grid : Grid P.D.d := q.k.board 0 q.n

def labor : ℝ := q.a ^ (1001 : ℕ)

end Query

/-- Passage data on all encounters. -/
structure Engine (P : Problem) where
  cpu : Knobs → Virtual P.D
  bus : P.Query → Tile P.D → ℕ
  success : P.Query → Set (Tile P.D)
  exec : P.Query → Tile P.D → Tile P.D

instance : Inhabited P.Engine := ⟨⟨default, default, default, fun _ => id⟩⟩

namespace Engine

variable (E : P.Engine)

structure Executed (q : P.Query) (x : Tile P.D) : Prop where
  eligible : x ∈ q.eligible
  panel : q.panel (E.exec q x).1.gr.zeta = q.panel x.1.gr.zeta
  stint : Stint P.m q.V q.labor true (q.state false x) (q.state true (E.exec q x))
  operand : (code (q.setting x, E.bus q x)).size ≤ q.n ^ 4
  program : (q.setting x).head.prog = q.x.prog
  input : x.2 ∈ q.grid.box
  output : (E.exec q x).2 ∈ q.grid.box
  destination : q.grid.index (E.exec q x).2 =
    q.grid.perm (E.cpu q.k q.n (q.setting x)) (E.bus q x) (q.grid.index x.2)

structure Step (q : P.Query) : Prop where
  carries : Carries q.flux q.flux (E.exec q) (E.success q)
  loss : q.flux (q.eligible \ E.success q) ≤ ENNReal.ofReal q.L⁻¹
  executed : ∀ x ∈ E.success q, E.Executed q x

structure Valid : Prop where
  virtual : ∀ᶠ k in hierarchy, VirtualFor k (E.cpu k)
  step : ∀ᶠ q in P.queries, E.Step q
  drift ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃x : α → Tile P.D⦄ :
    Tendsto q l P.queries → (∀ᶠ i in l, x i ∈ E.success (q i)) →
    Tiny l (fun i => (q i).L) (fun i => (E.exec (q i) (x i)).1 - (x i).1)
  read ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃x : α → Tile P.D⦄ :
    P.Listens → Here S q → (∀ᶠ i in S.l, S.n i = (q i).n) →
    (∀ᶠ i in S.l, x i ∈ E.success (q i)) →
    (∀ᶠ i in S.l, (q i).listens (x i).1.gr.zeta) →
    Free S (fun i => (q i).setting (x i)) →
    Free S (fun i => E.bus (q i) (x i)) →
    Observed S q (fun i => (x i).1) ∧ Observed S q (fun i => (E.exec (q i) (x i)).1)

end Engine

irreducible_def engine (P : Problem) : P.Engine := select Engine.Valid

abbrev GoodDigital (P : Problem) := P.engine.Valid

abbrev cpu (P : Problem) := P.engine.cpu

abbrev Query.success (q : P.Query) := P.engine.success q
abbrev Query.bus (q : P.Query) := P.engine.bus q
abbrev Query.exec (q : P.Query) := P.engine.exec q

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
