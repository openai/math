module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Apron

/-! # Finite-stage interpolation criterion

For P1 joint Jensen in the raw model. A `Kit` specifies aprons using
template-testable states, harmonic scores and blurred literal matrices.
A panel port need not itself be the slot holding the literal matrix:
it suffices to have cheap compression to the wire of this matrix,
per label, with cheap sections. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements Template Reel OC BLine

variable {p : ℕ} [Fact p.Prime] {D : Ac.{0}} [Tensor D]

/-- Finite-stage scene and reader on a category `D`. -/
structure CameraEye (p : ℕ) [Fact p.Prime] (D : Ac.{0}) [Tensor D] where
  N : Type
  ok : D → Prop
  q : Scene D (RayStar N) ok
  w : Finset (Book N)
  s : OC.Scale
  I : Incarnation s D (QpBar p)
  f : Oscillator.Frame s
  r : Literal.Reader s (QpBar p) N q.data
  cash : Reserve f r

namespace CameraEye

variable (E : CameraEye p D)

@[instance_reducible] def canvas := E.q.canvas E.w

structure Good : Prop where
  lawful : (E.q.tariff E.w).Lawful
  tuned : Tuned E.I E.cash

/-- Common frame family. Colors are just boolean: whether to apply the frame or not. -/
structure Flash where
  W : Wire E.s
  prints : Prints E.I W

variable {E}

abbrev Flash.port (g : E.Flash) := E.I.obj g.W

abbrev Flash.Shows (g : E.Flash) (S : StudyOf p) (U : Region p) :=
  Template.Shows E.I S U g.W g.prints

variable (g : E.Flash)

structure Kit (A : Space D) where
  X : Space D
  state : Ground p → State E.q.data X.abc
  score : Ground p → X.abc → ℝ
  color : X.abc → Bool
  toPort : X.abc → Mor X.port g.port
  back : X.abc → Mor g.port X.port
  foot : X.abc → A.abc → Mor g.port A.port

namespace Kit

variable {g} {A : Space D} (k : Kit g A)

def flag (i : k.X.abc) (m : Mor g.port g.port) :
    Mor g.port g.port :=
  if k.color i then m else aid _

@[instance_reducible] def panel (z : Ground p) : Panel E.canvas :=
  .of E.canvas k.X (k.score z) (k.state z)

def fan (m : Mor g.port g.port) : Mat k.X A :=
  fun i j => k.toPort i ≫ₐ k.flag i m ≫ₐ k.foot i j

@[instance_reducible] def apron (z : Ground p) (m : Mor g.port g.port) :
    Apron E.canvas A :=
  ⟨k.panel z, k.fan m⟩

def ink (z : Ground p) : Set (Apron E.canvas A) :=
  k.apron z '' g.prints z

def Active := ∀ i, k.color i = true

structure Valid (S : StudyOf p) (U : Region p) : Prop where
  shows : g.Shows S U
  ok : E.ok k.X.port
  cheap (i) : E.canvas.allows (k.toPort i) 0
  cheap' (i) : E.canvas.allows (k.back i) 0
  retract (i) : k.back i ≫ₐ k.toPort i = aid _
  harmonic (i) : HarmOn U (fun z => k.score z i)
  informed : E.cash.Informed S U (fun z => (k.state z).val)

end Kit
end CameraEye

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
