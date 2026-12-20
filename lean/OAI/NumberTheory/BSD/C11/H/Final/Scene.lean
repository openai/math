module

public import OAI.NumberTheory.BSD.C11.H.Dimension.RotFrame
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AuxCurve

/-!
# Focused scene

Intermediate realization in degree charts, before the actual decorated
realization. Unary and binary external product families, equipped with
a (not yet split) frame, thetas, label actions and compatible retractions
of their bases out of the respective column carriers. Represented in
the window charts at all quaternion probes and pairs of probes
respectively, resolving the theta-evaluation scores.

The representation windows do not change with rotation of a probe.
In the unary case this helps us realize a decorated program per probe.
In the pair case we'll actually just realize BLex forms per rotation
(but use decorated arrows in a special spectator case).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness ShaFiniteness.Stage Palette AG
open scoped Quaternion

section

variable {C : Stage} [C.Full] {X : C.Obj} {S : LexChart}
variable {R : (sheets X).Domain} {F : LexMod S C}
variable {α : Type} [MeasurableSpace α]

abbrev port (R : (sheets X).Domain) : R.Win X := .full R (.one X)

/-- Single-family realization data at one chart. -/
structure Proper (D : Chart R.palette)
    (A : F.Rep R)
    (i : F.base ⟶ₒ X) (p : X ⟶ₒ F.base)
    (x : Label F.base.Cut α) : Prop where
  valid : A.Valid D
  incl : D.Integral A.base.expr (port R).expr i
  proj : D.Integral (port R).expr A.base.expr p
  cells (s) : D.Integral A.base.expr A.base.expr (x.proj s)

def Reads [Nonempty α] (D : Chart R.palette)
    (A : F.Rep R) (x : Label F.base.Cut α)
    (L : Line S.X) (g : α → ℝ) : Prop :=
  (D.d (A.sec L).expr).Resolved (F.label x (.ofVB L.vb)) g

end

abbrev Block (a : ℕ) := Fin (4*a) → ℤ

variable {C : Stage} [C.Full] [C.Tensor]

structure StageSet (a : ℕ) where
  S : LexChart
  T : LexChart
  [overS : Over Kalg S.X]
  [overT : Over Kalg T.X]
  marks : Fin (4*a) → Hom S.X (Curve auxCurve)
  p : Hom T.X S.X
  q : Hom T.X S.X
  lines : S.X.HasLines
  lines₂ : T.X.HasLines
  geometry : LexMod.ProductOK₂ Kalg p q

attribute [instance] StageSet.overS StageSet.overT

namespace StageSet

variable {a : ℕ} (s : StageSet a)

def x (t : Block a) : Hom s.S.X (Curve auxCurve) :=
  ∑ i, t i • s.marks i

def x₂ (t t' : Block a) : Hom s.T.X (Curve auxCurve) :=
  (s.x t).comp s.p + (s.x t').comp s.q

def theta (t : Block a) : Line s.S.X := (Curve.θ auxCurve).pull (s.x t)

def theta₂ (t t' : Block a) : Line s.T.X := (Curve.θ auxCurve).pull (s.x₂ t t')

end StageSet

structure Scene {a : ℕ} (s : StageSet a) (X : C.Obj) where
  F : LexMod s.S C
  H : LexMod s.T C
  xp : LexMod.XP₂ s.p s.q F F H
  fr : RotFrame a F.base
  incl : F.base ⟶ₒ X
  proj : X ⟶ₒ F.base

namespace Scene

variable {a : ℕ} {s : StageSet a} {X : C.Obj} (g : Scene s X)

def obs : Label g.H.base.Cut (Photo a) := g.fr.obs.iso g.xp.base.symm

def incl₂ : g.H.base ⟶ₒ (X ⊗ₒ X) :=
  (g.incl ⊗ₕ g.incl) ∘ₒ g.xp.base.hom

def proj₂ : (X ⊗ₒ X) ⟶ₒ g.H.base :=
  g.xp.base.symm.hom ∘ₒ (g.proj ⊗ₕ g.proj)

structure Good (k : C.Scalars Kalg) : Prop where
  exact : g.F.Exact
  linear : g.F.IsLinear k
  pos : 0 < g.F.base.vol
  act : g.F.Act g.fr.Y
  cocycle : g.fr.R.IsCocycle
  split : g.proj ∘ₒ g.incl = g.F.base.id
  exact₂ : g.H.Exact
  linear₂ : g.H.IsLinear k
  act₂ : g.H.Act g.obs

variable {R : (sheets X).Domain} {T : (sheets (X ⊗ₒ X)).Domain}

structure Front (D : Chart R.palette) (A : g.F.Rep R) (z : ℍ) : Prop where
  proper : Proper D A g.incl g.proj g.fr.Y
  reads (t) : Reads D A g.fr.Y (s.theta t) (fun y => ‖Roster.eval z t y‖^2)

structure Pair (E : Chart T.palette) (B : g.H.Rep T) (z z' : ℍ) : Prop where
  proper : Proper E B g.incl₂ g.proj₂ g.obs
  reads (t t') : Reads E B g.obs (s.theta₂ t t') (fun y => ‖Photo.eval z z' t t' y‖^2)

variable {ι : Type} [Fintype ι]

structure Focused (k : C.Scalars Kalg)
    (D : QColumn ι X) (E : QColumn (ι ⊕ ι) (X ⊗ₒ X))
    (p : ℍ → QCol ι) : Prop where
  zero : p 0 = 0
  rotate (z q i j) : p (z * q) i j = p z i j * q
  good : g.Good k
  unary : ∃ A, ∀ z, g.Front (D.win.probe (p z)) A z
  pair : ∃ B, ∀ z z', g.Pair (E.win.probe (Matrix.fromRows (p z) (p z'))) B z z'

end Scene
end OAI.NumberTheory.BSD.C11.Focus
