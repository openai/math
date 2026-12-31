module

public import OAI.NumberTheory.Langlands.Low.Door.API
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Stages with a passive frame

A stage is a passive system with a door; a frame presents all
passive cuts by arrays of passive cuts at the *same* width,
before asking about door recognition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]

structure Stage (D : Cloud) [D.Central] where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [complete : LengthComplete C]
  [tauDepth : TauDepth C]
  [localCore : LocalCore C]
  [semTensor : SemTensor C]
  [tailTensor : TailTensor C]
  [scalar : Subsingleton (Eval C)]
  [starTensor : StarTensor C]
  [windowTensor : WindowTensor C]
  F : TFun D.N (FB C)
  door : Door D F

attribute [instance] Stage.abel Stage.measured Stage.complete Stage.tauDepth
  Stage.localCore Stage.semTensor Stage.tailTensor Stage.scalar Stage.starTensor Stage.windowTensor

variable {B D : Cloud} [B.Central] [D.Central] {I : Type}

abbrev Stage.Cut (R : Stage B) (d : ℝ) (X : B.N) := Sb (win d (R.F X))

def Stage.Full (R : Stage B) : Prop :=
  ∀ {d} (hd : 0 < d) {X} (u : R.Cut d X), R.door.On hd u

abbrev Raw {N : Ac.{0}} [Tensor N] (R : Stage B) (f : I → TFun N B.N)
    (d : ℝ) (X : N) := ∀ i, R.Cut d (f i X)

structure Frame (S : Stage D) (R : Stage B) (U : UFrame I)
    (f : I → TFun D.N B.N) where
  stitch {d X} : Raw R f d X → S.Cut d X
  onto {d X} (u : S.Cut d X) : ∃ p, stitch p = u
  length {d X} (p : Raw R f d X) :
    Tendsto (fun i => (len R.C).sb (p i)) U.f (𝓝 ((len S.C).sb (stitch p)))
  top (d X) : stitch (⊤ : Raw R f d X) = ⊤
  bot (d X) : stitch (⊥ : Raw R f d X) = ⊥
  sup {d X} (p q : Raw R f d X) : stitch (p ⊔ q) = stitch p ⊔ stitch q
  inf {d X} (p q : Raw R f d X) : stitch (p ⊓ q) = stitch p ⊓ stitch q
  push {d X Y} (g : Mor X Y) (p : Raw R f d X) :
    stitch (fun i => ((eval R.F d).map ((f i).map g)).push (p i)) =
      ((eval S.F d).map g).push (stitch p)
  pull {d X Y} (g : Mor X Y) (p : Raw R f d Y) :
    stitch (fun i => ((eval R.F d).map ((f i).map g)).pull (p i)) =
      ((eval S.F d).map g).pull (stitch p)
  down_push {c d X} (le : c ≤ d) (p : Raw R f d X) :
    stitch (fun i => (down _ le).push (p i)) = (down _ le).push (stitch p)
  down_pull {c d X} (le : c ≤ d) (p : Raw R f c X) :
    stitch (fun i => (down _ le).pull (p i)) = (down _ le).pull (stitch p)
  up_push {c d X} (le : c ≤ d) (p : Raw R f c X) :
    stitch (fun i => (up _ le).push (p i)) = (up _ le).push (stitch p)
  up_pull {c d X} (le : c ≤ d) (p : Raw R f d X) :
    stitch (fun i => (up _ le).pull (p i)) = (up _ le).pull (stitch p)
  rectangle {d X Y} (hd : 0 < d) (p : Raw R f d X) (q : Raw R f d Y) :
    stitch (fun i => ((eval R.F d).map ((f i).mul X Y).hom).push
      ((gadget R.F hd).rectangle (p i) (q i))) =
      (gadget S.F hd).rectangle (stitch p) (stitch q)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
