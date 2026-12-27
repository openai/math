module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Radio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Clock

/-!
# The wrapped recipe

Finite read-out ingredients in addition to the Stage:

* The input complex diagram X.
* A task tag: compact only, or localization with vertices specified.
* A level queue adequate on each term. (Used for the two-axis saving.)
* Option to turn off periodicity, e.g., for compact or odd orders.

`capture`: the read-out kept in the wired category, with scalar action.
`Line.bridge`: how, given the truth at base coefficients and a comparison
to the arithmetic side of the stage, to get the comparison to the recipe
including periodic mode. In the raw mode the augmentation is itself a
comparison (`Line.quick_under`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open Replay Engine Cascade Layers BSDSpec.Laurent.Layers Unwire BSD.Common BSD.SharedCat

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {r : Ref K}
  {D : Type 1} [LargeCategory D] [Abelian D]
  {t : Almanac S r} {d : ℤ}
  {J : Type*} [Category.{0} J] {R : Type} [CommRing R]

inductive Style
  | spin
  | quick

abbrev Tag (J : Type*) [Category.{0} J] (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) := Task J (SPlace K S)

def Allowed (t : Almanac S r) (u : Style) (a : Tag J K S)
    (x : J ⥤ Bd (EFin K S R)) : Prop :=
  u = .quick → a ≠ none → ∀ j i, Day t ((EFin.ab K S R).obj ((x.obj j).obj.X i))

variable {art pg : Side (eRes S r) D} {e : Route art pg}
  (s : Stage t (eRack S r) e d)
  (a : Tag J K S) (l : Queue J K S)

attribute [local instance] Abelian.hasFiniteBiproducts

def castFamily : Style → J ⥤ Engine (EFin K S ℤ) D
  | .spin => airs a s l ⋙ period (pulse t)
  | .quick => airs a s l

/-- Capture wired recovery data. -/
def capture (u : Style) (x : J ⥤ Bd (EFin K S R)) : Net J R D :=
  tap R (castFamily s a l u ⋙ Engine.pre (EFin.ab K S R)) x

def spinning : castFamily s a l .quick ⟶ castFamily s a l .spin :=
  Functor.whiskerLeft (airs a s l) (augment (pulseAug t))

def augmentCapture (x : J ⥤ Bd (EFin K S R)) :
    (capture s a l .quick x).diag ⟶ (capture s a l .spin x).diag :=
  feedStep (Functor.whiskerRight (spinning s a l) _) x

theorem augmentCapture_act (x : J ⥤ Bd (EFin K S R)) (r' : R) :
    (capture s a l .quick x).act r' ≫ augmentCapture s a l x =
      augmentCapture s a l x ≫ (capture s a l .spin x).act r' :=
  feedStep_natural _ _

def Condition (t : Almanac S r) (d : ℤ) (a : Tag J K S) (l : Queue J K S)
    (u : Style) (j : J) (M : EFin K S ℤ) : Prop :=
  Works t d M (l.obj j).unop ∧ (u = .quick → a ≠ none → Day t M)

/-- What we will supply from the ordinary arithmetic engines (wired). -/
structure Line (A : J ⥤ Engine (EFin K S ℤ) D) : Prop where
  supply : t.Supply
  inputs (P) : Bridge P A (fixed a s.artReady)
  resolves (j M) : (A.obj j).Resolved (pulseAug t) M
  clear (M) : Day t M → ∀ b, Clear t art b M

namespace Line

variable {s a} {A : J ⥤ Engine (EFin K S ℤ) D}
  (L : Line s a A)

include L

theorem base : Bridge (Condition t d a l .quick) A (airs a s l) :=
  (L.inputs _).trans (airs_bridge a s l
    (fun _ _ h => h.1) (fun ha _ _ h => L.clear _ (h.2 rfl ha)))

theorem bridge (u : Style) : Bridge (Condition t d a l u) A (castFamily s a l u) := by
  cases u with
  | quick => exact L.base l
  | spin =>
    refine Bridge.trans (Bridge.step (Functor.whiskerLeft A (augment (pulseAug t)))
      (fun j M _ => augment_quasi _ M (L.resolves j M))) ?_
    exact (L.base l).period _ _ fun j M h i =>
      ⟨works_pulse t L.supply h.1 i, fun _ _ => day_pulse t L.supply M i⟩

theorem pins
    (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
    (A' : J ⥤ Engine (EFin K S R) (ModuleCat.{0} R))
    (over : ∀ P, Bridge P (A' ⋙ Engine.post (unscalar R ⋙ W))
      (A ⋙ Engine.pre (EFin.ab K S R)))
    (lin : ∀ j, (A'.obj j).F.Linear R)
    (u : Style) (x : J ⥤ Bd (EFin K S R)) (fin : FinCoh (feed A' x))
    (keeps : Keeps t d l x) (ok : Allowed t u a x) :
    Pins W (capture s a l u x) (feed A' x) :=
  ((over _).trans ((L.bridge l u).pre _)).pins lin x fin
    (fun j i => ⟨keeps j i, fun hu ha => ok hu ha j i⟩)

/-- Whenever quick style works, augmentation compares it to periodic style by QE. -/
theorem quick_under (x : J ⥤ Bd (EFin K S R))
    (keeps : Keeps t d l x) (ok : Allowed t .quick a x) :
    QE (augmentCapture s a l x) := by
  intro j
  refine runStep_quasi _ _ fun i => ?_
  let M := (EFin.ab K S R).obj ((x.obj j).obj.X i)
  exact ((L.base l).augment_iff (pulseAug t) j M ⟨keeps j i, fun _ ha => ok rfl ha j i⟩
      (fun k => ⟨works_pulse t L.supply (keeps j i) k, fun _ _ => day_pulse t L.supply M k⟩)).mp
    (augment_quasi _ M (L.resolves j M))

end Line

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
