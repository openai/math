module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Same
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PullLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate

/-!
# Restricting price and projecting trials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Rotor
open Tensor (Format)
variable {C : Ac.{0}} [Tensor C] (P : FullSub C) [P.MulClosed] [P.UnitClosed]
  {good : C → Prop} (mem : ∀ X, P.mem X ↔ good X)
  {H : Type}

abbrev allGood : P.cat → Prop := fun _ => True

section
variable [Zero H] (q : Scene C H good)

include mem in
theorem embeds : q.Embeds P.inclT 1 (allGood P) good := by
  have g (X : P.cat) := (mem _).mp X.2
  exact {
    good_unit := trivial
    good_tensor := fun _ _ => trivial
    maps_good := fun _ => g _
    unit := fun c => ⟨q.law.size_id (g (tUnit _)) _, q.law.size_id (g (tUnit _)) _⟩
    mul := fun {X Y} _ _ _ => ⟨q.law.size_id (g (X ⊗ₒ Y)) _, q.law.size_id (g (X ⊗ₒ Y)) _⟩
  }

def restrict : Scene P.cat H (allGood P) where
  toPrice := q.pull P.inclT 1
  law := (embeds P mem q).law q.law

theorem scalar (f) : (restrict P mem q).scalar f = q.scalar (P.incl.map f) :=
  congrArg (q.cost .one .one) (send_same P .one .one f).eq

end

variable {L K : Type}

include mem in
theorem good_project (A : Ports P.cat) : (project P A).Good good := by
  intro i
  change good ((A.send P.inclT 1).wire i)
  rw [Ports.send_wire]
  exact (mem _).mp (A.wire i).2

def ascend (x : Trial H (allGood P) L) : Trial H good L where
  A := project P x.A
  B := project P x.B
  F := x.F
  s := x.s
  f l i := send P.inclT x.A x.B (x.f l i)
  legal := ⟨good_project P mem _, good_project P mem _, x.legal.scores,
    fun l i => (x.legal.runs l i).send P.inclT 1⟩

theorem ascend_pull (g : K → L) (x : Trial H (allGood P) L) :
    ascend P mem (x.pull g) = (ascend P mem x).pull g := rfl

private theorem ext {A B : Ports C} {I} [Finite I] {F : Format (H × ℝ) I} {s}
    {f g : L → I → Mor A.obj B.obj} {hf hg}
    (h : ∀ l i, f l i = g l i) :
    (⟨A, B, F, s, f, hf⟩ : Trial H good L) = ⟨A, B, F, s, g, hg⟩ := by
  have : f = g := by ext l i; apply h
  subst g; rfl

theorem ascend_mul (x y : Trial H (allGood P) L) :
    ascend P mem (x.mul y) = (ascend P mem x).mul (ascend P mem y) := by
  apply ext
  intro l i
  exact send_tensor _ _ _ _ _ _ _

theorem ascend_push [Finite L] (g : L → K) (x : Trial H (allGood P) L) :
    ascend P mem (x.push g) = (ascend P mem x).push g := by
  apply ext
  intro k i
  exact (send P.inclT x.A x.B).map_finsum (Set.toFinite _)

theorem ascend_vert (t : ℝ) (x : Trial H (allGood P) L) :
    ascend P mem (x.vert t) = (ascend P mem x).vert t := rfl

theorem ascend_price [Zero H] [Finite L] (q : Scene C H good) (x : Trial H (allGood P) L) :
    (ascend P mem x).price q = x.price (restrict P mem q) := by
  let s := send P.inclT x.A x.B
  exact congrArg (q.val (project P x.A) (project P x.B) x.F x.s)
    (funext fun _ => (s.map_finsum (Set.toFinite _)).symm)

variable {A B : Ports P.cat} {A' B' : Ports C}
  (ha : project P A = A') (hb : project P B = B')
  {I : Type} {F : Format (H × ℝ) I} {s : I → ℝ}
  {f : L → I → Mor A.obj B.obj} {g : L → I → Mor A'.obj B'.obj}
  (hf : Legal (allGood P) A B F s f)
  (he : ∀ l i, Same (P.incl.map (f l i)) (g l i))

include mem ha hb hf he in
theorem legal : Legal good A' B' F s g :=
  ⟨ha ▸ good_project P mem _, hb ▸ good_project P mem _, hf.scores,
    fun l i => runs P ha hb (he l i) (hf.runs l i)⟩

include ha hb he in
theorem ascend_mk [Finite I] (hg : Legal good A' B' F s g) :
    ascend P mem (L := L) (H := H) ⟨A, B, F, s, f, hf⟩ = ⟨A', B', F, s, g, hg⟩ := by
  subst A' B'
  apply ext
  intro l i
  exact ((send_same P _ _ _).trans (he l i)).eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
