module

public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.Pencil.RectDefs
public import OAI.NumberTheory.BSD.C15.PK.Test

/-!
# Alignment and support

Used in the extraction of points. We use bracket tests for both coordinate pencils for
alignment; and to talk about support at an algebraic point, test the two pencil equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Bank

open C15.PK

variable {X : Case} {S : ArithSys} (F : Bank X S)

/-- Bracket alignment of two cuts to depth `e`. -/
def Aligned (s t : Shape) (i j : Axis)
    (U : (F.obj s).DCut) (V : (F.obj t).DCut) (e : ℚ) : Prop :=
  ∀ c : Weier,
    (F.gen (s + t) (F.rect s t (s + t) U V)).Kill
      (c.weight i + c.weight j)
      (bracket (c.pencil X.E i) (c.pencil X.E j)) e

/-- Supported at a point to a given depth, i.e. satisfies both pencil tests. -/
def Support (s : Shape) (i : Axis)
    (U : (F.obj s).DCut) (Q : ShaFiniteness.Algebraic X.E) (e : ℚ) : Prop :=
  ∀ c : Weier, (F.gen s U).Kill (c.weight i) (c.testAt X.E i Q) e

variable {F} {s t : Shape} {i j : Axis} {U : (F.obj s).DCut}
  {V : (F.obj t).DCut} {e d : ℚ} {Q : ShaFiniteness.Algebraic X.E}

theorem Aligned.pos (h : F.Aligned s t i j U V e) : 0 < e := (h .X).pos

theorem Support.pos (h : F.Support s i U Q e) : 0 < e := (h .X).pos

theorem Aligned.thicken (h : F.Aligned s t i j U V e) (hd : e ≤ d) :
    F.Aligned s t i j U V d :=
  fun c => (h c).mono hd

theorem Support.thicken (h : F.Support s i U Q e) (hd : e ≤ d) :
    F.Support s i U Q d :=
  fun c => (h c).mono hd

/-- Alignment test at an arbitrary target shape equal to the sum. -/
theorem aligned_iff {r : Shape} (heq : s + t = r) :
    F.Aligned s t i j U V e ↔
    ∀ c : Weier,
      (F.gen r (F.rect s t r U V)).Kill
        (c.weight i + c.weight j)
        (bracket (c.pencil X.E i) (c.pencil X.E j)) e := by
  subst r; rfl

theorem Aligned.at_join (h : F.Aligned s t i j U V e)
    {r : Shape} (hj : s.Join t r) (c : Weier) :
    (F.gen r (F.rect s t r U V)).Kill
      (c.weight i + c.weight j)
      (bracket (c.pencil X.E i) (c.pencil X.E j)) e :=
  (aligned_iff hj.sum).mp h c

end OAI.NumberTheory.BSD.Mixed.Bank
