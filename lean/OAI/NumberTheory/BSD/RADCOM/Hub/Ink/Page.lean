module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet Log

variable {W : Coh} {X Y Z : Type 1}

abbrev Rate := ℝ → ℕ

def Sublinear (A : W.C.Ob) (u : W.G.Cut) (b : Rate) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t →
    (W.D A).pinCost u t t ≤ b ε + t * ε

abbrev Letter (X : Type 1) := X × SLaw
abbrev Host (X : Type 1) := Expr (Letter X)

def letter (f : X → Y) : Letter X → Letter Y
  | (i,σ) => (f i,σ)

def rename (f : X → Y) : Host X → Host Y :=
  Expr.rename (letter f)

inductive Label (X : Type 1)
  | top
  | bot
  | slot (i : X) (b : Rate)


def label (f : X → Y) : Label X → Label Y
  | .top => .top
  | .bot => .bot
  | .slot i b => .slot (f i) b

@[simp] lemma label_id (a : Label X) : label id a = a := by cases a <;> rfl
@[simp] lemma label_label (g : Y → Z) (f : X → Y) (a) :
    label g (label f a) = label (g ∘ f) a := by cases a <;> rfl

@[simp] lemma rename_id (x : Host X) : rename id x = x := Expr.rename_id x
@[simp] lemma rename_rename (g : Y → Z) (f : X → Y) (x) :
    rename g (rename f x) = rename (g ∘ f) x :=
  Expr.rename_rename (letter f) (letter g) x

@[simp] lemma rename_one (f : X → Y) : rename f 1 = 1 := Expr.rename_one _
@[simp] lemma rename_plus (f : X → Y) (x y) :
    rename f (x ⊞ y) = rename f x ⊞ rename f y := Expr.rename_plus _ x y
@[simp] lemma rename_mul (f : X → Y) (x y) :
    rename f (x * y) = rename f x * rename f y := Expr.rename_mul _ x y

structure Page (W : Coh) (X : Type 1) where
  A : Anchors W (Letter X)
  law (i) : W.slope (A.val i) ∈ ({0,i.2} : Set SLaw)
  mark : Host X → Label X → W.G.Cut
  le (x a) : mark x a ≤ A.top x
  top (x) : mark x .top = A.top x
  bot (x) : mark x .bot = ⊥
  growth (x i b) : Sublinear (A.bun x) (mark x (.slot i b)) b

namespace Page
attribute [simp] top bot

theorem ext {R S : Page W X} (h : R.A.val = S.A.val) (k : R.mark = S.mark) :
    R = S := by
  obtain ⟨⟨_,_⟩,_⟩ := R
  obtain ⟨⟨_,_⟩,_⟩ := S
  cases h; cases k; rfl

abbrev colors (R : Page W X) (x) := Set.range (R.mark x)

variable (R : Page W Y) (f : X → Y)

def pullA : Anchors W (Letter X) :=
  ⟨R.A.val ∘ letter f, fun _ => R.A.ok _⟩

lemma pullA_bun (x) : (R.pullA f).bun x = R.A.bun (rename f x) :=
  (Expr.eval_rename (letter f) R.A.val x).symm

lemma pullA_top (x) : (R.pullA f).top x = R.A.top (rename f x) :=
  congrArg (fun a => (W.η.ob a).full) (R.pullA_bun f x)

def pull : Page W X where
  A := R.pullA f
  law i := R.law (letter f i)
  mark x a := R.mark (rename f x) (label f a)
  le x a := by rw [pullA_top]; exact R.le ..
  top x := by rw [pullA_top]; exact R.top _
  bot _ := R.bot _
  growth x i b := by rw [pullA_bun]; exact R.growth _ (f i) _

@[simp] lemma pull_bun (x) : (R.pull f).A.bun x = R.A.bun (rename f x) :=
  R.pullA_bun ..
@[simp] lemma pull_host (x) : (R.pull f).A.host x = R.A.host (rename f x) :=
  congrArg _ (R.pull_bun ..)
@[simp] lemma pull_top (x) : (R.pull f).A.top x = R.A.top (rename f x) :=
  R.pullA_top ..
@[simp] lemma pull_mark (x a) :
    (R.pull f).mark x a = R.mark (rename f x) (label f a) := rfl

@[simp] lemma pull_pull (g : Z → X) : (R.pull f).pull g = R.pull (f ∘ g) :=
  ext rfl (by ext; simp)

end Page

/-- A valid wire; we store its syntax rather than its image in `Hom`. -/
abbrev Cord (X : Type 1) := {w : Wire (Letter X) // w.Valid}

namespace Cord
variable (c : Cord X)

abbrev src := c.val.src
abbrev tgt := c.val.tgt
def hom : OAI.NumberTheory.BSD.RADCOM.Log.Hom c.src c.tgt := c.val.hom ⟨c.property,rfl,rfl⟩

end Cord

def cord (f : X → Y) (c : Cord X) : Cord Y :=
  ⟨c.val.rename (letter f), c.property.rename (letter f)⟩

@[simp] lemma cord_id (c : Cord X) : cord id c = c :=
  Subtype.ext (Wire.rename_id _)
@[simp] lemma cord_cord (g : Y → Z) (f : X → Y) (c) :
    cord g (cord f c) = cord (g ∘ f) c :=
  Subtype.ext (Wire.rename_rename ..)
@[simp] lemma cord_src (f : X → Y) (c) :
    (cord f c).src = rename f c.src := Wire.src_rename ..
@[simp] lemma cord_tgt (f : X → Y) (c) :
    (cord f c).tgt = rename f c.tgt := Wire.tgt_rename ..

@[simp] lemma Page.pull_arr (R : Page W Y) (f : X → Y) (c : Cord X) :
    (R.pull f).A.arr c.hom = R.A.arr (cord f c).hom := by
  simp only [Anchors.arr,Cord.hom,Hom.eval_hom]
  exact congrArg _ (c.val.eval_rename (letter f) R.A.val).symm

@[elab_as_elim] lemma cord_induction
    {motive : (x y : Host X) → OAI.NumberTheory.BSD.RADCOM.Log.Hom x y → Prop}
    (cord : ∀ c : Cord X, motive c.src c.tgt c.hom) {x y}
    (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : motive x y f := by
  suffices ∀ (w : Wire (Letter X)) {x y} (h : w.On x y), motive x y (w.hom h) by
    rw [← f.rep_eq]; apply this
  rintro w x y ⟨h,rfl,rfl⟩
  exact cord ⟨w,h⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
