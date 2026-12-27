module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Round


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

open World.Pad

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

abbrev Strip.outer {α : Type} (A : Strip I α) : Strip (I × ℕ) α :=
  fun j => A j.1

/-- Full bands, symmetrically expanding with the inner radius. -/
abbrev film (I α : Type) : Strip (I × ℕ) α :=
  fun j => window α j.2

structure Roll (e : Macro I) (J : Span) (α : Type) [Fintype α] [DecidableEq α] where
  p (i : I) : (e.s i).Pad J α
  round (i : I) : (p i).Round
  loc (i : I) : (p i).Local

namespace Roll

lemma ext {x y : e.Roll J α} (h : ∀ i, x.p i = y.p i) : x = y := by
  cases x
  cases y
  exact Roll.mk.injEq .. |>.mpr (funext h)

variable (x : e.Roll J α)

def len := e.dense (fun i => (x.p i).len)

def views (A : Strip (I × ℕ) α) : e.full.Flock A.L :=
  fun j => (x.p j.1).view (A j)

/-- Seal to keep conversion costs low. -/
opaque projector (A : Strip (I × ℕ) α) :
    {y : e.full.Obj A.L // y = Flock.obj (x.views A)} :=
  ⟨_,rfl⟩

def peek (A : Strip (I × ℕ) α) : e.full.Obj A.L :=
  (x.projector A).val

def full : e.full.Obj (film I α).L :=
  x.peek (film I α)

def restrict (A : Strip I α) : e.Box A.L :=
  x.peek A.outer

/-- Uniform rate below threshold h (in binary digit indices). -/
def Cool (h : I → ℝ) : Prop :=
  ∃ K, ∀ᶠ i in e.filter, (x.p i).Cool K (h i)

def Warm (h : I → ℝ) : Prop :=
  ∃ K, ∀ᶠ i in e.filter, (x.p i).Warm K (h i)

def ten (y : e.Roll J β) : e.Roll J (α ⊕ β) where
  p i := (x.p i).ten (y.p i)
  round i := (x.round i).ten (y.round i)
  loc i := Deck.loc_ten (x.loc i) (y.loc i)

def head (z : e.Roll J (α ⊕ β)) : e.Roll J α where
  p i := (z.p i).head
  round i := (z.round i).head
  loc i := Deck.loc_head (z.loc i)

def tail (z : e.Roll J (α ⊕ β)) : e.Roll J β where
  p i := (z.p i).tail
  round i := (z.round i).tail
  loc i := Deck.loc_tail (z.loc i)

def perm (a : α ≃ β) : e.Roll J β where
  p i := (x.p i).perm a
  round i := (x.round i).perm a
  loc i := Deck.loc_perm (x.loc i) a

def low (y : e.Roll J α) : e.Roll J α where
  p i := (x.p i).low (y.p i)
  round i := (x.round i).low (y.round i)
  loc i := Deck.loc_low (x.loc i) (y.loc i)

def high (y : e.Roll J α) : e.Roll J α where
  p i := (x.p i).high (y.p i)
  round i := (x.round i).high (y.round i)
  loc i := Deck.loc_high (x.loc i) (y.loc i)

def act (g : I → Matrix α α ℝ) : e.Roll J α where
  p i := (x.p i).act (g i)
  round i := (x.round i).act _
  loc i := Deck.loc_act (x.loc i) _

def dilate (t : I → ℝ) : e.Roll J α :=
  x.act (fun i => Real.exp (t i) • 1)

def clip (h : K ≤ J) : e.Roll K α where
  p i := (x.p i).clip h
  round i := (x.round i).clip _
  loc i := Deck.loc_clip (x.loc i) _

/-- A matrix family is an arrow iff its shear fixes the full product. -/
def Arrow (f : I → Matrix β α ℝ) (y : e.Roll J β) : Prop :=
  ((x.ten y).act (fun i => shearMatrix (f i))).full = (x.ten y).full

@[simp] lemma p_ten (y : e.Roll J β) (i) : (x.ten y).p i = (x.p i).ten (y.p i) := rfl

@[simp] lemma p_perm (a : α ≃ β) (i) : (x.perm a).p i = (x.p i).perm a := rfl

@[simp] lemma p_head (z : e.Roll J (α ⊕ β)) (i) : z.head.p i = (z.p i).head := rfl

@[simp] lemma p_tail (z : e.Roll J (α ⊕ β)) (i) : z.tail.p i = (z.p i).tail := rfl

@[simp] lemma p_low (y : e.Roll J α) (i) : (x.low y).p i = (x.p i).low (y.p i) := rfl

@[simp] lemma p_high (y : e.Roll J α) (i) : (x.high y).p i = (x.p i).high (y.p i) := rfl

@[simp] lemma p_act (g) (i) : (x.act g).p i = (x.p i).act (g i) := rfl

@[simp] lemma p_dilate (t) (i) : (x.dilate t).p i = (x.p i).dilate (t i) := rfl

@[simp] lemma p_clip (h : K ≤ J) (i) : (x.clip h).p i = (x.p i).clip h := rfl

end Roll

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
