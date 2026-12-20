module

public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.Prob.Law.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness QHerm

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι : Type}

/-- Script enhanced with Euler and bundle laws.
The latter are used *only* at intervals with regular endpoints.
See the separate `Blue` predicates for their required properties. -/
structure Slate (X : G.Obj) (ι : Type) extends Script X ι where
  e (w : Word X ι) : Biform w.axis
  bLaw (w : Word X ι) (x : QCol w.axis) (A B : w.obj.Cut) : Law

namespace Slate

instance : CoeOut (Slate X ι) (Script X ι) := ⟨toScript⟩

variable (S : Slate X ι)

/-- Group together several positions into a new letter. -/
abbrev group (w : Word X ι) : Slate w.obj w.axis where
  toScript := S.toScript.group w
  e v := S.e (w.bind v)
  bLaw v := S.bLaw (w.bind v)

/-- Diagonal Euler value at one copy. -/
def c (w : Word X ι) (x : QCol w.axis) : ℝ :=
  S.e w (rankOne x) (rankOne x)

/-- Euler form for multiple copies. -/
def euler (w : Word X ι) (s : Sheet w.obj) : Biform w.axis :=
  (Nat.card s.idx : ℝ) • S.e w

/-- Diagonal Euler value for multiple copies. -/
def fee (w : Word X ι) (s : Sheet w.obj) (x : QCol w.axis) : ℝ :=
  Nat.card s.idx * S.c w x

lemma euler_one (w : Word X ι) : S.euler w (.one _) = S.e w := by
  change (Nat.card Unit : ℝ) • _ = _
  simp

lemma euler_apply (w : Word X ι) (s : Sheet w.obj) (x y) :
    S.euler w s x y = Nat.card s.idx * S.e w x y := rfl

lemma fee_one (w : Word X ι) (x) : S.fee w (.one _) x = S.c w x := by
  change (Nat.card Unit : ℝ) * _ = _
  simp

lemma group_c (w : Word X ι) (v : Word w.obj w.axis) (x) :
    (S.group w).c v x = S.c (w.bind v) x := rfl

lemma group_euler (w : Word X ι) (v : Word w.obj w.axis) (s) :
    (S.group w).euler v s = S.euler (w.bind v) s := rfl

lemma group_fee (w : Word X ι) (v : Word w.obj w.axis) (s x) :
    (S.group w).fee v s x = S.fee (w.bind v) s x := rfl

end Slate

/-- A property carried along through grouping. -/
structure Store (G : Stage) [G.Tensor] [G.Full] where
  has {X : G.Obj} {ι : Type} [Fintype ι] [DecidableEq ι] : Slate X ι → Prop

end OAI.NumberTheory.BSD.C11
