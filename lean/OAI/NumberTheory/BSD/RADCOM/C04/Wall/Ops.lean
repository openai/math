module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-!
# Subquotients, sums and words
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} (W W' : WallRep C J)
  {T : Tower} (m m' : MarkMap T C)

namespace WallRep

/-- A graded cut closed under the wall steps. -/
structure Subsys (D : WallDom) (U : HMat ℕ → C.Cut) : Prop where
  le {A} : D.Valid A → U A ≤ (W.X A).full
  stable {A} {p : Wall J} : D.Valid A → D.Step p →
    (W.d p A).map (U A) ≤ U (A + p.wt)

variable (U : HMat ℕ → C.Cut)

/-- Subsystem on a graded cut. -/
def sub [C.Reg] : WallRep C J where
  X A := (W.X A).sub (U A)
  d p A := (W.d p A).subMap (U A) (U (A + p.wt))

/-- Quotient system. -/
def quot [C.Coker] : WallRep C J where
  X A := (W.X A).quot (U A)
  d p A := (W.d p A).quotMap (U A) (U (A + p.wt))

/-- Pointwise biproduct. -/
def plus : WallRep C J where
  X A := W.X A ⊞ W'.X A
  d p A := W.d p A ⊞ W'.d p A

end WallRep

namespace MarkMap

def Stable (D : WallDom) (P : HMat ℕ → Prop) (U : HMat ℕ → C.Cut) : Prop :=
  ∀ ⦃A H s⦄, D.Valid A → P H → s ∈ T.H H → (m H A s).map (U A) ≤ U (A + H)

def sub [C.Reg] (U : HMat ℕ → C.Cut) : MarkMap T C :=
  fun H A s => (m H A s).subMap (U A) (U (A + H))

def quot [C.Coker] (U : HMat ℕ → C.Cut) : MarkMap T C :=
  fun H A s => (m H A s).quotMap (U A) (U (A + H))

def plus : MarkMap T C :=
  fun H A s => m H A s ⊞ m' H A s

end MarkMap

/-- Total grade of a word. -/
def Wall.weight (l : List (Wall J)) : HMat ℕ :=
  (l.map Wall.wt).sum

/-- Action of a word, from width A, head acts first. -/
def WallRep.act (W : WallRep C J) : List (Wall J) → HMat ℕ → C.Arr
  | [], A => (W.X A).id
  | p :: l, A => W.act l (A + p.wt) ⊚ W.d p A

def WallRep.actInto (l : List (Wall J)) (A : HMat ℕ) : C.Arr :=
  W.act l (A - Wall.weight l)

end OAI.NumberTheory.BSD.RADCOM
