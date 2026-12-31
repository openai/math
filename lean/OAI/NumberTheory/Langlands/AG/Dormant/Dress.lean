module

public import OAI.NumberTheory.Langlands.AG.Dormant.Coho
public import OAI.NumberTheory.Langlands.AG.Dormant.Clad

/-! # Complexes with clad cohomology -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

abbrev Room.Gen (X : Room k) := WK.Gen X.cap X.gd.steps

variable {X Y : Room k}

def Arrow.gen (u : Arrow X Y) (P : Y.Gen) : X.Gen :=
  ⟨P.val.pullF u.gd.steps,P.property.pullF u.gd.steps u.cap⟩

def Dress (X : Room k) (P : X.Gen) : Prop :=
  ∀ i : ℤ, Clad X (coho P.val i)

def Above (X : Room k) (n : ℤ) (P : X.Gen) : Prop :=
  ∀ i > n, Clad X (coho P.val i)

structure Bare (X : Room k) (P : X.Gen) (M : EQC X.gd) : Prop where
  dress : Dress X P
  iso : Nonempty (coho P.val 0 ≅ M)
  away : ∀ i : ℤ, i ≠ 0 → Van (coho P.val i)

class DressAPI (k : Type) [Field k] : Prop where
  rep {S : Space k} {G : GD S} (h : G.CanNet)
    (P : WPerf S G.steps) (i) : CohoRep P i (coho P i)
  bound (Y : Room k) (P : Y.Gen) :
    ∃ a b : ℤ, ∀ ⦃X⦄ (u : Arrow X Y) (i), i ∉ Set.Icc a b → Van (coho (u.gen P).val i)
  coat {X : Room k} {P : X.Gen} {i} (h : Above X i P) :
    Coat X (coho P.val i)
  pull {X Y : Room k} (u : Arrow X Y) {P : Y.Gen} {i} (h : Above Y i P) :
    Nonempty (coho (u.gen P).val i ≅ u.pull.obj (coho P.val i))

alias Above.coat := DressAPI.coat
alias Above.iso := DressAPI.pull

end OAI.NumberTheory.Langlands.AG.Dormant
