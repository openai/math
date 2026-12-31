module

public import OAI.NumberTheory.Langlands.BlochKato.Family
public import OAI.NumberTheory.Langlands.DegreesPair

/-!
# A pair of free degrees on each label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN

variable {K : LabelKit} {G : Geo K}

structure Grades (G : Geo K) where
  obj : ∀ A : Lab K, DegreePair (State G A)

namespace Grades

instance : CoeFun (Grades G) (fun _ => ∀ A : Lab K, DegreePair (State G A)) := ⟨obj⟩
attribute [coe] obj

def h (D : Grades G) : Family G := ⟨fun A => (D A).h⟩

def v (D : Grades G) : Family G := ⟨fun A => (D A).v⟩

def mix (D : Grades G) (a b : ℝ) : Family G := ⟨fun A => (D A).mix a b⟩

/-- Free degree hypotheses of SW-R2 for replication. -/
structure Law (D : Grades G) : Prop where
  h : D.h.Law
  v : D.v.Law
  pad : (D.mix 1 1).PadM
  regular : (D.mix 1 1).RegularAdds
  dense (A) : Dense (D A).dom
  reserve (A) : (D A).HasReserve 0

/-- Augment both degrees, by possibly different tests.
For use when `D.h.Admits T` and `D.v.Admits U`. -/
def aug (D : Grades G) (T U : Test G) {A} (z : T.Refs A) (u : U.Refs A) :
    DegreePair (State G A) :=
  ⟨D.h.aug T z, D.v.aug U u, (D A).nonempty⟩

@[simp] theorem aug_dom (D : Grades G) (T U : Test G) {A} (z : T.Refs A) (u : U.Refs A) :
    (D.aug T U z u).dom = (D A).dom := rfl

@[simp] theorem aug_h (D : Grades G) (T U : Test G) {A} (z : T.Refs A) (u : U.Refs A) :
    (D.aug T U z u).h = D.h.aug T z := rfl

@[simp] theorem aug_v (D : Grades G) (T U : Test G) {A} (z : T.Refs A) (u : U.Refs A) :
    (D.aug T U z u).v = D.v.aug U u := rfl

end Grades
end OAI.NumberTheory.Langlands.BlochKato
