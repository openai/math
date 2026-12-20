module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Op
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GenInv
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.FiniteXY
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open CategoryTheory C11EC

section
variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} (P : Op W (mp I))

def ax (i : I) : W.End := P.act (xcoord (P.y ≫ axis i))

def ay (i : I) : W.End := P.act (ycoord (P.y ≫ axis i))

variable [C.Linear ℂ]

/-- The actor algebra is minimal for the coordinates. -/
structure Minimal : Prop where
  finite (i : I) : FiniteXY (P.y ≫ axis i)
  injective : Function.Injective P.act
  reflects : P.Reflects
  scalar (r : ℂ) : algebraMap ℂ W.End r ∈ Set.range P.act
  fromInv (a : P.A) : FromInv
    (Set.range P.ax ∪ Set.range P.ay ∪ Set.range (algebraMap ℂ W.End)) (P.act a)

theorem Minimal.centralizes {P : Op W (mp I)} (h : P.Minimal) {p : W.End}
    (x : ∀ i, Commute p (P.ax i)) (y : ∀ i, Commute p (P.ay i)) :
    P.Centralizes p := by
  intro a
  apply Commute.symm
  apply (h.fromInv a).comm
  rintro z ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨r,rfl⟩)
  · exact (x i).symm
  · exact (y i).symm
  · exact Algebra.commutes r p

end

class MinimalService : Prop where
  exists_op {C : Sheet} [C.Ab] [C.Length] [C.Ranked] [C.Linear KB] [C.Linear ℂ] [C.Tower KB ℂ]
    {W : C.Ob} {I : Type} (x y : I → W.End)
    (eq : ∀ i, y i ^ 2 = x i ^ 3 - x i)
    (xx : ∀ i j, Commute (x i) (x j))
    (xy : ∀ i j, Commute (x i) (y j))
    (yy : ∀ i j, Commute (y i) (y j)) :
    ∃ P : Op W (mp I), P.Minimal ∧ P.ax = x ∧ P.ay = y

end OAI.NumberTheory.BSD.RADCOM.C11.Op
