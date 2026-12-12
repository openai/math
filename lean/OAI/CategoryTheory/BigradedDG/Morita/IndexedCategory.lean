import OAI.CategoryTheory.BigradedDG.Bimodule
import OAI.CategoryTheory.BigradedDG.Morita.Cohomology
import OAI.CategoryTheory.DGCat.Basic

/-!
The object type is fixed. Composition and unital bimodule actions induce pairings on total
cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Small dg categories and H notation -/

structure IndexedCategory (I : Type) where
  homComplex : I → I → Cochain
  compPair : ∀ i j k, Pairing (homComplex j k) (homComplex i j) (homComplex i k)
  assoc : ∀ {i j k l} x y z,
    (compPair i k l).e x ((compPair i j k).e y z) = (compPair i j l).e ((compPair j k l).e x y) z
  id : ∀ i, homComplex i i
  id_degree : ∀ i, id i ∈ (homComplex i i).G 0
  id_closed : ∀ i, (homComplex i i).d (id i) = 0
  id_comp : ∀ i j x, (compPair i j j).e (id j) x = x
  comp_id : ∀ i j x, (compPair i i j).e x (id i) = x

namespace IndexedCategory
variable {I J : Type} (A : IndexedCategory I)

abbrev cohomHom (i j : I) := Cohomology (A.homComplex i j)

/-- Composition in total cohomology. -/
def mul {i j k : I} : A.cohomHom j k →ₗ[ℂ] A.cohomHom i j →ₗ[ℂ] A.cohomHom i k :=
  (A.compPair i j k).H.e

def one (i) : A.cohomHom i i := (A.homComplex i i).cl _ (A.id_closed i)

theorem one_degree (i) : Homogeneous 0 (A.one i) := (A.homComplex i i).cl_G _ (A.id_degree i)

end IndexedCategory

scoped infixr:70 " ⋄ " => IndexedCategory.mul _

variable {I J : Type} {A : IndexedCategory I} {i j k l : I}

lemma Homogeneous.mul {x : A.cohomHom j k} {y : A.cohomHom i j} {r s}
    (hx : Homogeneous r x) (hy : Homogeneous s y) : Homogeneous (r+s) (x ⋄ y) :=
  (A.compPair ..).H.deg hx hy

theorem cohomComp_assoc (x : A.cohomHom k l) (y : A.cohomHom j k) (z : A.cohomHom i j) :
    (x ⋄ y) ⋄ z = x ⋄ y ⋄ z := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj y
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj z
  unfold IndexedCategory.mul
  rw [Pairing.H_cl, Pairing.H_cl, Pairing.H_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (A.assoc ..).symm

@[simp] theorem id_cohomComp (x : A.cohomHom i j) : A.one j ⋄ x = x := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  rw [IndexedCategory.mul, IndexedCategory.one, Pairing.H_cl]
  exact Cochain.cl_congr _ (A.id_comp ..)

@[simp] theorem cohomComp_id (x : A.cohomHom i j) : x ⋄ A.one i = x := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  rw [IndexedCategory.mul, IndexedCategory.one, Pairing.H_cl]
  exact Cochain.cl_congr _ (A.comp_id ..)

def AreInverses (x : A.cohomHom i j) (y : A.cohomHom j i) : Prop :=
  x ⋄ y = A.one _ ∧ y ⋄ x = A.one _

/-- Unit for composition (with inverse). -/
def IsInvertible (x : A.cohomHom i j) : Prop := ∃ y, AreInverses x y

structure CohomologyIso (A : IndexedCategory I) (i j : I) where
  val : A.cohomHom i j
  degree : Homogeneous 0 val
  inv : A.cohomHom j i
  inv_degree : Homogeneous 0 inv
  inverse_laws : AreInverses val inv

namespace IndexedCategory
open DGCat
variable (A)

abbrev semicategory : Semicategory := ⟨I, A.homComplex, A.compPair, @A.assoc⟩

abbrev units : A.semicategory.Units where
  u := A.id
  deg := A.id_degree
  d := A.id_closed
  after := A.id_comp
  before := A.comp_id

abbrev toCategory : DGCategory := ⟨A.semicategory, A.units⟩

abbrev ofCategory (C : DGCategory) : IndexedCategory C.Obj where
  homComplex := C.homComplex
  compPair := C.comp
  assoc := @C.toSemicategory.assoc'
  id := C.unit
  id_degree := C.units.deg
  id_closed := C.unit_closed
  id_comp := C.units.after
  comp_id := C.units.before

def restrict (f : J → I) : IndexedCategory J where
  homComplex i j := A.homComplex (f i) (f j)
  compPair i j k := A.compPair (f i) (f j) (f k)
  assoc x y z := A.assoc x y z
  id i := A.id (f i)
  id_degree i := A.id_degree (f i)
  id_closed i := A.id_closed (f i)
  id_comp i j := A.id_comp (f i) (f j)
  comp_id i j := A.comp_id (f i) (f j)

def op : IndexedCategory I := ofCategory A.toCategory.op

def tensor (B : IndexedCategory J) : IndexedCategory (I × J) :=
  ofCategory (A.toCategory.tensor B.toCategory)

end IndexedCategory

scoped infixr:35 " ⊠ " => IndexedCategory.tensor

abbrev DGAlgebra := IndexedCategory Unit

def IndexedCategory.endAlgebra (A : IndexedCategory I) (i : I) : DGAlgebra :=
  A.restrict (fun _ => i)

def DGAlgebra.tensor (A B : DGAlgebra) : DGAlgebra := (A ⊠ B).endAlgebra ((), ())

def scalarAlgebra : DGAlgebra := IndexedCategory.ofCategory DGCat.TensorUnit.oneObj

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Unital bimodules with their left and right actions -/

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

structure Bimodule (A : IndexedCategory I) (B : IndexedCategory J) where
  underlying : BigradedDG.Bimodule B.semicategory A.semicategory
  unital : underlying.Unital B.units A.units

abbrev LeftModule (A : IndexedCategory I) := Morita.Bimodule A scalarAlgebra

abbrev RightModule (A : IndexedCategory I) := Morita.Bimodule scalarAlgebra A

variable {i i' i'' : I} {j j' j'' : J} {r s : Degree}

namespace Bimodule
variable (P : Morita.Bimodule A B)

def c (i : I) (j : J) : Cochain := P.underlying.C j i

abbrev pairLeft (i i' j) : Pairing (A.homComplex i i') (P.c i j) (P.c i' j) :=
  P.underlying.leftAct j i i'

abbrev pairRight (i j j') : Pairing (P.c i j) (B.homComplex j' j) (P.c i j') :=
  P.underlying.rightAct j' j i

abbrev cohomology (i j) := Cohomology (P.c i j)

def leftAction : A.cohomHom i i' →ₗ[ℂ] P.cohomology i j →ₗ[ℂ] P.cohomology i' j :=
  (P.pairLeft i i' j).H.e

def rightAction : P.cohomology i j →ₗ[ℂ] B.cohomHom j' j →ₗ[ℂ] P.cohomology i j' :=
  (P.pairRight i j j').H.e

end Bimodule

-- Point the arrow toward module element.
scoped infixr:70 " ▷ " => Bimodule.leftAction _
scoped infixr:70 " ◁ " => Bimodule.rightAction _

variable {P : Morita.Bimodule A B}

lemma Homogeneous.leftAction {x : A.cohomHom i i'} {y : P.cohomology i j}
    (hx : Homogeneous r x) (hy : Homogeneous s y) : Homogeneous (r+s) (x ▷ y) :=
  (P.pairLeft ..).H.deg hx hy

lemma Homogeneous.rightAction {x : P.cohomology i j} {y : B.cohomHom j' j}
    (hx : Homogeneous r x) (hy : Homogeneous s y) : Homogeneous (r+s) (x ◁ y) :=
  (P.pairRight ..).H.deg hx hy

lemma actions_commute (x : A.cohomHom i i') (y : P.cohomology i j) (z : B.cohomHom j' j) :
    (x ▷ y) ◁ z = x ▷ y ◁ z := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj y
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj z
  simp only [Bimodule.leftAction, Bimodule.rightAction, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.underlying.assoc' ..)

lemma leftAction_assoc (x : A.cohomHom i' i'') (y : A.cohomHom i i') (z : P.cohomology i j) :
    (x ⋄ y) ▷ z = x ▷ y ▷ z := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj y
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj z
  simp only [Bimodule.leftAction, IndexedCategory.mul, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.underlying.assocLeft ..).symm

lemma rightAction_assoc (x : P.cohomology i j) (y : B.cohomHom j' j) (z : B.cohomHom j'' j') :
    (x ◁ y) ◁ z = x ◁ y ⋄ z := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj y
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj z
  simp only [Bimodule.rightAction, IndexedCategory.mul, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.underlying.assocRight ..).symm

@[simp] lemma one_leftAction (x : P.cohomology i j) : A.one i ▷ x = x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  simp only [Bimodule.leftAction, IndexedCategory.one, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.unital.b ..)

@[simp] lemma rightAction_one (x : P.cohomology i j) : x ◁ B.one j = x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  simp only [Bimodule.rightAction, IndexedCategory.one, Pairing.H_cl]
  exact Cochain.cl_congr _ (P.unital.a ..)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-- Quantum shift up by t. -/
def quantumShift (t : ℤ) (X : Cochain) : Cochain :=
  { X with
    cx := {
      proj := fun i => X.cx.proj (i - (0, t))
      proj_idempotent := fun _ => X.cx.proj_idempotent _
      proj_orthogonal := fun i j x h => X.cx.proj_orthogonal _ _ x (fun e => h (sub_left_inj.mp e))
      spans := by
        intro p a f
        apply X.cx.spans p a; intro i x h
        apply f (i+(0, t))
        rw [add_sub_cancel_right]; exact h
      d := X.d
      d_sq := X.cx.d_sq
      d_mem := by
        intro i x h
        exact X.cx.d_mem_component (i := i-(0, t)) (j := i+step-(0, t)) (by abel) h
    } }

variable (t : ℤ) {X Y Z : Cochain}

def shiftPairRight (p : Pairing X Y Z) : Pairing X (quantumShift t Y) (quantumShift t Z) where
  e := p.e
  deg i j x y h k := by
    change p.e x y ∈ Z.G (i+j-(0, t))
    rw [add_sub_assoc]
    exact p.deg h k
  diff := fun _ _ h _ => p.diff h _

def shiftPairLeft (p : Pairing X Y Z) : Pairing (quantumShift t X) Y (quantumShift t Z) where
  e := p.e
  deg i j x y h k := by
    change p.e x y ∈ Z.G (i+j-(0, t))
    rw [show i+j-(0, t) = i-(0, t)+j from by abel]
    exact p.deg h k
  diff := by
    intro i x h y
    rw [show sign ℂ i = sign ℂ (i-(0, t)) from by simp [sign]]
    exact p.diff h y

def Bimodule.shiftQ {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    (P : Morita.Bimodule A B) :
    Morita.Bimodule A B where
  underlying := {
    C := fun j i => quantumShift t (P.c i j)
    rightAct := fun _ _ _ => shiftPairLeft t (P.pairRight ..)
    leftAct := fun _ _ _ => shiftPairRight t (P.pairLeft ..)
    assocLeft := @P.underlying.assocLeft
    assocRight := @P.underlying.assocRight
    assoc' := @P.underlying.assoc'
  }
  unital := ⟨P.unital.a, P.unital.b⟩

def Bimodule.shiftQClass {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    (P : Morita.Bimodule A B) {i j}
    (x : P.cohomology i j) : (P.shiftQ t).cohomology i j := x

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Bimodule

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat.TensorUnit

variable {I : Type} {A : IndexedCategory I}

def scalarPair (X : Cochain) : Pairing X scalarComplex X where
  e := (scalarAction X).e.flip
  deg i j x y hx hy := by
    rw [add_comm]
    exact (scalarAction X).deg hy hx
  diff i x hx y := by
    rw [differential_zero]
    change X.d ((y : ℂ) • x) = (y : ℂ) • X.d x + sign ℂ i • (0 : ℂ) • x
    rw [zero_smul, smul_zero, add_zero, map_smul]

def fromLeft (L : BigradedDG.LeftModule A.semicategory) (u : L.Unital A.units) :
    Morita.LeftModule A where
  underlying := {
    C := fun _ i => L.C i
    leftAct := fun _ => L.act
    rightAct := fun _ _ i => scalarPair (L.C i)
    assocLeft := @fun _ _ _ _ _ _ _ => L.assoc' ..
    assocRight := fun _ x q p => by
      change ℂ at p q
      exact ((smul_smul p q x).trans (congrArg (· • x) (mul_comm _ _))).symm
    assoc' := fun _ x p => by
      change ℂ at p
      exact (map_smul ((L.act ..).e _) p x).symm }
  unital := ⟨fun _ _ x => one_smul ℂ x, fun _ => u⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.Bimodule
