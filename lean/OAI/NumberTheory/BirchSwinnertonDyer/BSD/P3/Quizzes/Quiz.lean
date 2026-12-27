module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Quizzes on a diagram

A quiz asks for the number of solutions of a finite list of equations
in finitely many variables at various vertices, using the diagram arrows
and abelian group operations.

On a wiring one can form the **solution object** of such a quiz,
which will be the wire of the corresponding module of solutions.
Thus the quiz can be answered by a length reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Function
open BSD.SharedCat

namespace BSD.P3.Quizzes
universe u v
variable {V : Type u} {A : V → V → Type v}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {R : Type} [CommRing R]

/-- Diagram with arrows A. -/
structure Graph (A : V → V → Type v) (C : Type*) [Category* C] where
  obj : V → C
  arr : ∀ {i j}, A i j → (obj i ⟶ obj j)

inductive Expr (A : V → V → Type v) {I : Type u} (x : I → V) : V → Type (max u v)
  | var (i : I) : Expr A x (x i)
  | sub {i} (a b : Expr A x i) : Expr A x i
  | arr {i j} (e : A i j) (a : Expr A x i) : Expr A x j

/-- Quiz: list of variables; list of expressions required to be zero. -/
structure Quiz (A : V → V → Type v) where
  I : Type u
  J : Type (max u v)
  finI : Finite I
  finJ : Finite J
  x : I → V
  eqn : J → Σ i, Expr A x i

attribute [instance] Quiz.finI Quiz.finJ

/-- Finite sum with coordinates. -/
def sumObj {I : Type*} [Finite I] (x : I → C) : C := ∏ᶜ x

def parts {I : Type*} [Finite I] (x : I → C) : Parts x (sumObj x) := by
  classical
  exact Parts.product Parts.Sparse.finite

namespace Graph

section
omit [Abelian C] [Abelian D]

abbrev push (X : Graph A C) (W : C ⥤ D) : Graph A D where
  obj i := W.obj (X.obj i)
  arr e := W.map (X.arr e)

structure Iso (X Y : Graph A C) where
  app : ∀ i, X.obj i ≅ Y.obj i
  comm : ∀ {i j} (e : A i j), X.arr e ≫ (app j).hom = (app i).hom ≫ Y.arr e

attribute [reassoc] Iso.comm

variable {X Y Z : Graph A C}

def Iso.refl (X : Graph A C) : Iso X X := ⟨fun _ => .refl _, by simp⟩

def Iso.symm (e : Iso X Y) : Iso Y X := ⟨fun i => (e.app i).symm, by
  intro _ _ _
  rw [CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_hom,
    CategoryTheory.Iso.eq_inv_comp, ← e.comm_assoc]
  simp⟩

def Iso.trans (e : Iso X Y) (f : Iso Y Z) : Iso X Z :=
  ⟨fun i => e.app i ≪≫ f.app i, by simp [e.comm_assoc, f.comm]⟩

end
end Graph

namespace Quiz

variable (q : Quiz A) (X : Graph A C)

def vars := sumObj fun i => X.obj (q.x i)
def coords : Parts (fun i => X.obj (q.x i)) (q.vars X) := parts _

def eval : {i : V} → Expr A q.x i → (q.vars X ⟶ X.obj i)
  | _, .var i => (q.coords X).π i
  | _, .sub a b => eval a - eval b
  | _, .arr e a => eval a ≫ X.arr e

def rows := sumObj fun j => X.obj (q.eqn j).1
def out : Parts (fun j => X.obj (q.eqn j).1) (q.rows X) := parts _

def matrix : q.vars X ⟶ q.rows X := (q.out X).lift fun j => q.eval X (q.eqn j).2

lemma matrix_π (j : q.J) : q.matrix X ≫ (q.out X).π j = q.eval X (q.eqn j).2 :=
  Parts.lift_π ..

def solution : C := kernel (q.matrix X)

variable (W : C ⥤ D) [W.Additive] (Y : Graph A D) (e : (X.push W).Iso Y)

def link : W.obj (q.vars X) ≅ q.vars Y :=
  ((q.coords X).map W).diagIso (q.coords Y) (fun _ => e.app _)

lemma square {i} (a : Expr A q.x i) :
    W.map (q.eval X a) ≫ (e.app i).hom = (q.link X W Y e).hom ≫ q.eval Y a := by
  induction a with
  | var i =>
    rw [eval,eval]
    exact (((q.coords X).map W).diag_π (q.coords Y)
      (fun _ => (e.app _).hom) i).symm
  | sub a b ha hb =>
    rw [eval,eval,W.map_sub,Preadditive.sub_comp, ha,hb, Preadditive.comp_sub]
  | arr f a ha =>
    have h : W.map (X.arr f) ≫ _ = _ := e.comm f
    rw [eval,eval,W.map_comp,Category.assoc,h,←Category.assoc,ha,Category.assoc]

include e in
lemma linked [PreservesFiniteLimits W] :
    Nonempty (W.obj (q.solution X) ≅ q.solution Y) := by
  let l := ((q.out X).map W).diagIso (q.out Y) (fun _ => e.app _)
  refine ⟨PreservesKernel.iso W (q.matrix X) ≪≫ kernel.mapIso _ _ (q.link X W Y e) l ?_⟩
  refine (q.out Y).π_ext fun j => ?_
  have h : l.hom ≫ (q.out Y).π j = W.map ((q.out X).π j) ≫ (e.app _).hom :=
    ((q.out X).map W).diag_π (q.out Y) (fun _ => (e.app _).hom) j
  rw [Category.assoc,h,← W.map_comp_assoc,matrix_π,q.square X W Y e]
  rw [Category.assoc,matrix_π]

end Quiz

lemma coords_bijective {S : Type*} [Ring S] {I : Type u} [Finite I]
    {X : I → ModuleCat.{v} S} {B}
    (p : Parts X B) : Bijective (fun x : B => fun i => p.π i x) := by
  let := Fintype.ofFinite I
  have h x : ∑ i, p.ι i (p.π i x) = x := by
    have t := p.total (s:=Finset.univ) (by simp)
    have e := congrArg (fun f => f.hom x) t
    simpa [LinearMap.sum_apply] using e
  constructor
  · intro x y he
    exact (h x).symm.trans ((congrArg (fun z => ∑ i, p.ι i (z i)) he).trans (h y))
  · intro x
    refine ⟨∑ i, p.ι i (x i), funext fun j => ?_⟩
    dsimp only
    rw [map_sum, Finset.sum_eq_single j]
    · exact ConcreteCategory.congr_hom (p.ι_π j) (x j)
    · intro i _ hn
      exact ConcreteCategory.congr_hom (p.ι_π_ne hn) (x i)
    · simp

abbrev Mod (R : Type) [CommRing R] := ModuleCat.{0} R

def Expr.read {I : Type u} {x : I → V} (X : Graph A (Mod R))
    (t : ∀ i, X.obj (x i)) : {i : V} → Expr A x i → X.obj i
  | _, .var i => t i
  | _, .sub a b => a.read X t - b.read X t
  | _, .arr e a => X.arr e (a.read X t)

namespace Quiz

variable (q : Quiz A) (X : Graph A (Mod R))

abbrev Answers :=
  {t : ∀ i, X.obj (q.x i) // ∀ j, (q.eqn j).2.read X t = 0}

def count := Nat.card (q.Answers X)

def unpack : (q.vars X : Mod R) ≃ (∀ i, X.obj (q.x i)) :=
  Equiv.ofBijective _ (coords_bijective (q.coords X))

lemma read {i} (a : Expr A q.x i) (t : (q.vars X : Mod R)) :
    q.eval X a t = a.read X (q.unpack X t) := by
  induction a with
  | var => rw [eval,Expr.read]; rfl
  | sub a b h h' => rw [eval,Expr.read,← h, ← h']; rfl
  | arr e a h => rw [eval,Expr.read,← h]; rfl

lemma solves (t : (q.vars X : Mod R)) :
    q.matrix X t = 0 ↔ ∀ j, (q.eqn j).2.read X (q.unpack X t) = 0 := by
  rw [← (coords_bijective (q.out X)).injective.eq_iff, funext_iff]
  refine forall_congr' fun j => ?_
  rw [map_zero, ← read, ← q.matrix_π X j]
  rfl

def answerEquiv : (q.solution X : Mod R) ≃ q.Answers X :=
  (ModuleCat.kernelIsoKer _).toLinearEquiv.toEquiv.trans
    (Equiv.subtypeEquiv _ (q.solves X))

lemma card : Nat.card (q.solution X : Mod R) = q.count X := Nat.card_congr (q.answerEquiv X)

lemma finite (h : ∀ i, Finite (X.obj i)) : Finite (q.solution X : Mod R) :=
  Finite.of_equiv _ (q.answerEquiv X).symm

end Quiz

/-- A way to read orders from wires (e.g. by lengths). -/
def Meter (W : Mod R ⥤ D) (size : D → ℕ) : Prop :=
  ∀ (M : Mod R), Finite M → ∀ d, (W.obj M ≅ d) → Nat.card M = size d

omit [Abelian D] in
lemma exists_meter (W : Mod R ⥤ D)
    (detects : ∀ M N : Mod R, Finite M → Finite N →
      (W.obj M ≅ W.obj N) → Nat.card M = Nat.card N) :
    ∃ size, Meter W size := by
  have exists_size (d : D) : ∃ n, ∀ (M : Mod R), Finite M → (W.obj M ≅ d) → Nat.card M = n := by
    by_cases h : ∃ M : Mod R, Finite M ∧ Nonempty (W.obj M ≅ d)
    · obtain ⟨N,hN,⟨f⟩⟩ := h
      exact ⟨_,fun _ hM e => detects _ _ hM hN (e ≪≫ f.symm)⟩
    · exact ⟨0,fun _ hM e => (h ⟨_,hM,⟨e⟩⟩).elim⟩
  exact ⟨fun d => (exists_size d).choose, fun _ h d e => (exists_size d).choose_spec _ h e⟩

lemma read_count {W : Mod R ⥤ D} [W.Additive] [PreservesFiniteLimits W]
    {size} (meter : Meter W size) (X : Graph A (Mod R)) (fin : ∀ i, Finite (X.obj i))
    {Y : Graph A D} (e : (X.push W).Iso Y) (q : Quiz A) :
    q.count X = size (q.solution Y) := by
  obtain ⟨g⟩ := q.linked X W Y e
  exact (q.card X).symm.trans (meter _ (q.finite X fin) _ g)

end BSD.P3.Quizzes

end OAI.NumberTheory.BirchSwinnertonDyer
