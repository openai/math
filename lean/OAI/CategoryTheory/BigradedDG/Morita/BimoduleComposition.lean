import OAI.Algebra.Graded.BarCone
import OAI.CategoryTheory.BigradedDG.BimoduleAssociator
import OAI.CategoryTheory.BigradedDG.Morita.IndexedCategory

/-!
The two-sided bar construction composes bimodules. Zigzags of bimodule maps act on cohomology by
inverting the backward quasi-isomorphisms.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Zigzags representing maps in the derived category of dg bimodules -/
open Function

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

/-- A chain map respecting both actions. -/
structure BimoduleMap (P Q : Morita.Bimodule A B) where
  underlying : P.underlying.Map Q.underlying

variable {P Q R : Morita.Bimodule A B} {i i' : I} {j j' : J}

namespace BimoduleMap

def id (P : Morita.Bimodule A B) : BimoduleMap P P := ⟨.id _⟩

variable (f : BimoduleMap P Q)

abbrev app (i j) : Hom (P.c i j) (Q.c i j) := f.underlying.f j i

def mapCohomology : CohomologyMap (P.c i j) (Q.c i j) := .ofMap (f.app i j)

def QuasiIso := ∀ i j, (f.app i j).QuasiIso

lemma bij (hf : f.QuasiIso) (i j) : Bijective (f.mapCohomology (i := i) (j := j)) :=
  mapH_bijective _ (hf i j)

lemma quasiIso_id (P : Morita.Bimodule A B) : (id P).QuasiIso :=
  fun _ _ => CochainMap.quasiIso_id _

lemma cl {x : P.c i j} (hx : (P.c i j).d x = 0) :
    f.mapCohomology ((P.c i j).cl x hx) = (Q.c i j).cl _ (map_closed (f.app i j) hx) := rfl

lemma id_h (x : P.cohomology i j) : (id P).mapCohomology x = x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rfl

lemma leftAction (x : A.cohomHom i i') (y : P.cohomology i j) :
    f.mapCohomology (x ▷ y) = x ▷ f.mapCohomology y := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj y
  rw [Bimodule.leftAction, Pairing.H_cl, f.cl, f.cl, Bimodule.leftAction, Pairing.H_cl]
  exact Cochain.cl_congr _ (f.underlying.left_natural ..)

lemma rightAction (x : P.cohomology i j) (y : B.cohomHom j' j) :
    f.mapCohomology (x ◁ y) = f.mapCohomology x ◁ y := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj y
  rw [Bimodule.rightAction, Pairing.H_cl, f.cl, f.cl, Bimodule.rightAction, Pairing.H_cl]
  exact Cochain.cl_congr _ (f.underlying.right_natural ..)

end BimoduleMap

inductive Zigzag (e : Bool) : Morita.Bimodule A B → Morita.Bimodule A B → Type 1 where
  | forward {P Q : Morita.Bimodule A B} (f : BimoduleMap P Q) (q : e = true → f.QuasiIso) : Zigzag e P Q
  | backward {P Q : Morita.Bimodule A B} (f : BimoduleMap P Q) (q : f.QuasiIso) : Zigzag e Q P
  | trans {P Q R : Morita.Bimodule A B} (f : Zigzag e P Q) (g : Zigzag e Q R) : Zigzag e P R

abbrev DerivedMap (P Q : Morita.Bimodule A B) := Zigzag false P Q

abbrev DerivedEquivalence (P Q : Morita.Bimodule A B) := Zigzag true P Q

def BimoduleMap.toZigzag (f : BimoduleMap P Q) : DerivedMap P Q := .forward f (by simp)

def BimoduleMap.toDerivedIso (f : BimoduleMap P Q) (q : f.QuasiIso) : DerivedEquivalence P Q :=
  .forward f (fun _ => q)

namespace Zigzag
variable {e : Bool}

def cohomMap {P Q : Morita.Bimodule A B} : Zigzag e P Q → CohomologyMap (P.c i j) (Q.c i j)
  | .forward f _ => f.mapCohomology
  | .backward f q => f.mapCohomology.inv (f.bij q _ _)
  | .trans f g => g.cohomMap.comp f.cohomMap

@[simp] lemma forward_cohomMap (f : BimoduleMap P Q) (q) (x : P.cohomology i j) :
    (forward (e:=e) f q).cohomMap x = f.mapCohomology x := by rw [cohomMap]

@[simp] lemma backward_cohomMap (f : BimoduleMap P Q) (q) (x : Q.cohomology i j) :
    (backward (e:=e) f q).cohomMap x = f.mapCohomology.inv (f.bij q _ _) x := by rw [cohomMap]

@[simp] lemma trans_cohomMap (f : Zigzag e P Q) (g : Zigzag e Q R) (x : P.cohomology i j) :
    (f.trans g).cohomMap x = g.cohomMap (f.cohomMap x) := by rw [cohomMap]; rfl

def refl (P : Morita.Bimodule A B) : Zigzag e P P :=
  .forward (.id P) (fun _ => BimoduleMap.quasiIso_id _)

@[simp] lemma refl_cohomMap (x : P.cohomology i j) : (refl (e := e) P).cohomMap x = x := by
  rw [refl, forward_cohomMap, BimoduleMap.id_h]

def symm {P Q : Morita.Bimodule A B} : DerivedEquivalence P Q → DerivedEquivalence Q P
  | .forward f q => .backward f (q rfl)
  | .backward f q => .forward f (fun _ => q)
  | .trans f g => g.symm.trans f.symm

@[simp] lemma symm_apply (z : DerivedEquivalence P Q) (x : P.cohomology i j) :
    z.symm.cohomMap (z.cohomMap x) = x := by
  induction z <;> rw [symm] <;> simp [*]

@[simp] lemma apply_symm (z : DerivedEquivalence P Q) (x : Q.cohomology i j) :
    z.cohomMap (z.symm.cohomMap x) = x := by
  induction z <;> rw [symm] <;> simp [*]

lemma bijective (z : DerivedEquivalence P Q) (i j) : Bijective (z.cohomMap (i := i) (j := j)) :=
  ⟨(show LeftInverse _ _ from z.symm_apply).injective,
   (show RightInverse _ _ from z.apply_symm).surjective⟩

def relax {P Q : Morita.Bimodule A B} : DerivedEquivalence P Q → Zigzag e P Q
  | .forward f q => .forward f (fun _ => q rfl)
  | .backward f q => .backward f q
  | .trans f g => f.relax.trans g.relax

@[simp] lemma relax_cohomMap (z : DerivedEquivalence P Q) (x : P.cohomology i j) :
    (z.relax (e := e)).cohomMap x = z.cohomMap x := by
  induction z <;> rw [relax] <;> simp [*]

abbrev toDerivedMap (z : DerivedEquivalence P Q) : DerivedMap P Q := z.relax

lemma leftAction (z : Zigzag e P Q) (x : A.cohomHom i i') (y : P.cohomology i j) :
    z.cohomMap (x ▷ y) = x ▷ z.cohomMap y := by
  induction z with
  | forward => simp only [forward_cohomMap,BimoduleMap.leftAction]
  | backward f q => apply (f.bij q _ _).injective; simp [f.leftAction]
  | trans => simp [*]

lemma rightAction (z : Zigzag e P Q) (x : P.cohomology i j) (y : B.cohomHom j' j) :
    z.cohomMap (x ◁ y) = z.cohomMap x ◁ y := by
  induction z with
  | forward => simp only [forward_cohomMap,BimoduleMap.rightAction]
  | backward f q => apply (f.bij q _ _).injective; simp [f.rightAction]
  | trans => simp [*]

end Zigzag

@[simp] lemma Zigzag.toDerivedMap_cohomMap (z : DerivedEquivalence P Q) (x : P.cohomology i j) :
    z.toDerivedMap.cohomMap x = z.cohomMap x :=
  z.relax_cohomMap x

@[simp] lemma BimoduleMap.toZigzag_h (f : BimoduleMap P Q) (x : P.cohomology i j) :
    f.toZigzag.cohomMap x = f.mapCohomology x :=
  Zigzag.forward_cohomMap ..

@[simp] lemma BimoduleMap.toDerivedIso_h (f : BimoduleMap P Q) (q) (x : P.cohomology i j) :
    (f.toDerivedIso q).cohomMap x = f.mapCohomology x := Zigzag.forward_cohomMap ..

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-!
## Derived tensor of bimodules, via two-sided unnormalized bar

`⋈` on classes inserts at length zero.
-/

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

def Bimodule.comp (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) : Morita.Bimodule A C :=
  ⟨Q.underlying.barCompose P.underlying, BigradedDG.Bimodule.unital _ _ Q.unital P.unital⟩

scoped infixr:70 " ⊚ " => Bimodule.comp

variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C}
variable {i i' : I} {j j' : J} {k k' : K}

def Bimodule.insertPair (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i j k) :
    Pairing (P.c i j) (Q.c j k) ((P ⊚ Q).c i k) :=
  (Q.underlying.barData P.underlying k i).at0 j

def barPairing : P.cohomology i j →ₗ[ℂ] Q.cohomology j k →ₗ[ℂ] (P ⊚ Q).cohomology i k :=
  (P.insertPair Q i j k).H.e

scoped infixr:70 " ⋈ " => barPairing

lemma Homogeneous.barPairing {x : P.cohomology i j} {y : Q.cohomology j k} {r s}
    (hx : Homogeneous r x) (hy : Homogeneous s y) : Homogeneous (r+s) (x ⋈ y) :=
  (P.insertPair Q i j k).H.deg hx hy

lemma barPairing_balance (x : P.cohomology i j) (y : B.cohomHom j' j) (z : Q.cohomology j' k) :
    (x ◁ y) ⋈ z = x ⋈ y ▷ z :=
  (Q.underlying.barData P.underlying k i).balance x y z

lemma barPairing_rightAction (x : P.cohomology i j) (y : Q.cohomology j k) (z : C.cohomHom k' k) :
    (x ⋈ y) ◁ z = x ⋈ y ◁ z := by
  obtain ⟨a, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨b, _, rfl⟩ := (Q.c ..).surj y
  obtain ⟨c, _, rfl⟩ := (C.homComplex ..).surj z
  simp only [Bimodule.rightAction, barPairing, Pairing.H_cl]
  apply Cochain.cl_congr
  exact (Q.underlying.terminalAct k' k).total_lengthZero (P.underlying.right i) j a b c

lemma insert_leftAction (x : A.homComplex i i') (y : P.c i j) (z : Q.c j k) :
    ((P ⊚ Q).pairLeft i i' k).e x ((P.insertPair Q i j k).e y z)
      = (P.insertPair Q i' j k).e ((P.pairLeft i i' j).e x y) z := by
  induction x using (A.homComplex i i').cx.toGrading.induction with
  | H d x hx =>
    have e :=
      (P.underlying.initialAct i i').total_word (Q.underlying.left k)
        (@BarWord.nil B.semicategory j) hx y z
    rw [DoubleComplex.braid_zero, one_smul] at e
    exact e
  | A => simp [*]

lemma barPairing_leftAction (x : A.cohomHom i i') (y : P.cohomology i j) (z : Q.cohomology j k) :
    x ▷ y ⋈ z = (x ▷ y) ⋈ z := by
  obtain ⟨a, _, rfl⟩ := (A.homComplex ..).surj x
  obtain ⟨b, _, rfl⟩ := (P.c ..).surj y
  obtain ⟨c, _, rfl⟩ := (Q.c ..).surj z
  simp only [Bimodule.leftAction, barPairing, Pairing.H_cl]
  exact Cochain.cl_congr _ (insert_leftAction a b c)

namespace BimoduleMap

def barMap (f : BimoduleMap P P') (g : BimoduleMap Q Q') : BimoduleMap (P ⊚ Q) (P' ⊚ Q') :=
  ⟨g.underlying.horizontalComp f.underlying⟩

lemma QuasiIso.barMap {f : BimoduleMap P P'} {g : BimoduleMap Q Q'}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (f.barMap g).QuasiIso := fun i k =>
  g.underlying.horizontalComp_quasi f.underlying (fun b a => hg a b) (fun b a => hf a b) k i

lemma barMap_barPairing (f : BimoduleMap P P') (g : BimoduleMap Q Q') (x : P.cohomology i j)
    (y : Q.cohomology j k) :
    (f.barMap g).mapCohomology (x ⋈ y) = f.mapCohomology x ⋈ g.mapCohomology y :=
  (g.underlying.barMap f.underlying k i).map_pairing j x y

end BimoduleMap

namespace Zigzag
variable {e : Bool}

/-- Whisker, appending variable Q. -/
def append (Q : Morita.Bimodule B C) {P P' : Morita.Bimodule A B} :
    Zigzag e P P' → Zigzag e (P ⊚ Q) (P' ⊚ Q)
  | .forward f q => .forward (f.barMap (.id Q)) (fun h => (q h).barMap (BimoduleMap.quasiIso_id Q))
  | .backward f q => .backward (f.barMap (.id Q)) (q.barMap (BimoduleMap.quasiIso_id Q))
  | .trans z w => (append Q z).trans (append Q w)

lemma append_barPairing (z : Zigzag e P P') (x : P.cohomology i j) (y : Q.cohomology j k) :
    (z.append Q).cohomMap (x ⋈ y) = z.cohomMap x ⋈ y := by
  induction z with
  | forward => rw [append,forward_cohomMap,forward_cohomMap,BimoduleMap.barMap_barPairing,BimoduleMap.id_h]
  | backward f q =>
    apply ((f.barMap (.id Q)).bij (q.barMap (BimoduleMap.quasiIso_id Q)) _ _).injective
    rw [append, backward_cohomMap, CohomologyMap.apply_inv, BimoduleMap.barMap_barPairing,
        backward_cohomMap, CohomologyMap.apply_inv, BimoduleMap.id_h]
  | trans => rw [append]; simp [*]

def prepend (P : Morita.Bimodule A B) {Q Q' : Morita.Bimodule B C} :
    Zigzag e Q Q' → Zigzag e (P ⊚ Q) (P ⊚ Q')
  | .forward f q => .forward ((BimoduleMap.id P).barMap f) (fun h => (BimoduleMap.quasiIso_id P).barMap (q h))
  | .backward f q => .backward ((BimoduleMap.id P).barMap f) ((BimoduleMap.quasiIso_id P).barMap q)
  | .trans z w => (prepend P z).trans (prepend P w)

lemma prepend_barPairing (z : Zigzag e Q Q') (x : P.cohomology i j) (y : Q.cohomology j k) :
    (z.prepend P).cohomMap (x ⋈ y) = x ⋈ z.cohomMap y := by
  induction z with
  | forward => rw [prepend,forward_cohomMap,forward_cohomMap,BimoduleMap.barMap_barPairing,BimoduleMap.id_h]
  | backward f q =>
    apply (((BimoduleMap.id P).barMap f).bij ((BimoduleMap.quasiIso_id P).barMap q) _ _).injective
    rw [prepend, backward_cohomMap, CohomologyMap.apply_inv, BimoduleMap.barMap_barPairing,
        backward_cohomMap, CohomologyMap.apply_inv, BimoduleMap.id_h]
  | trans => rw [prepend]; simp [*]

end Zigzag

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Strict graded subobjects -/

structure Subcomplex (X : Cochain) where
  sub : Submodule ℂ X
  stable : X.cx.toGrading.IsGraded sub
  diff : ∀ ⦃x⦄, x ∈ sub → X.d x ∈ sub

namespace Subcomplex
variable {X Y Z : Cochain} (s : Subcomplex X)

def complex : Complex ℂ s.sub where
  toGrading := X.cx.toGrading.restrict s.stable
  d := X.d.restrict s.diff
  d_sq _ := Subtype.ext (X.dd _)
  d_mem _ _ h := (X.cx.toGrading.mem_restrict s.stable).mpr
    (X.cx.d_mem ((X.cx.toGrading.mem_restrict s.stable).mp h))

abbrev c : Cochain := .bundle s.complex

lemma graded {d} {x : s.sub} : x ∈ s.c.G d ↔ x.val ∈ X.G d :=
  X.cx.toGrading.mem_restrict s.stable

def inc : Hom s.c X := ⟨s.sub.subtype, fun _ _ => s.graded.mp, fun _ => rfl⟩

def elem (x : X) (h : x ∈ s.sub) : s.c := ⟨x, h⟩

def lift (f : Hom Y X) (h : ∀ x, f x ∈ s.sub) : Hom Y s.c :=
  ⟨f.map.codRestrict _ h, fun _ _ g => s.graded.mpr (f.preservesDegree g),
      fun x => Subtype.ext (f.comm x)⟩

def liftPair (p : Pairing Y Z X) (h : ∀ x y, p.e x y ∈ s.sub) : Pairing Y Z s.c :=
  (product Y Z).post <| s.lift (Tensor.lift p) (by
    refine Tensor.induction _ _ _ ?_ ?_ ?_
    · simp
    · exact h
    · intro x y hx hy
      rw [CochainMap.map_add]
      exact s.sub.add_mem hx hy)

end Subcomplex

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

structure Subbimodule (P : Morita.Bimodule A B) where
  entry : ∀ i j, Subcomplex (P.c i j)
  left : ∀ i i' j a x, x ∈ (entry i j).sub →
    (P.pairLeft i i' j).e a x ∈ (entry i' j).sub
  right : ∀ i j j' x b, x ∈ (entry i j).sub →
    (P.pairRight i j j').e x b ∈ (entry i j').sub

namespace Subbimodule

variable {P : Morita.Bimodule A B} (s : Subbimodule P)

def bimodule : Morita.Bimodule A B where
  underlying := {
    C := fun j i => (s.entry i j).c
    leftAct := fun j i i' => (s.entry i' j).liftPair
      ((P.pairLeft _ _ _).arg₂ (s.entry i j).inc)
      (fun a x => s.left _ _ _ a _ (Subtype.property x))
    rightAct := fun j' j i => (s.entry i j').liftPair
      ((P.pairRight _ _ _).arg₁ (s.entry i j).inc)
      (fun x b => s.right _ _ _ _ b (Subtype.property x))
    assocLeft := @fun _ _ _ _ _ _ _ => Subtype.ext (P.underlying.assocLeft ..)
    assocRight := fun _ _ _ _ => Subtype.ext (P.underlying.assocRight ..)
    assoc' := fun _ _ _ => Subtype.ext (P.underlying.assoc' ..) }
  unital := ⟨fun _ _ _ => Subtype.ext (P.unital.a ..), fun _ _ _ => Subtype.ext (P.unital.b ..)⟩

def inc : BimoduleMap s.bimodule P where
  underlying := {
    f := fun j i => (s.entry i j).inc
    left_natural := by intros; rfl
    right_natural := by intros; rfl }

def lift {Q : Morita.Bimodule A B} (f : BimoduleMap Q P) (h : ∀ i j x, f.app i j x ∈
      (s.entry i j).sub) :
    BimoduleMap Q s.bimodule where
  underlying := {
    f := fun j i => (s.entry i j).lift (f.app i j) (h i j)
    left_natural := fun _ _ _ _ _ => Subtype.ext (f.underlying.left_natural ..)
    right_natural := fun _ _ _ _ _ => Subtype.ext (f.underlying.right_natural ..) }

end Subbimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-!
## Enhanced arrows, represented by bimodules with Yoneda marks

An `QuasiFunctor` `A -> B` on given objects uses a kernel `F` in `Morita.Bimodule A B`.
-/
open Function

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

structure QuasiFunctor (A : IndexedCategory I) (B : IndexedCategory J) (f : I → J) where
  bimodule : Morita.Bimodule A B
  mark : ∀ i, bimodule.cohomology i (f i)
  degree_mark : ∀ i, Homogeneous 0 (mark i)
  universal : ∀ i j, Bijective (fun x : B.cohomHom j (f i) => mark i ◁ x)

abbrev AlgebraMorphism (A B : DGAlgebra) := QuasiFunctor A B id

namespace IndexedCategory

/-- Identity bimodule. -/
def diagonal (A : IndexedCategory I) : Morita.Bimodule A A where
  underlying := {
    C := A.homComplex
    rightAct := fun i j k => A.compPair i j k
    leftAct := A.compPair
    assocLeft := @fun _ _ _ _ _ _ _ => A.assoc ..
    assocRight := fun _ _ _ _ => A.assoc ..
    assoc' := fun _ _ _ => (A.assoc ..).symm
  }
  unital := {
    a := fun _ _ _ => A.comp_id ..
    b := fun _ _ _ => A.id_comp ..
  }

def diagonalUnit (A : IndexedCategory I) (i) : A.diagonal.cohomology i i := A.one i

def identity (A : IndexedCategory I) : QuasiFunctor A A _root_.id where
  bimodule := A.diagonal
  mark := A.diagonalUnit
  degree_mark := A.one_degree
  universal i j := by
    change Bijective fun x : A.cohomHom _ _ => A.one i ⋄ x
    simp only [id_cohomComp]; exact bijective_id

/-- Representable unit contraction (at chain level). -/
def leftContraction (Q : Morita.Bimodule A B) (i j) : Hom ((A.diagonal ⊚ Q).c i j) (Q.c i j) :=
  (Q.underlying.left j).augmentation i

lemma leftContraction_quasi (Q : Morita.Bimodule A B) (i j) : (leftContraction Q i j).QuasiIso :=
  (Q.underlying.left j).quasi_augmentation (Q.unital.b j) i

lemma leftContraction_insert (Q : Morita.Bimodule A B) (i j) (x : Q.c i j) :
    leftContraction Q i j ((A.diagonal.insertPair Q i i j).e (A.id i) x) = x :=
  (Q.underlying.left j).retract A.units (Q.unital.b j) i x

lemma diagonalUnit_bijective_left (Q : Morita.Bimodule A B) (i j) :
    Bijective (fun x : Q.cohomology i j => A.diagonalUnit i ⋈ x) := by
  let g := mapH (leftContraction Q i j)
  apply (Bijective.of_comp_iff' (show Bijective g from
    mapH_bijective _ (leftContraction_quasi Q i j)) _).mp
  have e : ∀ x, g (A.diagonalUnit i ⋈ x) = x := by
    intro x
    obtain ⟨a, d, rfl⟩ := (Q.c ..).surj x
    exact Cochain.cl_congr _ (leftContraction_insert Q i j a)
  simp only [Function.comp_def, e]; exact bijective_id

end IndexedCategory

lemma Homogeneous.barPairing_zero {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {i j k}
    {x : P.cohomology i j} {y : Q.cohomology j k}
    (hx : Homogeneous 0 x) (hy : Homogeneous 0 y) : Homogeneous 0 (x ⋈ y) :=
      zero_add (0 : Degree) ▸ hx.barPairing hy

variable {f : I → J} {g : J → K}

namespace QuasiFunctor
variable (F : QuasiFunctor A B f)

set_option backward.isDefEq.respectTransparency false in
def represent (i) :
    (B.diagonal.underlying.right (f i)).Morphism (F.bimodule.underlying.right i) where
  hom j := let p := F.bimodule.pairRight i (f i) j
           let t := (F.degree_mark i).representative
           {
             map := p.e t.val
             preservesDegree := @fun d _ hx => zero_add d ▸ p.deg t.degree hx
             comm := fun x => by
               change p.e t.val _ = (F.bimodule.c i j).d (p.e t.val x)
               erw [p.diff t.degree, t.closed, sign_zero, one_smul]
               simp only [map_zero, LinearMap.zero_apply, zero_add]
               rfl
           }
  naturality _ _ _ _ := F.bimodule.underlying.assocRight ..

lemma represent_h (i j) (x : B.cohomHom j (f i)) :
    mapH ((F.represent i).hom j) x = F.mark i ◁ x := by
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj x
  rw [← (F.degree_mark i).representative.class_eq]
  rfl

lemma represent_quasi (i) : (F.represent i).ObjectwiseQuasi := by
  intro j
  rw [quasi_iff_total, funext (F.represent_h i j)]
  exact F.universal ..

/-- Insert the mark, a degree-preserving map. -/
def pull (Q : Morita.Bimodule B C) {i : I} {k : K} :
    CohomologyMap (Q.c (f i) k) ((F.bimodule ⊚ Q).c i k) :=
  .atLeft (F.bimodule.insertPair Q _ _ _) (F.degree_mark i)

lemma barPairing_bij (Q : Morita.Bimodule B C) (i k) :
    Bijective fun x : Q.cohomology (f i) k => F.mark i ⋈ x := by
  let v := F.represent i
  let l := Q.underlying.left k
  let g : Hom ((B.diagonal ⊚ Q).c (f i) k) ((F.bimodule ⊚ Q).c i k) := (v.barMap l).onBar
  have e (x : Q.cohomology (f i) k) :
      mapH g (B.diagonalUnit (f i) ⋈ x) = F.mark i ⋈ x := by
    have s : mapH (v.hom (f i)) (B.diagonalUnit (f i)) = F.mark i :=
      (F.represent_h _ _ (B.one _)).trans (rightAction_one _)
    have t : mapH g (B.diagonalUnit (f i) ⋈ x) =
        barPairing (P := F.bimodule) (mapH (v.hom (f i)) (B.diagonalUnit (f i)))
          (show Q.cohomology (f i) k from mapH (Q.c _ _).id x) :=
      (v.barMap l).map_pairing (f i) _ x
    rw [t, s, mapH_id]
    rfl
  rw [← funext e]
  exact (mapH_bijective g (v.quasi (F.represent_quasi i) l)).comp
    (IndexedCategory.diagonalUnit_bijective_left ..)

lemma pull_eq (Q : Morita.Bimodule B C) (i k) (x : Q.cohomology (f i) k) :
    (F.pull Q (i := i)) x = F.mark i ⋈ x := rfl

lemma pull_bij (Q : Morita.Bimodule B C) (i k) : Bijective (F.pull Q (i := i) (k := k)) :=
  F.barPairing_bij ..

def compose (G : QuasiFunctor B C g) : QuasiFunctor A C (fun i => g (f i)) where
  bimodule := F.bimodule ⊚ G.bimodule
  mark i := F.mark i ⋈ G.mark (f i)
  degree_mark i := by
    have h := (F.degree_mark i).barPairing (G.degree_mark (f i))
    rw [zero_add] at h
    exact h
  universal i j := by
    simp only [barPairing_rightAction]
    exact (F.barPairing_bij G.bimodule i j).comp (G.universal (f i) j)

variable {i i' i'' : I}

private def chart (i j) : CohomologyMap (B.homComplex j (f i)) (F.bimodule.c i j) :=
  .atLeft (F.bimodule.pairRight ..) (F.degree_mark i)

def mapCohomology : CohomologyMap (A.homComplex i i') (B.homComplex (f i) (f i')) :=
  ((F.chart i' (f i)).inv (F.universal i' (f i))).comp
    (.atRight (F.bimodule.pairLeft i i' (f i)) (F.degree_mark i))

lemma lift_mark (x : A.cohomHom i i') : F.mark i' ◁ F.mapCohomology x = x ▷ F.mark i :=
  (F.chart i' (f i)).apply_inv (F.universal i' (f i)) (x ▷ F.mark i)

@[simp] lemma mapCohomology_one (i) : F.mapCohomology (A.one i) = B.one (f i) := by
  apply (F.universal ..).injective
  dsimp only
  rw [F.lift_mark, one_leftAction, rightAction_one]

lemma mapCohomology_mul (x : A.cohomHom i' i'') (y : A.cohomHom i i') :
    F.mapCohomology (x ⋄ y) = F.mapCohomology x ⋄ F.mapCohomology y := by
  apply (F.universal ..).injective
  dsimp only
  rw [F.lift_mark, leftAction_assoc, ← rightAction_assoc, F.lift_mark, actions_commute, F.lift_mark]

@[simp] lemma compose_h (G : QuasiFunctor B C g) (x : A.cohomHom i i') :
    (F.compose G).mapCohomology x = G.mapCohomology (F.mapCohomology x) := by
  apply ((F.compose G).universal ..).injective
  dsimp only
  rw [lift_mark]
  change x ▷ F.mark i ⋈ G.mark (f i) = (F.mark i' ⋈ G.mark (f i')) ◁ G.mapCohomology
    (F.mapCohomology x)
  rw [barPairing_leftAction, ← lift_mark, barPairing_balance, barPairing_rightAction, lift_mark]

def FullyFaithful : Prop := ∀ i i', Bijective (F.mapCohomology (i := i) (i' := i'))

/-- Comparison fixing object values. -/
structure MarkedIso (G : QuasiFunctor A B f) where
  eqv : DerivedEquivalence F.bimodule G.bimodule
  mark : ∀ i, eqv.cohomMap (F.mark i) = G.mark i

lemma MarkedIso.map {F G : QuasiFunctor A B f} (p : F.MarkedIso G) (x : A.cohomHom i i') :
    F.mapCohomology x = G.mapCohomology x := by
  apply (G.universal ..).injective
  dsimp only
  rw [G.lift_mark, ← p.mark, ← p.mark, ← p.eqv.rightAction, ← p.eqv.leftAction, F.lift_mark]

def MarkedIso.symm {F G : QuasiFunctor A B f} (p : F.MarkedIso G) : G.MarkedIso F :=
  ⟨p.eqv.symm, fun i => by rw [← p.mark, Zigzag.symm_apply]⟩

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

def CohomologyEnd {I : Type} (A : IndexedCategory I) (i : I) := A.cohomHom i i

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I} {f : I → J}

instance : AddCommGroup (CohomologyEnd A i) := inferInstanceAs (AddCommGroup (A.cohomHom i i))

instance : Module ℂ (CohomologyEnd A i) := inferInstanceAs (Module ℂ (A.cohomHom i i))

instance : Ring (CohomologyEnd A i) where
  __ := (inferInstance : AddCommGroup (CohomologyEnd A i))
  one := A.one i
  mul x y := A.mul x y
  left_distrib _ _ _ := map_add _ _ _
  right_distrib x y z := by
    change ((show A.cohomHom i i from x) + (show A.cohomHom i i from y)) ⋄ z = A.mul x z + A.mul y z
    erw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change A.mul (0 : A.cohomHom i i) x = (0 : A.cohomHom i i)
    erw [map_zero, LinearMap.zero_apply]
  mul_zero _ := map_zero _
  one_mul := id_cohomComp
  mul_one := cohomComp_id
  mul_assoc := cohomComp_assoc

instance : Algebra ℂ (CohomologyEnd A i) :=
  Algebra.ofModule
    (by intro z x y; exact LinearMap.map_smul₂ A.mul z x y)
    (by intro z x y; exact map_smul (A.mul x) z y)

def QuasiFunctor.onEnd (F : QuasiFunctor A B f) (i : I) :
    CohomologyEnd A i →ₐ[ℂ] CohomologyEnd B (f i) :=
  AlgHom.ofLinearMap F.mapCohomology.toLinearMap (F.mapCohomology_one i) F.mapCohomology_mul

abbrev CohomologyEnd.val (x : CohomologyEnd A i) : A.cohomHom i i := x

abbrev toEnd (x : A.cohomHom i i) : CohomologyEnd A i := x

lemma invertible_iff_isUnit (x : A.cohomHom i i) : IsInvertible x ↔ IsUnit (toEnd x) :=
  by rw [isUnit_iff_exists]; rfl

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Bar and filtered union -/

open OAI.Algebra.Graded.BarMap Filter Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C}

def Bimodule.barWord (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i : I) (k : K) {n a b}
    (d : BarWord B.semicategory n a b) (x : P.c i b) (y : Q.c a k) : (P ⊚ Q).c i k :=
  (Q.underlying.barData P.underlying k i).inc n ((Q.underlying.barData P.underlying k i).word d x y)

lemma Bimodule.onWords (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i : I) (k : K)
    (p : (P ⊚ Q).c i k → Prop) (_zero : p 0) (_add : ∀ x y, p x → p y → p (x+y))
    (_word : ∀ n a b (s : BarWord B.semicategory n a b) x y, p (P.barWord Q i k s x y)) :
    ∀ x, p x :=
  (Q.underlying.barData P.underlying k i).bar_induction p _zero _add _word

lemma BimoduleMap.barMap_word (f : BimoduleMap P P') (g : BimoduleMap Q Q') {i k n a b}
    (d : BarWord B.semicategory n a b) (x y) :
    (f.barMap g).app i k (P.barWord Q i k d x y) =
      P'.barWord Q' i k d (f.app i b x) (g.app a k y) :=
  g.underlying.then_word f.underlying k i d x y

def Bimodule.barRaw {P P' : Morita.Bimodule A B} (Q : Morita.Bimodule B C) (i) (k)
    (f : ∀ a, P.c i a →ₗ[ℂ] P'.c i a) :
    (P ⊚ Q).c i k →ₗ[ℂ] (P' ⊚ Q).c i k :=
  barMap (R := P.underlying.right i) (Q := P'.underlying.right i) (Q.underlying.left k) f

lemma Bimodule.barRaw_word (i k) (f : ∀ a, P.c i a →ₗ[ℂ] P'.c i a) {n a b}
    (d : BarWord B.semicategory n a b) (x y) :
    Bimodule.barRaw (P := P) (P' := P') Q i k f (P.barWord Q i k d x y) =
      P'.barWord Q i k d (f b x) y :=
  (barMap_inclusion (R := P.underlying.right i) (Q := P'.underlying.right i)
      (Q.underlying.left k) f n _).trans
    (congrArg _ (layerMap_tmul (R := P.underlying.right i) (Q := P'.underlying.right i)
          (Q.underlying.left k) f n b x
      (d.applyTo (Q.underlying.left k) y)))

lemma BimoduleMap.barMap_inj (Q : Morita.Bimodule B C) (f : BimoduleMap P P') (i k)
    (h : ∀ j, Injective (f.app i j)) :
    Injective ((f.barMap (.id Q)).app i k) := by
  choose g hg using fun j => (f.app i j).map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h j))
  refine LeftInverse.injective (g := Bimodule.barRaw (P := P') (P' := P) Q i k g) ?_
  intro x
  induction x using P.onWords Q i k with
  | _zero => rw [CochainMap.map_zero,map_zero]
  | _add => rw [CochainMap.map_add,map_add]; simp only [*]
  | _word n a b d x y =>
      rw [BimoduleMap.barMap_word, Bimodule.barRaw_word,
        show g b (f.app i b x) = x from DFunLike.congr_fun (hg b) x]
      rfl

variable {T : Type} {X : T → Morita.Bimodule A B}

structure ExhaustiveInclusions (l : Filter T) (f : ∀ t, BimoduleMap (X t) P) : Prop where
  inj (t i j) : Injective ((f t).app i j)
  eventually_mem_range (i j) (x) : ∀ᶠ t in l, ∃ y, (f t).app i j y = x

lemma ExhaustiveInclusions.append (Q : Morita.Bimodule B C) {l : Filter T}
    {f : ∀ t, BimoduleMap (X t) P}
    (h : ExhaustiveInclusions l f) :
    ExhaustiveInclusions l (fun t => (f t).barMap (.id Q)) := by
  refine ⟨fun t i k => BimoduleMap.barMap_inj _ _ _ _ (h.inj t i), ?_⟩
  intro i k x
  induction x using P.onWords Q i k with
  | _zero => exact Eventually.of_forall fun _ => ⟨0,CochainMap.map_zero _⟩
  | _add x y hx hy =>
      refine (hx.and hy).mono ?_
      rintro t ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      exact ⟨_, CochainMap.map_add _ x y⟩
  | _word n a b d x y =>
      refine (h.eventually_mem_range i b x).mono ?_
      rintro t ⟨z, rfl⟩
      exact ⟨_, BimoduleMap.barMap_word _ (.id Q) d z y⟩

lemma ExhaustiveInclusions.cohomology_eventually_mem_range {l : Filter T}
    {f : ∀ t, BimoduleMap (X t) P}
    (h : ExhaustiveInclusions l f) {i j d} {x : P.cohomology i j} (g : Homogeneous d x) :
    ∀ᶠ t in l, ∃ y, Homogeneous d y ∧ (f t).mapCohomology y = x := by
  obtain ⟨x, hx, c, rfl⟩ := (P.c i j).surj_G g
  refine (h.eventually_mem_range i j x).mono ?_
  rintro t ⟨y, e⟩
  have cy : ((X t).c i j).d y = 0 := by
    apply h.inj
    rw [CochainMap.commute_d, e, c, CochainMap.map_zero]
  have gy : y ∈ ((X t).c i j).G d := by
    let u := (f t).app i j
    apply ((X t).c i j).cx.mem_component.mpr
    apply h.inj
    exact (((X t).c i j).cx.map_proj (P.c i j).cx.toGrading u.map
      (fun _ _ g => u.preservesDegree g) d y).trans ((P.c i j).cx.mem_component.mp (e.symm ▸ hx))
  exact ⟨_, ((X t).c i j).cl_G cy gy, (P.c i j).cl_congr e⟩

end

end OAI.CategoryTheory.BigradedDG.Morita
