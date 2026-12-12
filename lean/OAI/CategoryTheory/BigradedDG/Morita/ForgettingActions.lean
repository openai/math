import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.CategoryTheory.BigradedDG.Morita.PointedInterchange
import OAI.CategoryTheory.DG.MarkedComparison

/-!
Restricting a pointed equivalence to one side of a bimodule preserves the induced map on cohomology.
-/

/-! ## Face value -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
section
open OAI.Algebra.BigradedComplex BigradedDG Function

namespace PointedZigzag

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {i : I} {j : J} {k : K} {l : L}
  {P P' P'' : PointedBimodule A B i j} {Q Q' : PointedBimodule B C j k} {e : Bool}

/-- Values (at marks). -/
def onCohomology (f : PointedZigzag e P P') :
    CohomologyMap (P.bimodule.c i j) (P'.bimodule.c i j) :=
  f.map.cohomMap

lemma onCohomology_mark (f : PointedZigzag e P P') :
    f.onCohomology P.point = P'.point := f.map_point

lemma onCohomology_bijective (f : PointedEquivalence P P') : Bijective f.onCohomology :=
  f.map.bijective ..

lemma onCohomology_trans (f : PointedZigzag e P P') (g : PointedZigzag e P' P'') (x) :
    (f.trans g).onCohomology x = g.onCohomology (f.onCohomology x) :=
  Zigzag.trans_cohomMap _ _ x

lemma onCohomology_symm (f : PointedEquivalence P P') {x y} (h : f.onCohomology x = y) :
    f.symm.onCohomology y = x := by
  subst y
  exact Zigzag.symm_apply ..

lemma onCohomology_append (f : PointedZigzag e P P') (Q : PointedBimodule B C j k) (x y) :
    (f.append Q).onCohomology (x ⋈ y) = f.onCohomology x ⋈ y :=
  Zigzag.append_barPairing ..

lemma onCohomology_prepend (f : PointedZigzag e Q Q') (P : PointedBimodule A B i j) (x y) :
    (f.prepend P).onCohomology (x ⋈ y) = x ⋈ f.onCohomology y :=
  Zigzag.prepend_barPairing ..

lemma onCohomology_assoc (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k)
    (R : PointedBimodule C D k l)
    (x : P.bimodule.cohomology i j) (y : Q.bimodule.cohomology j k)
      (z : R.bimodule.cohomology k l) :
    (associator P Q R).onCohomology (x ⋈ (y ⋈ z)) = (x ⋈ y) ⋈ z :=
  barAssociator_pair x y z

lemma onCohomology_leftAction (f : PointedZigzag e P P') (a : A.cohomHom i i) (x) :
    f.onCohomology (a ▷ x) = a ▷ f.onCohomology x := Zigzag.leftAction ..

lemma onCohomology_rightAction (f : PointedZigzag e P P') (x) (b : B.cohomHom j j) :
    f.onCohomology (x ◁ b) = f.onCohomology x ◁ b := Zigzag.rightAction ..

lemma onCohomology_op (f : PointedZigzag e P P') (x) :
    f.op.onCohomology x = f.onCohomology x :=
  f.op_cohomology x

open DG DG.DerivedBimodule _root_.CategoryTheory

lemma onCohomology_realize (d : DerivedHom P.bimodule P'.bimodule)
    (mark : DerivedHom.fiberH d P.point = P'.point)
    (iso : e = true → IsIso d) (x) :
    (realize d mark iso).onCohomology x = DerivedHom.fiberH d x := by
  cases e with
  | false => exact DerivedHom.zigzag_h ..
  | true =>
    have := iso rfl
    have b : ∀ i j, Bijective (d.zigzag.cohomMap (i := i) (j := j)) := by
      intro i j
      change Bijective (fun x => d.zigzag.cohomMap (i := i) (j := j) x)
      simp only [DerivedHom.zigzag_h]
      exact DerivedHom.fiberH_bijective d i j
    exact (Zigzag.upgrade_cohomMap d.zigzag b _).trans (DerivedHom.zigzag_h ..)

lemma onCohomology_restrict (s : DGFunctor C A) (t : DGFunctor D B) (k l)
    {P P' : PointedBimodule A B (s.obj k) (t.obj l)} (f : PointedZigzag e P P') (x) :
    (f.restrict s t k l).onCohomology x = f.onCohomology x := by
  rw [restrict, onCohomology_realize]
  change DerivedHom.fiberH (i := k) (j := l) (DerivedHom.restrictBimodule _ _ _) x = _
  rw [DerivedHom.fiberH_restrictBimodule]
  exact Zigzag.derivedHom_cohomology ..

/-- Convert a strict chain equivalence. -/
def ofQuasiIso (f : BimoduleMap P.bimodule P'.bimodule) (q : f.QuasiIso)
    (t : f.mapCohomology P.point = P'.point) :
    PointedEquivalence P P' :=
  ⟨f.toDerivedIso q, (BimoduleMap.toDerivedIso_h ..).trans t⟩

lemma onCohomology_ofQuasiIso (f : BimoduleMap P.bimodule P'.bimodule) (q : f.QuasiIso)
    (t : f.mapCohomology P.point = P'.point) (x) :
    (ofQuasiIso f q t).onCohomology x = f.mapCohomology x :=
  BimoduleMap.toDerivedIso_h ..

end PointedZigzag

namespace AlgebraBimodule

section scalar

variable {J : Type} {A : IndexedCategory J}

private lemma scalar_eq_smul_one (a : scalarAlgebra.homComplex () ()) :
    a = (show ℂ from a) • scalarAlgebra.id () :=
  (mul_one (show ℂ from a)).symm

theorem left_scalar (P : Morita.Bimodule scalarAlgebra A) (a) (j) (x) :
    (P.pairLeft () () j).e a x = (show ℂ from a) • x := by
  nth_rw 1 [scalar_eq_smul_one a]
  rw [map_smul, LinearMap.smul_apply]
  exact congrArg _ (P.unital.b ..)

theorem right_scalar (P : Morita.Bimodule A scalarAlgebra) (j) (x b) :
    (P.pairRight j () ()).e x b = (show ℂ from b) • x := by
  nth_rw 1 [scalar_eq_smul_one b]
  rw [map_smul]
  exact congrArg _ (P.unital.a ..)

end scalar

variable {A : Morita.DGAlgebra}

def ofLeftLinear (P Q : Morita.Bimodule A scalarAlgebra) (f : Hom (P.c () ()) (Q.c () ()))
    (left : ∀ x y, f ((P.pairLeft () () ()).e x y) = (Q.pairLeft ..).e x (f y)) :
    BimoduleMap P Q :=
  BimoduleMap.ofComponents (fun _ _ => f) (fun _ _ _ => left)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ x y; rw [right_scalar, right_scalar]; exact CochainMap.map_smul ..)

def ofRightLinear (P Q : Morita.Bimodule scalarAlgebra A) (f : Hom (P.c () ()) (Q.c () ()))
    (right : ∀ x y, f ((P.pairRight () () ()).e x y) = (Q.pairRight ..).e (f x) y) :
    BimoduleMap P Q :=
  BimoduleMap.ofComponents (fun _ _ => f)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ x y; rw [left_scalar, left_scalar]; exact CochainMap.map_smul ..) (fun _ _ _ => right)

lemma equiv_of_left_linear (P Q : PointedLeftModule A ())
    (f : Hom (P.bimodule.c () ()) (Q.bimodule.c () ())) (q : f.QuasiIso)
    (left : ∀ x y, f ((P.bimodule.pairLeft () () ()).e x y) = (Q.bimodule.pairLeft ..).e x (f y))
    (h : mapH f P.point = Q.point) :
    ∃ e : PointedEquivalence P Q, ∀ x, e.onCohomology x = mapH f x :=
  ⟨PointedZigzag.ofQuasiIso (ofLeftLinear _ _ f left) (fun _ _ => q) h,
    fun _ => PointedZigzag.onCohomology_ofQuasiIso ..⟩

lemma equiv_of_right_linear (P Q : PointedRightModule A ())
    (f : Hom (P.bimodule.c () ()) (Q.bimodule.c () ())) (q : f.QuasiIso)
    (right : ∀ x y, f ((P.bimodule.pairRight () () ()).e x y) = (Q.bimodule.pairRight ..).e (f x) y)
    (h : mapH f P.point = Q.point) :
    ∃ e : PointedEquivalence P Q, ∀ x, e.onCohomology x = mapH f x :=
  ⟨PointedZigzag.ofQuasiIso (ofRightLinear _ _ f right) (fun _ _ => q) h,
    fun _ => PointedZigzag.onCohomology_ofQuasiIso ..⟩

lemma mapH_id_apply (C : Cochain) (x) : mapH C.id x = x := by rw [mapH_id]; rfl

end AlgebraBimodule

variable {A B C : Morita.DGAlgebra} {e : Bool}

abbrev AlgebraBimodule.Marked (A B : Morita.DGAlgebra) := PointedBimodule A B () ()

namespace PointedZigzag

variable {P Q : AlgebraBimodule.Marked A B}

def restrictLeft (f : PointedZigzag e P Q) : PointedZigzag e P.left Q.left :=
  f.restrict (.id _) (B.scalar ()) () ()

lemma onCohomology_leftFace (f : PointedZigzag e P Q) (x) :
    f.restrictLeft.onCohomology x = f.onCohomology x :=
  f.onCohomology_restrict ..

def restrictRight (f : PointedZigzag e P Q) : PointedZigzag e P.right Q.right :=
  f.restrict (A.scalar ()) (.id _) () ()

lemma onCohomology_rightFace (f : PointedZigzag e P Q) (x) :
    f.restrictRight.onCohomology x = f.onCohomology x :=
  f.onCohomology_restrict ..

end PointedZigzag

open DG
open PointedZigzag

section res

variable {I J K : Type} {S : IndexedCategory I} {T : IndexedCategory J} {U : IndexedCategory K}

lemma AlgebraBimodule.exists_left_restriction (s : DGFunctor S T) (i k)
    (P : PointedBimodule T U (s.obj i) k) :
    ∃ f : PointedEquivalence (P.restrict s (.id _) i k) (((toQuasiFunctor s).pointedAt i).comp P),
      ∀ x, f.onCohomology x = (toQuasiFunctor s).mark i ⋈ (show P.bimodule.cohomology
          (s.obj i) k from x) :=
  ⟨⟨P.bimodule.asRestriction s, P.bimodule.asRestriction_h s (i := i) P.point⟩,
      P.bimodule.asRestriction_h s⟩

private lemma restrictRight_quasi (P : Morita.Bimodule S U) (g : DGFunctor T U) :
    (MarkedDG.restrictionCounit P g).barMap.QuasiIso := by
  intro i j
  apply (quasi_iff_total _).mpr
  change Bijective ((MarkedDG.restrictionCounit P g).barMap.mapCohomology (i := i) (j := j))
  apply (Bijective.of_comp_iff _ ((MarkedDG.strictRight g).enter_bij P i j)).mp
  have e (x : P.cohomology i (g.obj j)) := MarkedDG.restrictionCounit_generator P g x
  rw [Function.comp_def, funext e]
  exact bijective_id

lemma AlgebraBimodule.exists_right_restriction (g : DGFunctor T U) (i j)
    (P : PointedBimodule S U i (g.obj j)) :
    ∃ f : PointedEquivalence (P.restrict (.id _) g i j) (P.comp ((MarkedDG.strictRight g).atPt j)),
      ∀ x, f.onCohomology x = (show P.bimodule.cohomology i (g.obj j) from x) ⋈
        (MarkedDG.strictRight g).generator j := by
  refine ⟨(PointedZigzag.ofQuasiIso (P := (P.comp ((MarkedDG.strictRight g).atPt j)))
    (P' := (P.restrict (.id _) g i j)) _ (restrictRight_quasi P.bimodule g) (MarkedDG.restrictionCounit_generator P.bimodule g P.point)).symm, fun x => ?_⟩
  apply onCohomology_symm
  exact (onCohomology_ofQuasiIso ..).trans (MarkedDG.restrictionCounit_generator ..)

end res

private abbrev doubleOppFunctor (A : Morita.DGAlgebra) : DGFunctor A A.op.op where
  obj := id
  map _ _ := CochainMap.id _
  map_comp _ _ := by
    change _ = (A.compPair ..).braided.braided.e _ _
    rw [Pairing.braided_braided]
    rfl
  map_unit _ := rfl

private abbrev ofOpposite (P : PointedLeftModule B.op ()) : PointedRightModule B () :=
  P.op.restrict (scalarAlgebra.op.scalar ()) (doubleOppFunctor B) () ()

private lemma ofOpposite_turn (P : AlgebraBimodule.Marked A B) :
    ∃ e : PointedEquivalence (ofOpposite P.op.left) P.right, ∀ x, e.onCohomology x = x := by
  obtain ⟨e, h⟩ := AlgebraBimodule.equiv_of_right_linear (ofOpposite P.op.left) P.right
    (CochainMap.id _) (CochainMap.quasiIso_id _) (fun x y => by
      change (P.bimodule.pairRight ..).braided.braided.e x y = _
      rw [Pairing.braided_braided]; rfl) (AlgebraBimodule.mapH_id_apply _ _)
  exact ⟨e, fun x => (h x).trans (AlgebraBimodule.mapH_id_apply _ _)⟩

private lemma map_ofOpposite {X Y : PointedLeftModule B.op ()} (f : PointedEquivalence X Y) :
    ∃ e : PointedEquivalence (ofOpposite X) (ofOpposite Y), ∀ x, e.onCohomology x =
      f.onCohomology x :=
  ⟨f.op.restrict _ _ () (), fun _ => (PointedZigzag.onCohomology_restrict ..).trans
      (PointedZigzag.onCohomology_op ..)⟩

lemma PointedZigzag.exists_rightMap_of_opLeft {P : AlgebraBimodule.Marked A B}
    {Q : AlgebraBimodule.Marked C B}
    (f : PointedEquivalence P.op.left Q.op.left) :
    ∃ g : PointedEquivalence P.right Q.right, ∀ x, g.onCohomology x = f.onCohomology x := by
  obtain ⟨a, ha⟩ := ofOpposite_turn P
  obtain ⟨b, hb⟩ := ofOpposite_turn Q
  obtain ⟨e, he⟩ := map_ofOpposite f
  refine ⟨(a.symm.trans e).trans b, fun x => ?_⟩
  rw [onCohomology_trans, hb, onCohomology_trans, onCohomology_symm a (ha x)]
  exact he x

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {A B C D : Morita.DGAlgebra}
  {P P' P'' : AlgebraBimodule.Marked A B} {Q Q' : AlgebraBimodule.Marked B C}
    {R : AlgebraBimodule.Marked C D} {e : Bool}

namespace PointedBimodule

abbrev cohomology (P : AlgebraBimodule.Marked A B) := P.bimodule.cohomology () ()

def distinguishedClass (P : AlgebraBimodule.Marked A B) : P.cohomology := P.point

def pairClasses (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C) (x : P.cohomology)
    (y : Q.cohomology) :
    (P.comp Q).cohomology := x ⋈ y

def leftAction (P : AlgebraBimodule.Marked A B) (a : A.cohomHom () ()) (x : P.cohomology) :
    P.cohomology :=
  a ▷ x

def rightAction (P : AlgebraBimodule.Marked A B) (x : P.cohomology) (b : B.cohomHom () ()) :
    P.cohomology :=
  x ◁ b

def leftVal (P : AlgebraBimodule.Marked A B) : P.cohomology ≃ P.left.cohomology := .refl _

def rightVal (P : AlgebraBimodule.Marked A B) : P.cohomology ≃ P.right.cohomology := .refl _

def oppositeClass (P : AlgebraBimodule.Marked A B) : P.cohomology ≃ P.op.cohomology := .refl _

end PointedBimodule

namespace PointedZigzag
open PointedBimodule

/-- The value of one mark. -/
def MapsTo (f : PointedZigzag e P P') (x : P.cohomology) (y : P'.cohomology) : Prop :=
  f.onCohomology x = y

lemma total (f : PointedZigzag e P P') (x) : ∃ y, f.MapsTo x y := ⟨_, rfl⟩

lemma mapsTo_mark (f : PointedZigzag e P P') :
    f.MapsTo P.distinguishedClass P'.distinguishedClass :=
  f.onCohomology_mark

lemma mapsTo_assoc (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C)
    (R : AlgebraBimodule.Marked C D) (x y z) :
    (associator P Q R).MapsTo
      (P.pairClasses _ x (Q.pairClasses R y z))
      ((P.comp Q).pairClasses R (P.pairClasses Q x y) z) :=
  onCohomology_assoc P Q R x y z

namespace MapsTo

variable {f : PointedZigzag e P P'} {x : P.cohomology} {y : P'.cohomology}

lemma map_eq (h : f.MapsTo x y) : f.onCohomology x = y := h

lemma unique {z} (h : f.MapsTo x y) (k : f.MapsTo x z) : y = z :=
  h.map_eq.symm.trans k.map_eq

lemma symm {f : PointedEquivalence P P'} (h : f.MapsTo x y) :
    f.symm.MapsTo y x := onCohomology_symm _ h

lemma trans {g : PointedZigzag e P' P''} {z}
    (h : f.MapsTo x y) (k : g.MapsTo y z) :
    (f.trans g).MapsTo x z :=
  (onCohomology_trans ..).trans (h.map_eq ▸ k.map_eq)

lemma leftAction (h : f.MapsTo x y) (a) :
    f.MapsTo (P.leftAction a x) (P'.leftAction a y) := by
  rw [← h.map_eq]
  exact f.onCohomology_leftAction ..

lemma rightAction (h : f.MapsTo x y) (b) :
    f.MapsTo (P.rightAction x b) (P'.rightAction y b) := by
  rw [← h.map_eq]
  exact f.onCohomology_rightAction ..

lemma append (h : f.MapsTo x y) (Q : AlgebraBimodule.Marked B C) (z) :
    (f.append Q).MapsTo (P.pairClasses Q x z) (P'.pairClasses Q y z) := by
  rw [← h.map_eq]
  exact f.onCohomology_append Q x z

lemma prepend (h : f.MapsTo x y) (Q : AlgebraBimodule.Marked C A) (z) :
    (f.prepend Q).MapsTo (Q.pairClasses P z x) (Q.pairClasses P' z y) := by
  rw [← h.map_eq]
  exact f.onCohomology_prepend Q z x

lemma left (h : f.MapsTo x y) :
    f.restrictLeft.MapsTo (P.leftVal x) (P'.leftVal y) :=
  (f.onCohomology_leftFace x).trans h.map_eq

lemma right (h : f.MapsTo x y) :
    f.restrictRight.MapsTo (P.rightVal x) (P'.rightVal y) :=
  (f.onCohomology_rightFace x).trans h.map_eq

lemma op (h : f.MapsTo x y) :
    f.op.MapsTo (P.oppositeClass x) (P'.oppositeClass y) :=
  (f.onCohomology_op x).trans h.map_eq

end MapsTo
end PointedZigzag

namespace AlgebraBimodule
open DG

def rightScalar (B : Morita.DGAlgebra) : Marked B scalarAlgebra :=
  (MarkedDG.strictRight (B.scalar ())).atPt ()

def leftScalar (A : Morita.DGAlgebra) : Marked scalarAlgebra A :=
  (toQuasiFunctor (A.scalar ())).pointedAt ()

lemma comp_rightScalar (P : Marked A B) :
    ∃ e : PointedEquivalence P.left (P.comp (rightScalar B)),
      ∀ x, e.MapsTo (P.leftVal x) (P.pairClasses _ x (rightScalar B).distinguishedClass) :=
  exists_right_restriction (B.scalar ()) () () P

lemma leftScalar_comp (P : Marked A B) :
    ∃ e : PointedEquivalence P.right ((leftScalar A).comp P),
      ∀ x, e.MapsTo (P.rightVal x) ((leftScalar A).pairClasses P (leftScalar A).distinguishedClass
          x) :=
  exists_left_restriction (A.scalar ()) () () P

end AlgebraBimodule

namespace PointedBimodule
open PointedZigzag

attribute [local irreducible] PointedZigzag.MapsTo leftVal rightVal pairClasses

lemma leftComp (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C) :
    ∃ f : PointedEquivalence (P.comp Q.left) (P.comp Q).left,
      ∀ x y, f.MapsTo (P.pairClasses _ x (Q.leftVal y))
        ((P.comp Q).leftVal (P.pairClasses Q x y)) := by
  obtain ⟨g, hg⟩ := AlgebraBimodule.comp_rightScalar Q
  obtain ⟨h, hh⟩ := AlgebraBimodule.comp_rightScalar (P.comp Q)
  exact ⟨_, fun x y =>
    (((hg y).prepend P x).trans (mapsTo_assoc ..)).trans (hh _).symm⟩

lemma rightComp (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C) :
    ∃ f : PointedEquivalence (P.right.comp Q) (P.comp Q).right,
      ∀ x y, f.MapsTo (P.right.pairClasses _ (P.rightVal x) y)
        ((P.comp Q).rightVal (P.pairClasses Q x y)) := by
  obtain ⟨g, hg⟩ := AlgebraBimodule.leftScalar_comp P
  obtain ⟨h, hh⟩ := AlgebraBimodule.leftScalar_comp (P.comp Q)
  exact ⟨_, fun x y =>
    (((hg x).append Q y).trans (mapsTo_assoc ..).symm).trans (hh _).symm⟩

end PointedBimodule

end

end

end OAI.CategoryTheory.BigradedDG.Morita
