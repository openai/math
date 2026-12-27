module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RawTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide

/-!
# Identifying motor operations

The public wiring and scalar wide systems are packaged as a single
structure `motor C`, sealed against unfolding. Here we give the
identifications with the push-forward definition by arithmetic
evaluation of raw rectangles and ribbon wide systems.

All identifications here are actually by equality. Use `motor_eq C`
to transport dependent families; `lit` and `connect` as isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Sheet

open P4

variable {C : Context} (D E : Sheet C)

private lemma transport {I A : Type*} [Category* A] (x y : I → A) (f : ∀ i, x i ⟶ y i)
    {i j} (e : i = j) :
    f i ≫ eqToHom (congrArg y e) = eqToHom (congrArg x e) ≫ f j := by
  cases e; simp

/-! Wiring -/

theorem W_eq : D.W = C.R.Wire D.rect :=
  congrArg (fun m => m.W D) (motor_eq C)

def lit : D.W ≅ C.R.eval.flip.obj D.lamp := eqToIso D.W_eq

abbrev litAt (M) : D.W.obj M ≅ (C.R.eval.obj M).obj D.lamp := D.lit.app M

@[reassoc] lemma lit_natural {M N} (f : M ⟶ N) :
    D.W.map f ≫ (D.litAt N).hom =
      (D.litAt M).hom ≫ (C.R.eval.map f).app D.lamp :=
  D.lit.hom.naturality _

@[reassoc] lemma inc_lit {D E : Sheet C} (d : D ≤ E) :
    inc d ≫ E.lit.hom =
    D.lit.hom ≫ C.R.eval.flip.map (spread d) := by
  exact transport _ _ (fun m : Motor C => m.inc d) (motor_eq C)

@[reassoc] lemma inc_litAt {D E : Sheet C} (d : D ≤ E) (M) :
    (inc d).app M ≫ (E.litAt M).hom =
    (D.litAt M).hom ≫ (C.R.eval.obj M).map (spread d) :=
  NatTrans.congr_app (inc_lit d) M

/-- Wiring comparison with rectangular labels. -/
def labelIso : D.W ≅ C.R.label D.rect :=
  D.lit ≪≫ C.R.wireIso _

@[reassoc] lemma inc_label {D E : Sheet C} (d : D ≤ E) :
    inc d ≫ E.labelIso.hom =
      D.labelIso.hom ≫ P2.Box.inc C.R.labelFunctor (rect_mono d) := by
  rw [labelIso, labelIso, Iso.trans_hom, Iso.trans_hom, inc_lit_assoc, Category.assoc]
  exact congrArg (D.lit.hom ≫ ·) (C.R.wireDiagramIso.hom.naturality _)

/-! Actual scalar wide -/

variable (a b : Spokes) {M N : FAb}

abbrev pushed (M) := (D.source a).push _ (D.can a M)

theorem wide_eq (M) : D.wide a M = D.pushed a M :=
  congrArg (fun m => m.wide D a M) (motor_eq C)

def connect (M) : D.wide a M ≅ D.pushed a M :=
  eqToIso (D.wide_eq a M)

private lemma fits_eqToHom {X Y : Wide (Place ℚ) (Curr C)} (e : X = Y) :
    (eqToHom e).Fits 1 := by cases e; exact .id X

lemma fits_connect_hom (M) : (D.connect a M).hom.Fits 1 :=
  fits_eqToHom (D.wide_eq a M)

lemma fits_connect_inv (M) : (D.connect a M).inv.Fits 1 :=
  fits_eqToHom (D.wide_eq a M).symm

@[reassoc] lemma coeff_connect (f : M ⟶ N) :
    D.coeff a f ≫ (D.connect a N).hom =
    (D.connect a M).hom ≫
      Wide.pushNat (C.R.eval.map f.hom) (D.can a M) (D.can a N) := by
  exact transport _ _ (fun m : Motor C => m.coeff D a f) (motor_eq C)

@[reassoc] lemma shift_connect (M) :
    D.shift E a b M ≫ (E.connect b M).hom =
    (D.connect a M).hom ≫
     (Ribbon.res C (D.ribbon a) (E.ribbon b)).push _ (D.can a M) (E.can b M) := by
  exact transport _ _ (fun m : Motor C => m.shift D E a b M) (motor_eq C)

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
