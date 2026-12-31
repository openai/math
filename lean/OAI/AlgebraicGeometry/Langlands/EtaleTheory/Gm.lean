module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Multiplicative group

Regular functions/units as natural families on affine points.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {A B : CommAlgCat.{0} ℤ} {R S : Type} [CommRing R] [CommRing S]
variable {X Y : Spc}

abbrev Gm.Func (X : Spc) := (QC.unit X).Sec

namespace Gm.Func

def pull (f : Y ⟶ X) : Func X →+* Func Y :=
  (QC.Sec.pullAlgHom f).toRingHom

def eval (x : X A) : Func X →+* A := (QC.Sec.evalAlgHom x).toRingHom

lemma eval_pull (x : Y A) (f : Y ⟶ X) (r : Func X) :
    eval x (pull f r) = eval (f.app x) r := rfl

lemma eval_map (φ : A ⟶ B) (x : X A) (r : Func X) :
    φ (eval x r) = eval (X.map φ x) r :=
  r.naturality_unit φ rfl

lemma ext {r s : Func X} (h : ∀ (A) (x : X A), eval x r = eval x s) : r = s :=
  QC.Sec.ext h

/-- Constants via a base. -/
def base (f : X ⟶ Spec A) : A →+* Func X where
  toFun a := {
    eval {_} x := (show A ⟶ _ from f.app x) a
    naturality _ h := ConcreteCategory.congr_hom ((f.naturality _ _).symm.trans
      (congrArg f.app h)) a
  }
  map_zero' := ext fun _ x => map_zero (show A ⟶ _ from f.app x).hom
  map_one' := ext fun _ x => map_one (show A ⟶ _ from f.app x).hom
  map_add' _ _ := ext fun _ x => map_add (show A ⟶ _ from f.app x).hom ..
  map_mul' _ _ := ext fun _ x => map_mul (show A ⟶ _ from f.app x).hom ..

lemma eval_base (x : X A) (f : X ⟶ Spec B) (b : B) :
    eval x (base f b) = (show B ⟶ A from f.app x) b := rfl

lemma pull_base (g : Y ⟶ X) (f : X ⟶ Spec A) (a : A) :
    pull g (base f a) = base (g ≫ f) a := rfl

lemma eval_id_bijective (A : CommAlgCat.{0} ℤ) :
    Function.Bijective (eval (X := Spec A) (𝟙 A)) := by
  refine ⟨fun {r s} e => ext fun B x => ?_, fun a => ⟨base (𝟙 _) a,rfl⟩⟩
  have := congrArg (show A ⟶ B from x) e
  erw [eval_map,eval_map] at this
  exact this

/-- Build a map to an affine by a map to regular functions. -/
def toSpec (p : A →+* Func X) : X ⟶ Spec A where
  app x := ofRingMap ((eval x).comp p)
  naturality {B C} φ x := by
    change @Eq (A ⟶ C) _ _
    ext a
    exact (eval_map φ x (p a)).symm

lemma base_toSpec (p : A →+* Func X) : base (toSpec p) = p :=
  RingHom.ext fun _ => ext fun _ _ => rfl

lemma toSpec_base (f : X ⟶ Spec A) : toSpec (base f) = f := rfl

def test (x : spec R ⟶ X) : Func X →+* R :=
  eval (x.app (𝟙 _))

lemma test_pull (x : spec R ⟶ Y) (f : Y ⟶ X) (r : Func X) :
    test x (pull f r) = test (x ≫ f) r := rfl

lemma test_sp (φ : R →+* S) (x : spec R ⟶ X) (r : Func X) :
    φ (test x r) = test (sp φ ≫ x) r := by
  let ψ : aff R ⟶ aff S := ofRingMap φ
  have := eval_map ψ (x.app (𝟙 _)) r
  erw [← x.naturality] at this
  exact this

lemma test_ext {r s : Func X}
    (h : ∀ (R : Type) [CommRing R] (x : spec R ⟶ X), test x r = test x s) : r = s := by
  apply ext; intro A
  cases A using affCases with
  | ofAff R =>
    intro x
    simpa only [test, ofPoint_id] using h R (ofPoint x)

def geo (p : etale.Pt X) : Func X →+* p.F := test p.x

lemma geo_pull (p : etale.Pt Y) (f : Y ⟶ X) (r : Func X) :
    geo p (pull f r) = geo (p.map f) r := rfl

lemma isUnit (r : Func X) (h : ∀ p : etale.Pt X, geo p r ≠ 0) : IsUnit r := by
  have h' (A) (x : X A) : IsUnit (eval x r) :=
    isUnit_of_geo _ fun K φ => by
      rw [eval_map]
      simpa only [geo,test,ofPoint_id] using h ⟨K,ofPoint (X.map φ x)⟩
  let u (A) (x : X A) := (h' A x).unit
  let s : Func X := {
    eval x := ↑(u _ x)⁻¹
    naturality {A B x y} φ e := by
      subst y
      let g := Units.map φ.hom.toMonoidHom
      have e : g (u _ x) = u _ (X.map φ x) := Units.ext (eval_map φ x r)
      exact congrArg Units.val ((map_inv g (u _ x)).trans (congrArg Inv.inv e))
  }
  exact IsUnit.of_mul_eq_one s (ext fun A x => (u A x).val_inv)

end Gm.Func

abbrev Gm.Section (X : Spc) := Additive (Gm.Func X)ˣ

def Gm.res (f : Y ⟶ X) : Gm.Section X →+ Gm.Section Y :=
  (Units.map (Gm.Func.pull f).toMonoidHom).toAdditive

@[instance_reducible]
def Gm (X : Spc) : Psh X :=
  ⟨fun {U} _ => Ab.of (Gm.Section U),
    fun _ f => Gm.res f, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

namespace Gm

lemma res_comp {Z : Spc} (g : Z ⟶ Y) (f : Y ⟶ X) :
    res (g ≫ f) = (res g).comp (res f) := rfl

def eval (x : X A) : Section X →+ Additive Aˣ :=
  (Units.map (Func.eval x).toMonoidHom).toAdditive

lemma eval_res (x : Y A) (f : Y ⟶ X) (r : Section X) :
    eval x (res f r) = eval (f.app x) r := rfl

lemma ext {r s : Section X} (h : ∀ (A) (x : X A), eval x r = eval x s) : r = s := by
  change r.toMul = s.toMul
  exact Units.ext (Func.ext fun A x => congrArg (fun z => z.toMul.val) (h A x))

def ofBase (f : X ⟶ Spec A) : Additive Aˣ →+ Section X :=
  (Units.map (Func.base f).toMonoidHom).toAdditive

def test (x : spec R ⟶ X) : Section X →+ Additive Rˣ := eval (x.app (𝟙 _))

lemma test_ext {r s : Section X}
    (h : ∀ (R : Type) [CommRing R] (x : spec R ⟶ X), test x r = test x s) : r = s := by
  change r.toMul = s.toMul
  exact Units.ext (Func.test_ext fun R _ x => congrArg (fun z => z.toMul.val) (h R x))

def geo (p : etale.Pt X) : Section X →+ Additive p.Fˣ := test p.x

lemma geo_res (p : etale.Pt Y) (f : Y ⟶ X) (r : Section X) :
    geo p (res f r) = geo (p.map f) r := rfl

lemma test_sp (φ : R →+* S) (x : spec R ⟶ X) (r : Section X) :
    φ (test x r).toMul.val = (test (sp φ ≫ x) r).toMul.val :=
  Func.test_sp _ _ _

lemma test_id_bijective (R : Type) [CommRing R] :
    Function.Bijective (test (𝟙 (spec R))) := by
  refine ⟨fun {r s} e => ?_, fun a => ⟨ofBase (𝟙 _) a,rfl⟩⟩
  change r.toMul = s.toMul
  exact Units.ext ((Func.eval_id_bijective (aff R)).1 (congrArg (fun z => z.toMul.val) e))

end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
