module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Sec

/-!
# Sections and base change
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec

open AGp

variable {S T U X Y : Scheme.{0}} {A : AGp S} {s : X ⟶ S}

def retag {t : X ⟶ S} (h : s = t) : Sec A s ≃+ Sec A t where
  toFun x := ⟨x.hom,x.over.trans h⟩
  invFun x := ⟨x.hom,x.over.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := by subst h; intros; rfl

@[simp]
lemma retag_hom {t : X ⟶ S} (h : s = t) (x : Sec A s) : (retag h x).hom = x.hom := by
  subst h; rfl

section

variable {R : Type} [CommRing R] {A B : AGp (Sp R)}

/-- An affine point supplies a global section. -/
def ofRat : A.ratPt ≃+ Sec A (𝟙 (Sp R)) :=
  ofPt.trans (retag Sp.map_id)

@[simp]
lemma ofRat_hom (x : A.ratPt) : (ofRat x).hom = x.val.hom := rfl

@[simp]
lemma map_ofRat (f : A ⟶ B) (x : A.ratPt) : map f (ofRat x) = ofRat (f.pt _ x) := by
  ext1
  rw [map_hom, ofRat_hom, ofRat_hom, ← alg_val]
  rfl

end

/-- Restrict a global section. -/
def res (s : X ⟶ S) : Sec A (𝟙 S) →+ Sec A s :=
  pull s (Category.comp_id _)

@[simp]
lemma res_hom (s : X ⟶ S) (x : Sec A (𝟙 S)) : (res s x).hom = s ≫ x.hom := rfl

@[simp]
lemma res_id (x : Sec A (𝟙 S)) : res (𝟙 S) x = x := pull_id x

@[simp]
lemma pull_res (f : Y ⟶ X) {t : Y ⟶ S} (h : f ≫ s = t) (x : Sec A (𝟙 S)) :
    pull f h (res s x) = res t x := by
  subst t; exact pull_pull ..

@[simp]
lemma map_res {B : AGp S} (f : A ⟶ B) (s : X ⟶ S) (x : Sec A (𝟙 S)) :
    map f (res s x) = res s (map f x) :=
  (pull_map ..).symm

lemma cart_id (x : Sec A s) : cart (.id A) (Category.comp_id _) x = x :=
  Sec.ext (Category.comp_id _)

variable {B : AGp T} {u : T ⟶ S} {t : X ⟶ T}

lemma pull_cart (f : Y ⟶ X) {t' : Y ⟶ T} (h : f ≫ t = t') {s' : Y ⟶ S} (h' : f ≫ s = s')
    (a : Cart u B A) (e : t ≫ u = s) (x : Sec B t) :
    pull f h' (cart a e x) = cart a (by rw [← h, Category.assoc,e,h']) (pull f h x) := by
  ext1; simp

lemma cart_comp {C : AGp U} {v : U ⟶ T} {r : X ⟶ U}
    (a : Cart u B A) (b : Cart v C B)
    (e : r ≫ v = t) (e' : t ≫ u = s) (x : Sec C r) :
    cart (b.comp a) (by rw [← Category.assoc, e, e']) x = cart a e' (cart b e x) :=
  Sec.ext (Category.assoc ..).symm

/-- Base change a global section. -/
def base (a : Cart u B A) : Sec A (𝟙 S) →+ Sec B (𝟙 T) :=
  (cart a (Category.id_comp _)).symm.toAddMonoidHom.comp (res u)

@[simp]
lemma cart_base (a : Cart u B A) (x : Sec A (𝟙 S)) :
    cart a (Category.id_comp _) (base a x) = res u x :=
  AddEquiv.apply_symm_apply ..

@[simp]
lemma cart_res_base (a : Cart u B A) (e : t ≫ u = s) (x : Sec A (𝟙 S)) :
    cart a e (res t (base a x)) = res s x := by
  rw [← pull_res t e, ← cart_base a x, pull_cart t (Category.comp_id _)]
  rfl

@[reassoc (attr := simp)]
lemma base_hom (a : Cart u B A) (x : Sec A (𝟙 S)) :
    (base a x).hom ≫ a.alg.hom = u ≫ x.hom :=
  congrArg hom (cart_base a x)

lemma base_map {D : AGp S} {E : AGp T} {f : A ⟶ D} {g : B ⟶ E}
    {a : Cart u B A} {d : Cart u E D} (w : a.Comm d g f) (x : Sec A (𝟙 S)) :
    base d (map f x) = map g (base a x) := by
  apply (cart d (Category.id_comp _)).injective
  rw [cart_base, cart_natural _ _ _ _ _ w, cart_base, map_res]

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec
