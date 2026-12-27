module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Manifest

/-!
# Vertical coefficient operations and Betti templates

* `paints_unary`: unary matrix is available via `paint`, fee-free.
* `primary_has`: hom of primary systems via `arrow`.
* `X.betti A`: the ribbon with Betti template coefficients
  (primary Gaussian involution), **log-cutoff zero**.
* `betti_link`: switching Betti templates has no cutoff condition;
  fee that of primary template.
* Templates have global, free matrix units over any ribbon, i.e.,
  like scalar copies *vertically*. Crucial: the switch from template
  to template needn't be scalar with respect to these trivializations!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon

open P3.Stars

/-- Ribbon with Betti template coefficients (involution extended through
Gaussian character). -/
abbrev betti (X : Ribbon) (A : Coeff) :=
  X.prim (.template A) 0

variable {C : Context} {X : Ribbon}

lemma paints_unary (hx : X.Valid C)
    {x y : Wrd Unit} {f} (h : Wrd.Unary x y f) :
    Paints C (X.tag x) (X.tag y) f := by
  exact paints_manifest hx h

lemma unary_has (hx : X.Valid C) {x y : Wrd Unit}
    {f} (h : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f) :
    Has C (X.tag x) (X.tag y) f :=
  (paints_unary hx h).has rfl e

lemma unary_arrow_fits (hx : X.Valid C) {x y : Wrd Unit}
    {f} (h : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f) :
    (arrow C (X.tag x) (X.tag y) f).Fits 1 :=
  (paints_unary hx h).arrow_fits rfl e

lemma unary_link (hx : X.Valid C) {x y : Wrd Unit}
    (eq : x.ι = y.ι) (h : Wrd.Unary x y (align _ _))
    (e : x.coeff.IsEquivariant y.coeff (align _ _)) :
    Link C (X.tag x) (X.tag y) :=
  ⟨eq,unary_has hx h e⟩

lemma unary_fits (hx : X.Valid C) {x y : Wrd Unit}
    (h : Wrd.Unary x y (align _ _))
    (e : x.coeff.IsEquivariant y.coeff (align _ _)) :
    (res C (X.tag x) (X.tag y)).Fits 1 :=
  unary_arrow_fits hx h e

lemma paints_primary (hx : X.Valid C) {A B : Primary}
    (g : Coeff.GeoMap A.obj B.obj) (c) :
    Paints C (X.prim A c) (X.prim B c) g.matrix :=
  paints_unary hx (.primary_geo g c)

lemma primary_has (hx : X.Valid C) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c) :
    Has C (X.prim A c) (X.prim B c) f.matrix :=
  unary_has hx (.primary f c) f.isEquivariant

lemma primary_arrow_fits (hx : X.Valid C) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c) :
    (arrow C (X.prim A c) (X.prim B c) f.matrix).Fits 1 :=
  unary_arrow_fits hx (.primary f c) f.isEquivariant

lemma paints_base (hx : X.Valid C) {a b : Shape} (f : Matrix b a ℤ) :
    Paints C (X.tag (.base a)) (X.tag (.base b)) f :=
  paints_unary hx (.base f)

lemma base_has (hx : X.Valid C) {a b : Shape} (f : Matrix b a ℤ) :
    Has C (X.tag (.base a)) (X.tag (.base b)) f :=
  (paints_base hx f).has rfl fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

lemma base_arrow_fits (hx : X.Valid C) {a b : Shape} (f : Matrix b a ℤ) :
    (arrow C (X.tag (.base a)) (X.tag (.base b)) f).Fits 1 :=
  (paints_base hx f).arrow_fits rfl fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

end BSD.P4.Ribbon

namespace BSD.P4.Wrd.Unary

variable {A B : Primary}

lemma kOut (h : A.obj.KTrivial) (c) (b : Shape) (f : Matrix b A.obj.ι ℤ) :
    Unary (.ins (.plus A) () c) (.base b) f :=
  geo (x := .atom (.plus A) ()) (y := (.base b : WW Unit))
    (h.isKEquivariant (Coeff.kTrivial_triv _) f).geo c

lemma kIn (h : B.obj.KTrivial) (c) (a : Shape) (f : Matrix B.obj.ι a ℤ) :
    Unary (.base a) (.ins (.plus B) () c) f :=
  geo (x := (.base a : WW Unit)) (y := .atom (.plus B) ())
    ((Coeff.kTrivial_triv _).isKEquivariant h f).geo c

lemma kTrivial (ha : A.obj.KTrivial) (hb : B.obj.KTrivial)
    (a b) (f : Matrix B.obj.ι A.obj.ι ℤ) :
    Unary (.ins (.plus A) () a) (.ins (.plus B) () b) f := by
  have h := (kOut ha a A.obj.ι 1).mul (kIn hb b _ f)
  rwa [Matrix.mul_one] at h

end BSD.P4.Wrd.Unary

namespace BSD.P4.Ribbon

variable {C : Context} {X Y : Ribbon}

section
variable {A : Primary}

lemma ktrivial_link (hx : X.Valid C) (k : A.obj.KTrivial) (a b) :
    Link C (X.prim A a) (X.prim A b) :=
  unary_link hx rfl (.kTrivial k k a b _)
    (by
      change A.obj.IsEquivariant A.obj (align _ _)
      rw [align_self]; exact Coeff.Hom.isEquivariant (𝟙 A.obj))

lemma ktrivial_fits (hx : X.Valid C) (k : A.obj.KTrivial) (a b) :
    (res C (X.prim A a) (X.prim A b)).Fits 1 :=
  unary_fits hx (.kTrivial k k a b _)
    (by
      change A.obj.IsEquivariant A.obj (align _ _)
      rw [align_self]; exact Coeff.Hom.isEquivariant (𝟙 A.obj))

lemma ktrivial_switch (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (k : A.obj.KTrivial) (a b) :
    Link C (X.prim A a) (Y.prim A b) := by
  obtain ⟨c,hc⟩ := (hy.arithmetic.switch_eventually le a).exists
  exact (primary_link hx hy le base hc A).trans (ktrivial_link hy k c b)

lemma ktrivial_switch_fits (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (k : A.obj.KTrivial) (a b) :
    (res C (X.prim A a) (Y.prim A b)).Fits (X.star.primaryFee Y.star A) := by
  obtain ⟨c,hc⟩ := (hy.arithmetic.switch_eventually le a).exists
  have h := (primary_fits hx hy le base hc A).comp (ktrivial_fits hy k c b)
  rwa [(primary_link hx hy le base hc A).comp (ktrivial_link hy k c b), one_mul] at h

end

lemma betti_link (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (A : Coeff) :
    Link C (X.betti A) (Y.betti A) :=
  ktrivial_switch hx hy le base A.kTrivial_template 0 0

lemma betti_fits (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (A : Coeff) :
    (res C (X.betti A) (Y.betti A)).Fits (X.star.primaryFee Y.star (.template A)) :=
  ktrivial_switch_fits hx hy le base A.kTrivial_template 0 0

lemma paints_betti (hx : X.Valid C) (A B : Coeff) (f : Matrix B.ι A.ι ℤ) :
    Paints C (X.betti A) (X.betti B) f :=
  paints_unary hx (.kTrivial (A := .template A) (B := .template B)
    A.kTrivial_template B.kTrivial_template 0 0 f)

lemma betti_has (hx : X.Valid C) (A B : Coeff) {f : Matrix B.ι A.ι ℤ}
    (e : B.conj * f = f * A.conj) :
    Has C (X.betti A) (X.betti B) f :=
  (paints_betti hx A B f).has rfl (A.kTrivial_template.isEquivariant B.kTrivial_template e)

lemma betti_arrow_fits (hx : X.Valid C) (A B : Coeff) {f : Matrix B.ι A.ι ℤ}
    (e : B.conj * f = f * A.conj) :
    (arrow C (X.betti A) (X.betti B) f).Fits 1 :=
  (paints_betti hx A B f).arrow_fits rfl
    (A.kTrivial_template.isEquivariant B.kTrivial_template e)

lemma paints_to_base (hx : X.Valid C) (A : Coeff) (b : Shape) (f : Matrix b A.ι ℤ) :
    Paints C (X.betti A) (X.tag (.base b)) f :=
  paints_unary hx (.kOut (A := .template A) A.kTrivial_template 0 b f)

lemma paints_of_base (hx : X.Valid C) (A : Coeff) (b : Shape) (f : Matrix A.ι b ℤ) :
    Paints C (X.tag (.base b)) (X.betti A) f :=
  paints_unary hx (.kIn (B := .template A) A.kTrivial_template 0 b f)

lemma paints_to_scalar (hx : X.Valid C) (A : Coeff) (f : Matrix Unit A.ι ℤ) :
    Paints C (X.betti A) (X.tag 1) f :=
  paints_to_base hx A .one f

lemma paints_of_scalar (hx : X.Valid C) (A : Coeff) (f : Matrix A.ι Unit ℤ) :
    Paints C (X.tag 1) (X.betti A) f :=
  paints_of_base hx A .one f

/-- Vertical matrix row on the Betti template. -/
abbrev bettiRow (C : Context) (X : Ribbon) (A : Coeff) (i : A.ι) :=
  paint C (X.betti A) (X.tag 1) (Matrix.single () i 1)

/-- Vertical matrix column on the Betti template. -/
abbrev bettiCol (C : Context) (X : Ribbon) (A : Coeff) (i : A.ι) :=
  paint C (X.tag 1) (X.betti A) (Matrix.single i () 1)

lemma bettiRow_fits (hx : X.Valid C) (A i) : (bettiRow C X A i).Fits 1 :=
  (paints_to_scalar hx A _).fits

lemma bettiCol_fits (hx : X.Valid C) (A i) : (bettiCol C X A i).Fits 1 :=
  (paints_of_scalar hx A _).fits

lemma bettiCol_row (hx : X.Valid C) (A : Coeff) (i j : A.ι) :
    bettiCol C X A i ≫ bettiRow C X A j = if i = j then 𝟙 _ else 0 := by
  rw [(paints_of_scalar hx A _).comp (paints_to_scalar hx A _)]
  split
  · next h =>
      subst j
      have e : Matrix.single () i (1 : ℤ) * Matrix.single i () (1 : ℤ) = 1 := by
        rw [Matrix.single_mul_single_same,one_mul]; ext ⟨⟩ ⟨⟩; simp
      exact (congrArg _ e).trans (paint_one (hx.tag _))
  · next h =>
      exact (congrArg _ (Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _)).trans (paint_zero ..)

lemma bettiRow_col (hx : X.Valid C) (A : Coeff) (i j : A.ι) :
    bettiRow C X A i ≫ bettiCol C X A j =
      paint C (X.betti A) (X.betti A) (Matrix.single j i 1) := by
  rw [(paints_to_scalar hx A _).comp (paints_of_scalar hx A _)]
  congr 1
  exact (Matrix.single_mul_single_same ..).trans (congrArg _ (one_mul _))

lemma sum_bettiRow_col (hx : X.Valid C) (A : Coeff) :
    ∑ i, bettiRow C X A i ≫ bettiCol C X A i = 𝟙 _ := by
  simp only [bettiRow_col hx]
  rw [← Paints.paint_sum]
  · exact (congrArg _ Matrix.sum_single_one).trans (paint_one (hx.tag _))
  · exact fun _ _ => paints_betti hx A A _

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
