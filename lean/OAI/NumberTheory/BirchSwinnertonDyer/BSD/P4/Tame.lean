module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vane.Vane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pod.Pod

/-!
# Ordinary tame estimates

For controlled families of ribbons. Full Wide-map tameness,
hence on *any* allowed band/section endpoints. The inverse direction
of the Betti identification has a length-vs-cutoff hypothesis.

We assume log cutoffs Lin. To apply with polynomial log cutoffs
simply boost (`Bound.boost`) the argument.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Wrd.UnaryCtrl

open Ribbon

variable {I : Type} {u : I → ℝ} {C : Context} {X : I → Ribbon} {x y : I → Wrd Unit}
variable {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

lemma paint_tame (h : UnaryCtrl u x y f) (hx : Ctrl C u X) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i)) := by
  exact Vane.tame_paint hx h

lemma arrow_tame (h : UnaryCtrl u x y f) (hx : Ctrl C u X)
    (e : ∀ i, (x i).coeff.IsEquivariant (y i).coeff (f i)) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => arrow C ((X i).tag (x i)) ((X i).tag (y i)) (f i)) :=
  (h.paint_tame hx).congr fun i => paint_eq_arrow rfl (e i)

end BSD.P4.Wrd.UnaryCtrl

namespace BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {C : Context}
variable {X Y : I → Ribbon} {a b : I → ℝ}

lemma Geo.betti (hx : Geo u X) (A : Coeff) :
    Geo u (fun i => (X i).betti A) :=
  hx.prim _ (.const ..)

lemma Geo.canSwitch (hy : Geo u Y) (le : ∀ i, (X i).star ≤ (Y i).star) (ha : Lin u a) :
    ∃ b, Lin u b ∧ ∀ i, (X i).star.CanSwitch (Y i).star (a i) (b i) := by
  have e := hy.connector le
  obtain ⟨M, -, h⟩ := e.height.bound
  refine ⟨_, ha.max ((ha.add e.hi).max (((Lin.const u 1).add (Lin.refl u).abs).const_mul M)), ?_⟩
  intro i
  by_cases ne : (X i).star.root = (Y i).star.root
  · exact Aster.canSwitch_same ne (le_max_left ..)
  apply Aster.canSwitch_move ne
  rw [← Aster.connector_move ne]
  exact (e.valid i).canSwitch
    ((le_of_abs_le (h i)).trans (Real.exp_le_exp.mpr (le_max_of_le_right (le_max_right ..))))
    (le_max_of_le_right (le_max_left ..))

namespace Ctrl

lemma betti (hx : Ctrl C u X) (A : Coeff) :
    Ctrl C u (fun i => (X i).betti A) :=
  hx.prim _ (.const ..)

section

variable (hx : Ctrl C u X) (hy : Ctrl C u Y)
include hx hy

lemma switch_tame (r : ∀ i, Switch (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) := by
  exact Pod.tame hx hy r

variable (le : ∀ i, (X i).star ≤ (Y i).star) (base : ∀ i, (X i).base ≤ (Y i).base)
include le base

lemma scalar_tame :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C ((X i).tag 1) ((Y i).tag 1)) :=
  (hx.tag (.const ..)).switch_tame (hy.tag (.const ..)) fun i => .scalar (le i) (base i)

lemma primary_tame (ha : Lin u a) (hb : Lin u b)
    (sw : ∀ i, (X i).star.CanSwitch (Y i).star (a i) (b i)) (A : Primary) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => res C ((X i).prim A (a i)) ((Y i).prim A (b i))) :=
  (hx.prim A ha).switch_tame (hy.prim A hb) fun i => .primary (le i) (base i) (sw i) A

end

variable (hx : Ctrl C u X)
include hx

lemma primary_le_tame (ha : Lin u a) (hb : Lin u b) (e : a ≤ b) (A : Primary) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => res C ((X i).prim A (a i)) ((X i).prim A (b i))) :=
  (hx.prim A ha).switch_tame (hx.prim A hb) fun i => .primary_le _ (e i) A

section
variable {x y : Wrd Unit} {f : Matrix y.ι x.ι ℤ}

lemma unary_paint_tame (h : Wrd.Unary x y f) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).tag x) ((X i).tag y) f) :=
  (h.ctrl u).paint_tame hx

lemma unary_arrow_tame (h : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => arrow C ((X i).tag x) ((X i).tag y) f) :=
  (hx.unary_paint_tame h).congr fun _ => paint_eq_arrow rfl e

end

section
variable {L M : Type} {x : WW L} {y : WW M}

lemma geo_paint_tame (g : Coeff.GeoMap x.coeff y.coeff) (ha : Lin u a) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).tag (x.focus () (a i))) ((X i).tag (y.focus () (a i))) g.matrix) :=
  (Wrd.UnaryCtrl.geo g ha).paint_tame hx

lemma hom_arrow_tame (f : x.coeff ⟶ y.coeff) (ha : Lin u a) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => arrow C ((X i).tag (x.focus () (a i))) ((X i).tag (y.focus () (a i))) f.matrix) :=
  (hx.geo_paint_tame f.geo ha).congr fun _ => paint_eq_arrow rfl (by
    intro p g
    simp only [system, coeff_tag, WW.coeff_act_focus]
    exact f.isEquivariant p g)

end

variable {A B : Primary}

lemma primary_paint_tame (g : Coeff.GeoMap A.obj B.obj) (ha : Lin u a) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).prim A (a i)) ((X i).prim B (a i)) g.matrix) :=
  hx.geo_paint_tame (x := .atom (.plus A) ()) (y := .atom (.plus B) ()) g ha

lemma primary_arrow_tame (f : A.obj ⟶ B.obj) (ha : Lin u a) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => arrow C ((X i).prim A (a i)) ((X i).prim B (a i)) f.matrix) :=
  hx.hom_arrow_tame (x := .atom (.plus A) ()) (y := .atom (.plus B) ()) f ha

lemma ktrivial_tame (k : A.obj.KTrivial) (ha : Lin u a) (hb : Lin u b) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => res C ((X i).prim A (a i)) ((X i).prim A (b i))) := by
  have m : Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).prim A (a i)) ((X i).tag (.base A.obj.ι)) 1) :=
    hx.geo_paint_tame (x := .atom (.plus A) ()) (y := .base (L := Unit) A.obj.ι)
      (k.isKEquivariant (Coeff.kTrivial_triv _) 1).geo ha
  have n : Wide.MapTame C.tame Place.sizeR u
      (fun i => paint C ((X i).tag (.base A.obj.ι)) ((X i).prim A (b i)) 1) :=
    hx.geo_paint_tame (x := .base (L := Unit) A.obj.ι) (y := .atom (.plus A) ())
      ((Coeff.kTrivial_triv _).isKEquivariant k 1).geo hb
  have out i := paints_unary (hx.valid i) (.kOut k (a i) A.obj.ι 1)
  have back i := paints_unary (hx.valid i) (.kIn k (b i) A.obj.ι 1)
  refine (m.comp n (hx.prim A ha).frame_tame (hx.prim A hb).frame_tame (.one ..) (.one ..)
    (fun i => (out i).fits) (fun i => (back i).fits)).congr fun i => ?_
  rw [(out i).comp (back i), Matrix.one_mul, res, identity]
  change _ = arrow C ((X i).prim A (a i)) ((X i).prim A (b i)) (align A.obj.ι A.obj.ι)
  rw [align_self]
  exact paint_eq_arrow rfl (Coeff.Hom.isEquivariant (𝟙 A.obj))

lemma ktrivial_switch_tame (hy : Ctrl C u Y)
    (le : ∀ i, (X i).star ≤ (Y i).star) (base : ∀ i, (X i).base ≤ (Y i).base)
    (k : A.obj.KTrivial) (ha : Lin u a) (hb : Lin u b) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => res C ((X i).prim A (a i)) ((Y i).prim A (b i))) := by
  obtain ⟨c,hc,h⟩ := hy.toGeo.canSwitch le ha
  exact ((hx.primary_tame hy le base ha hc h A).comp (hy.ktrivial_tame k hc hb)
    (hx.prim A ha).frame_tame (hy.prim A hb).frame_tame
    (hy.toGeo.primaryFee_tame le A) (.one ..)
    (fun i => primary_fits (hx.valid i) (hy.valid i) (le i) (base i) (h i) A)
    (fun i => ktrivial_fits (hy.valid i) k _ _)).congr fun i =>
    (primary_link (hx.valid i) (hy.valid i) (le i) (base i) (h i) A).comp
      (ktrivial_link (hy.valid i) k _ _)

lemma betti_tame (hy : Ctrl C u Y)
    (le : ∀ i, (X i).star ≤ (Y i).star) (base : ∀ i, (X i).base ≤ (Y i).base)
    (A : Coeff) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => res C ((X i).betti A) ((Y i).betti A)) :=
  hx.ktrivial_switch_tame hy le base A.kTrivial_template (.const ..) (.const ..)

lemma betti_arrow_tame (A B : Coeff) {f : Matrix B.ι A.ι ℤ}
    (e : B.conj * f = f * A.conj) :
    Wide.MapTame C.tame Place.sizeR u
      (fun i => arrow C ((X i).betti A) ((X i).betti B) f) :=
  hx.unary_arrow_tame (.kTrivial (A := .template A) (B := .template B)
    A.kTrivial_template B.kTrivial_template 0 0 f)
    (A.kTrivial_template.isEquivariant B.kTrivial_template e)

lemma bettiRow_tame (A j) :
    Wide.MapTame C.tame Place.sizeR u (fun i => bettiRow C (X i) A j) := by
  have h := hx.unary_paint_tame (x := .ins (.plus (.template A)) () 0) (y := 1)
    (.kOut (A := .template A) A.kTrivial_template 0 .one (Matrix.single () j 1))
  exact h.congr fun _ => rfl

lemma bettiCol_tame (A j) :
    Wide.MapTame C.tame Place.sizeR u (fun i => bettiCol C (X i) A j) := by
  have h := hx.unary_paint_tame (x := 1) (y := .ins (.plus (.template A)) () 0)
    (.kIn (B := .template A) A.kTrivial_template 0 .one (Matrix.single j () 1))
  exact h.congr fun _ => rfl

lemma bettiOut_tame (A) (ha : Lin u a) :
    Wide.Band.MapTame C.tame u (fun i => bres C ((X i).prim A (a i)) ((X i).betti A.obj)) := by
  exact Vane.tame_out hx A ha

lemma betaRow_tame (A) (ha : Lin u a) (j) :
    Wide.Band.MapTame C.tame u (fun i => betaRow C (X i) A (a i) j) :=
  (hx.bettiOut_tame A ha).comp ((hx.bettiRow_tame A.obj j).localMap (.const ..))
    ((hx.prim A ha).frame_tame.band (.const ..))
    ((hx.tag (.const ..)).frame_tame.band (.const ..)) (.one _) (.one _)
    (fun i => bettiOut_fits (hx.valid i) A _)
    (fun i => bettiRow_fits (hx.valid i) _ j _)

variable {k l : I → ℝ}

lemma bettiIn_short (A : Primary) (ha : Lin u a) (mk : Moderate u k) (ml : Moderate u l)
    (len : Poly u (fun i => max (l i - k i) 0 / Real.exp (a i))) :
    C.tame.GoodMap u (fun i =>
      (bres C ((X i).betti A.obj) ((X i).prim A (a i))).app
        ((bettiIn_fits (hx.valid i) A (a i)).refl (k i))
        ((bettiIn_fits (hx.valid i) A (a i)).refl (l i))) := by
  exact Vane.cheap_in hx A ha mk ml len

lemma betaCol_short (A) (ha : Lin u a) (j) (mk : Moderate u k) (ml : Moderate u l)
    (len : Poly u (fun i => max (l i - k i) 0 / Real.exp (a i))) :
    C.tame.GoodMap u (fun i =>
      (betaCol C (X i) A (a i) j).app
        ((betaCol_fits (hx.valid i) A _ j).refl (k i))
        ((betaCol_fits (hx.valid i) A _ j).refl (l i))) :=
  ((((hx.bettiCol_tame A.obj j).here.localMap (.const ..)).app mk ml mk ml
    (fun i => (bettiCol_fits (hx.valid i) _ j _).refl _)
    (fun i => (bettiCol_fits (hx.valid i) _ j _).refl _)).comp
    (hx.bettiIn_short A ha mk ml len)).congr fun _ => Wide.Band.Hom.app_app ..

end Ctrl
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
