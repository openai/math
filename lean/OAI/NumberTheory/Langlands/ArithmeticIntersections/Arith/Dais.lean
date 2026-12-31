module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Edifice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Roof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric

/-!
# Dais of a signal

Edifice of normalized degree on an arithmetic chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve
open scoped Ac

variable {R : Arith} {k : Type} [Field k] {X Y Z : R.Bundle}

/-- Placing a bundle in a chart via rational generic iso. -/
def pin (e : IsoA Y.gen X.gen) (he : Y.Rat X e.hom) : X.Chart :=
  ⟨(Y.reframe e).form, by
    rw [Form.edist_lt_top, (Y.reframe e).form_pole_lt_top_iff]
    simpa using (Y.integral_reframe_inv e).rat.seq he⟩

lemma integral_pin (e : IsoA Y.gen X.gen) (he : Y.Rat X e.hom)
    (d : IsoA Z.gen X.gen) (hd : Z.Rat X d.hom) (f : Mor X.gen X.gen) :
    (pin e he).val.Integral (pin d hd).val f ↔ Y.Integral Z (e.hom ≫ₐ f ≫ₐ d.inv) := by
  dsimp [pin]
  erw [Bundle.integral_form]
  refine ⟨fun h => (Y.integral_reframe_hom e).seq (h.seq (Z.integral_reframe_inv d)), fun h => ?_⟩
  simpa using (Y.integral_reframe_inv e).seq (h.seq (Z.integral_reframe_hom d))

lemma deg_pin (e : IsoA Y.gen X.gen) (he : Y.Rat X e.hom) :
    (pin e he).deg = Y.deg := by
  erw [Form.Component.deg, pin, Bundle.deg_form]
  rfl

lemma chart_rat (U : X.Chart) : U.val.rep.Rat X (aid X.gen) := by
  erw [← U.val.rep.form_pole_lt_top_iff, Form.form_rep, ← Form.edist_lt_top]
  exact U.finite

lemma pin_chart (U : X.Chart) :
    pin (X := X) (Y := U.val.rep) (.refl _) (chart_rat U) = U := by
  apply Form.Component.val_injective
  dsimp [pin]
  erw [← Bundle.reframe_form, Form.reframe_refl, Form.form_rep]

/-- Reframe within the chart. -/
def slideChart (e : IsoA X.gen X.gen) (he : X.Rat X e.hom) (U : X.Chart) : X.Chart :=
  pin (Y := U.val.rep) e (by
    rw [show e.hom = aid X.gen ≫ₐ e.hom by simp]
    exact (chart_rat U).seq he)

lemma val_slideChart (e : IsoA X.gen X.gen) (he : X.Rat X e.hom) (U : X.Chart) :
    (slideChart e he U).val = U.val.reframe e := by
  dsimp [slideChart, pin]
  erw [← Bundle.reframe_form, Form.form_rep]

lemma slideChart_mono (e : IsoA X.gen X.gen) (he : X.Rat X e.hom) :
    Monotone (slideChart e he) := by
  intro U V h
  rw [← Form.Component.val_le_val, val_slideChart, val_slideChart]
  apply Form.reframe_mono h

lemma slideChart_back (e : IsoA X.gen X.gen) (he : X.Rat X e.hom) (U : X.Chart) :
    slideChart e.symm he.inv (slideChart e he U) = U := by
  apply Form.Component.val_injective
  erw [val_slideChart, val_slideChart, ← Form.reframe_trans]
  simp

def slideOrder (e : IsoA X.gen X.gen) (he : X.Rat X e.hom) : X.Chart ≃o X.Chart where
  toFun := slideChart e he
  invFun := slideChart e.symm he.inv
  left_inv := slideChart_back e he
  right_inv := slideChart_back e.symm he.inv
  map_rel_iff' := by
    intro U V
    refine ⟨fun h => ?_, fun h => slideChart_mono e he h⟩
    rw [← slideChart_back e he U, ← slideChart_back e he V]
    exact slideChart_mono _ _ h

lemma Bundle.genericScalar_integral (X : R.Bundle) (s : k →+* R.k) (a : k) :
    X.Integral X (R.genericScalar s a X.gen) := by
  refine ⟨tScalar (R.kEnd (s a)) X.obj, ?_⟩
  rw [Bundle.map, genericScalar]
  erw [R.ηT.map_tScalar, tScalar_nat]
  simp

namespace Signal

variable {s : k →+* R.k} {A : CommAlgCat.{0} k} (x : Signal s A)

def reach (U V : x.carrier.Chart) : Submodule k A where
  carrier := {a | U.val.Integral V.val (x.hom a)}
  zero_mem' := by rw [Set.mem_ofPred, hom_zero]; exact Form.integral_zero ..
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred, hom_add]
    exact Form.Integral.add ha hb
  smul_mem' := by
    intro a b hb
    rw [Set.mem_ofPred, hom_smul]
    exact Form.Integral.seq (U.val.rep.genericScalar_integral _ _) hb

def unitIso (u : Aˣ) : IsoA x.carrier.gen x.carrier.gen where
  hom := x.hom u
  inv := x.hom (u⁻¹ : Aˣ)
  hom_inv := by rw [← hom_mul, Units.inv_mul, hom_one]
  inv_hom := by rw [← hom_mul, Units.mul_inv, hom_one]


variable {x}

def Good.dais (hx : x.Good) : Edifice k A x.carrier.Chart where
  d U := U.deg / x.rank
  mono _ _ h := div_le_div_of_nonneg_right (Form.deg_mono h) hx.pos.le
  modular U V := by
    rw [← add_div, ← add_div, add_comm (U ⊓ V).deg, Form.Component.deg_sup_add_deg_inf]
  reach := x.reach
  one := by
    intro U V
    change U.val.Integral V.val (x.hom 1) ↔ U.val ≤ V.val
    rw [hom_one, Form.le_iff]
  mul := by
    intro U _ V a b ha hb
    change U.val.Integral V.val (x.hom (a*b))
    rw [mul_comm, hom_mul]
    exact Form.Integral.seq ha hb
  sup ha hb := by exact Form.Integral.of_lub (Form.Component.isLUB_val_sup ..) ha hb
  move u := slideOrder (x.unitIso u) (hx.rational _)
  unit := by
    intro u U V
    change U.val.Integral V.val (x.unitIso u).hom ↔
      (slideChart (x.unitIso u) (hx.rational _) U).val ≤ V.val
    erw [val_slideChart, Form.reframe_le_iff]
  back u U := by
    change (slideChart (x.unitIso u) (hx.rational _) U).val.Integral U.val (x.unitIso u).inv
    erw [val_slideChart]
    exact Form.integral_reframe_inv ..
  deg u U := by
    change (slideChart (x.unitIso u) (hx.rational _) U).val.deg / _ = U.val.deg / _
    erw [val_slideChart, Form.deg_reframe]

lemma Good.reach_dais (hx : x.Good) (U V : x.carrier.Chart) (a : A) :
    a ∈ hx.dais.reach U V ↔ U.val.Integral V.val (x.hom a) := Iff.rfl

lemma Good.pin_dais (hx : x.Good) (e : IsoA Y.gen x.carrier.gen) (d : IsoA Z.gen x.carrier.gen)
    (he : Y.Rat x.carrier e.hom) (hd : Z.Rat x.carrier d.hom) (a : A) :
    a ∈ hx.dais.reach (pin e he) (pin d hd) ↔ Y.Integral Z (e.hom ≫ₐ x.hom a ≫ₐ d.inv) :=
  integral_pin ..

lemma Good.d_pin (hx : x.Good) (e : IsoA Y.gen x.carrier.gen)
    (he : Y.Rat x.carrier e.hom) :
    hx.dais.d (pin e he) = Y.deg / x.rank := congrArg (· / _) (deg_pin ..)

end Signal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
