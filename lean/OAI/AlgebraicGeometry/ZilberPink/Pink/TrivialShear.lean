module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic

/-!
# Dummy Shear
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix OAI.NumberTheory.Transcendence.MixedTate.Jets

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Dummy

abbrev n := Unit ⊕ Unit

def hd : SDel →* GL n ℂ where
  toFun s := (HMatrix.unit (J_squared ..) s).unit
  map_one' := Units.ext (HMatrix.one _)
  map_mul' s t := Units.ext (HMatrix.mul (J_squared ..) s t)

def h : Hodge (QGrp.gl n) where
  hom := hd.codRestrict _ (fun _ => trivial)
  regular := ((regular_units_hom_iff hd).mpr (HMatrix.regular _)).subtype_mk _

lemma h_i : (h.rep iDel).val = J Unit ℂ := HMatrix.I_eval _

open scoped ComplexOrder
@[implicit_reducible] def shear (c : ℂ) : Shear where
  V := n
  nonempty := inferInstance
  ψ := J Unit ℂ
  rat σ _ := twist_J σ
  skew := J_transpose ..
  h := h
  real s := Subtype.ext (Units.ext (by
    have e := HMatrix.cc_eval (J Unit ℂ) s
    rw [twist_J] at e
    exact e.symm))
  types s := by rw [h_i]; rfl
  sim s := HMatrix.adjoint (J_squared ..) (by rw [J_transpose, Matrix.neg_mul]) s
  positive := by rw [h_i,J_squared,neg_neg]; exact PosDef.one
  v := 0
  vr σ _ := twist_zero σ
  c := c
