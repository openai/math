module

public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# The chart of all bundles in an AC

Graph rules can be transferred along this bridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC

variable (A : AC)

abbrev palette : Palette A.G where
  Expr := A.Bundle
  obj B := B.fiber
  pair B D := B ×ᵦ D
  pairIso _ _ := .refl _

theorem refl_pairIso (B D : A.Bundle) :
    (A.palette.pairIso B D).symm = Obj.Iso.refl _ :=
  Obj.Iso.symm_refl _

def chart : Chart A.palette where
  d B := Bundle.D B
  add B D U V := by
    rw [Palette.pairCut, refl_pairIso, Iso.cut_refl]
    exact Bundle.deg_prod B D U V
  diag B := by
    rw [Palette.graph, refl_pairIso, Iso.cut_refl]
    exact ((Bundle.integral_iff_graph B B _).mp (Bundle.id B).integral).trans
      (Bundle.deg_top B).symm
  swap := by
    intro (B : A.Bundle) (D : A.Bundle) U
    rw [Palette.swapIso, refl_pairIso]
    let m := (B.snd D).prod (B.fst D)
    let e := m.toIso (prodComm B.obj D.obj).bijective
    exact e.deg_map U
  assoc := by
    intro (B : A.Bundle) (D : A.Bundle) (E : A.Bundle) U
    rw [Palette.assocIso, refl_pairIso, refl_pairIso]
    let p := (B ×ᵦ D).fst E
    let m := ((B.fst D).comp p).prod (((B.snd D).comp p).prod ((B ×ᵦ D).snd E))
    let e := m.toIso (prodAssoc B.obj D.obj E.obj).bijective
    exact e.deg_map U

lemma chart_closed : A.chart.Closed :=
  fun B => Bundle.closed_D B

variable {A}
namespace Bundle

variable (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber)

lemma chart_d : A.chart.d B = B.D := rfl

lemma chart_paired : A.chart.paired B D = (B ×ᵦ D).D := by
  rw [Chart.paired, Degree.pull, A.refl_pairIso, Iso.cut_refl]
  rfl

lemma chart_integral : A.chart.Integral B D f ↔ B.Integral D f := by
  rw [Chart.Integral, chart_paired, chart_d,
      extd_D, extd_D, deg_top, integral_iff_graph]

lemma chart_rational : A.chart.Rational B D f ↔ B.Rational D f := by
  rw [Chart.Rational, chart_paired, reg_D, rational_iff]

lemma chart_poleOn : A.chart.poleOn B D f = B.poleOn D f := by
  funext
  rw [Chart.poleOn, chart_paired]
  rfl

lemma chart_pole : A.chart.pole B D f = B.pole D f := by
  by_cases h : A.chart.Rational B D f
  · rw [h.pole_eq, chart_poleOn, poleOn, Chart.graphOn_top, price_top,
        ((chart_rational ..).mp h).pole_eq]
  · rw [(A.chart.pole_eq_top ..).mpr h,
      (B.pole_eq_top ..).mpr ((chart_rational ..).not.mp h)]

lemma chart_paid (k) : A.chart.Paid B D f k ↔ B.Paid D f k := by
  rw [Chart.paid_iff, chart_rational, chart_poleOn, poleOn, Chart.graphOn_top,
      price_top, paid_iff_price]

variable {B D} {f : B.fiber ⟶ₒ D.fiber} {k : ℝ}

lemma Paid.chart (hf : B.Paid D f k) : A.chart.Paid B D f k := (chart_paid ..).mpr hf

lemma Rational.chart (hf : B.Rational D f) : A.chart.Rational B D f :=
  (chart_rational ..).mpr hf

lemma Integral.chart (hf : B.Integral D f) : A.chart.Integral B D f :=
  (chart_integral ..).mpr hf

namespace Hom

open Function
variable (i : B ⟶ᵦ D)

lemma satMono (h : i.IsStrict) (hi : Injective i.obj) :
    A.chart.SatMono B D i.fiber := by
  have hin := i.injective_iff.mpr hi
  refine ⟨i.integral.chart, hin, ?_⟩
  exact i.deg_map h hi ⊤ |>.symm

lemma satMono_iff :
    A.chart.SatMono B D i.fiber ↔ i.IsStrict ∧ Injective i.obj := by
  refine ⟨fun h => ⟨?_, i.injective_iff.mp h.injective⟩, fun ⟨h,g⟩ => i.satMono h g⟩
  rw [isStrict_iff_deg, Obj.Hom.ker_eq_bot.mpr h.injective, deg_bot, zero_add, ← deg_top]
  exact h.eq

lemma strictEpi (h : Surjective i.obj) :
    A.chart.StrictEpi B D i.fiber := by
  obtain ⟨hs,hf⟩ := i.surjective_iff.mp h
  refine ⟨i.integral.chart, hf, ?_⟩
  rw [i.isStrict_iff_deg, Obj.Hom.range_eq_top.mpr hf, ← deg_top] at hs
  exact hs

lemma strictEpi_iff : A.chart.StrictEpi B D i.fiber ↔ Surjective i.obj := by
  refine ⟨fun h => i.surjective_iff.mpr ⟨?_, h.surjective⟩, i.strictEpi⟩
  rw [isStrict_iff_deg, Obj.Hom.range_eq_top.mpr h.surjective, ← deg_top]
  exact h.eq

end Hom

lemma Iso.isom (e : B ≅ᵦ D) : A.chart.Isom B D e.fiber :=
  ⟨e.hom.integral.chart, e.symm.hom.integral.chart⟩

end Bundle
end OAI.NumberTheory.BSD.AC
