module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric

/-!
# Change of signal space

A `Beam` is a scaled-affine additive functor preserving coefficients.
It scales normalized prices exactly. Another transport operation is a
rational change of gauge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve Forms _root_.CategoryTheory
open scoped Ac

variable {k : Type} [Field k] {R S : Arith} {s : k →+* R.k} {t : k →+* S.k}

class Signal.Prices (s : k →+* R.k) : Prop where
  regular {P} (L : Form P) : (L.meter s).Regular
  carries {P} (L : Form P) : (L.meter s).Carries (L.meter s).height

attribute [instance] Signal.Prices.regular Signal.Prices.carries

namespace Bundle

variable {X Y : R.Bundle} {f : Mor X.gen Y.gen}

lemma form_pole_lt_top_iff :
    X.form.pole Y.form f < ⊤ ↔ X.Rat Y f := by
  rw [Form.pole_lt_top, bip_form, rational_form, Rat]

lemma Rat.form_pole_eq (h : X.Rat Y f) :
    (X.form.pole Y.form f).toReal = X.deg - R.deg (X.domain Y f).obj := by
  have e := Form.coe_pole (L := X.form) (M := Y.form) (f := f)
  rw [deg_form, bip_form, d_form, h.d_graph, ← EReal.coe_sub] at e
  simpa [-EReal.coe_sub] using congrArg EReal.toReal e

lemma meter_rat (a : X.End s) : (X.meter s).rat a ↔ X.Rat X (KEnd.hom a) :=
  form_pole_lt_top_iff

lemma meter_height (a : X.End s) :
    (X.meter s).height a = (X.form.pole X.form (KEnd.hom a)).toReal / X.rank := rfl

end Bundle

/-- Affine on slope, with explicit dilation `c`. -/
structure Beam (s : k →+* R.k) (t : k →+* S.k) (m : AddMap R S)
    (r c b : ℝ) : Prop where
  rp : 0 < r
  cp : 0 < c
  between : Between s t m
  rank (P) : S.rank (m.g P) = r * R.rank P
  deg : m.Affine (r*c) (r*b)

variable {m : AddMap R S} {r c b : ℝ}

namespace Beam

variable (h : Beam s t m r c b)
include h

lemma bundle_rank (X : R.Bundle) : (m.bundle X).rank = r * X.rank :=
  h.rank _

lemma bundle_deg (X : R.Bundle) :
    (m.bundle X).deg = r*c*X.deg + r*b*X.rank := by
  rw [X.rank_eq_rk]
  exact h.deg _

lemma pole {X Y : R.Bundle} {f : Mor X.gen Y.gen} (hf : X.Rat Y f) :
    ((m.bundle X).form.pole (m.bundle Y).form (m.g.map f)).toReal =
      r * c * (X.form.pole Y.form f).toReal := by
  rw [(m.rat hf).form_pole_eq, hf.form_pole_eq, m.domain hf,
    ← S.deg_iso (m.exactC.leftExact.objComp_isIso _).iso, h.deg,
    (X.fiber_top_iff_rk _).mp hf.fiber_domain, ← X.rank_eq_rk, h.bundle_deg X]
  ring

lemma through (X : R.Bundle) :
    (X.meter s).Through ((m.bundle X).meter t) c (h.between.end X) where
  nonneg := h.cp.le
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat {a} ha := by
    rw [Bundle.meter_rat, Between.hom_end]
    exact m.rat ((Bundle.meter_rat a).mp ha)
  bound := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Bundle.meter_height, Bundle.meter_height, Between.hom_end, h.bundle_rank X,
      h.pole ((Bundle.meter_rat a).mp ha), mul_assoc, mul_div_mul_left _ _ h.rp.ne',
      mul_div_assoc, sub_self, abs_zero]

end Beam

namespace Bundle

variable {X Y : R.Bundle}

lemma Rat.pole_toReal_seq {Z : R.Bundle} {f : Mor X.gen Y.gen} {g : Mor Y.gen Z.gen}
    (hf : X.Rat Y f) (hg : Y.Rat Z g) :
    (X.form.pole Z.form (f ≫ₐ g)).toReal ≤
      (X.form.pole Y.form f).toReal + (Y.form.pole Z.form g).toReal := by
  have h := (form_pole_lt_top_iff.mpr hf).ne
  have j := (form_pole_lt_top_iff.mpr hg).ne
  rw [← ENNReal.toReal_add h j]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h,j⟩) (Form.pole_seq ..)

lemma through_conj (s : k →+* R.k) (e : IsoA X.gen Y.gen)
    (he : X.Rat Y e.hom) :
    (X.meter s).Through (Y.meter s) 1 (KEnd.conj (R.genericScalar s) e) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat {x} hx := (meter_rat _).mpr (he.inv.seq (((meter_rat x).mp hx).seq he))
  bound := by
    refine ⟨((X.form.pole Y.form e.hom).toReal + (Y.form.pole X.form e.inv).toReal) / X.rank,
      fun a ha => ?_⟩
    let f := KEnd.hom a
    have hf : X.Rat X f := (meter_rat a).mp ha
    let g := e.inv ≫ₐ f ≫ₐ e.hom
    have hg : Y.Rat Y g := he.inv.seq (hf.seq he)
    have heq : X.rank = Y.rank := R.rank_iso e
    have hr : 0 ≤ X.rank := R.rank_nonneg _
    rw [one_mul, meter_height, meter_height, ← heq, ← sub_div, abs_div, abs_of_nonneg hr]
    apply div_le_div_of_nonneg_right _ hr
    change |(Y.form.pole Y.form g).toReal - (X.form.pole X.form f).toReal| ≤ _
    have h₁ := he.inv.pole_toReal_seq (hf.seq he)
    have h₂ := he.pole_toReal_seq (hg.seq he.inv)
    rw [show e.hom ≫ₐ g ≫ₐ e.inv = f by simp [g]] at h₂
    rw [abs_le]
    constructor
    · linarith only [h₂, hg.pole_toReal_seq he.inv]
    · linarith only [h₁, hf.pole_toReal_seq he]

end Bundle

namespace Signal

variable {A B : CommAlgCat.{0} k} {x : Signal s A} {y : Signal s B}

lemma Good.rational (hx : x.Good) (a) : x.carrier.Rat x.carrier (x.hom a) :=
  (Bundle.meter_rat _).mp (hx.rat a)

lemma Good.map (hx : x.Good) (h : Beam s t m r c b) :
    (x.map m h.between).Good where
  pos := (mul_pos h.rp hx.pos).trans_eq (h.bundle_rank x.carrier).symm
  rat a := (h.through _).rat (hx.rat a)

lemma Good.replace (hx : x.Good) (Y : R.Bundle) (e) (he : x.carrier.Rat Y e.hom) :
    (x.replace Y e).Good where
  pos := hx.pos.trans_eq (R.rank_iso e)
  rat a := (Bundle.through_conj s e he).rat (hx.rat a)

variable [Points k] [Points.HeightAPI k] [Prices s]

lemma Good.q_comp (hx : x.Good) (f : B ⟶ A) (p) :
    (x.comp f).q p = x.q (Phi.map f p) :=
  hx.rat.q_comp f p

lemma Matches.q {f} (h : x.Matches y f) (hx : x.Good) (hy : y.Good) (p) :
    y.q (Phi.map f p) = x.q p := by
  obtain ⟨e, he, h⟩ := h
  rw [(Bundle.through_conj s e he).q_map hx.rat hy.rat f ?_, one_mul]
  intro a
  apply KEnd.ext
  change y.hom (f a) = e.inv ≫ₐ x.hom a ≫ₐ e.hom
  rw [h]
  simp

lemma Good.q_replace (hx : x.Good) (Y : R.Bundle) (e) (he : x.carrier.Rat Y e.hom) (p) :
    (x.replace Y e).q p = x.q p :=
  ((Bundle.through_conj s e he).q hx.rat (fun _ => rfl) p).trans (one_mul _)

lemma Good.q_map [Prices t] (hx : x.Good) (h : Beam s t m r c b) (p) :
    (x.map m h.between).q p = c * x.q p :=
  (h.through _).q hx.rat (fun _ => rfl) p
