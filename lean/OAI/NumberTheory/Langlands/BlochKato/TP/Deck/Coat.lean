module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Send
public import OAI.NumberTheory.Langlands.BlochKato.TP.Guarding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeepDiagonal

/-!
# A negative line on the active stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve Tower Tower.Active Arith

namespace Deck
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable {e : T.Active true} (d : e.Diagonal)

/-- Old pin negative. -/
abbrev shade (e : T.Active true) (p : Pin) : e.R.UnitForm :=
  e.m.unitForm (-pinLine B p).form

/-- Mixed negative. -/
def coat (p : Pole T.K) : e.R.UnitForm :=
  shade e p.1 + d.negative false (by decide) p.depth

variable {p r : Pole T.K}

lemma negative_pin (B : Base) {x : Pin} (hx : 0 ≤ x) : (-pinLine B x).form ≤ 0 :=
  show -pinLine B x ≤ 0 from neg_nonpos.mpr (pinLine_nonneg B hx)

lemma shade_nonpos (e : T.Active true) {x : Pin} (hx : 0 ≤ x) : shade e x ≤ 0 :=
  (e.m.unitForm_mono (negative_pin _ hx)).trans e.m.unitForm_zero.le

lemma coat_nonpos (hp : 0 ≤ p) : coat d p ≤ 0 :=
  add_nonpos (shade_nonpos e hp.1) ((d.lines _ _).negative_le _)

lemma coat_pin (x : Pin) : coat d (Pole.pin T.K x) = shade e x := by
  unfold coat Diagonal.negative
  simp

variable [B.Valid]

lemma shade_add (e : T.Active true) (x y : Pin) :
    shade e (x+y) = shade e x + shade e y := by
  simp [shade, pinLine_add, add_comm]

lemma shade_zero (e : T.Active true) : shade e 0 = 0 := by simp [shade, pinLine_zero]

lemma shade_deg (e : T.Active true) (x : Pin) : (shade e x).deg = -Pin.width x := by
  rw [shade, TMap.unitForm, Form.deg_reframe, AddMap.form, Bundle.deg_form,
    ← pinLine_deg B, ← Twist.deg_neg]
  exact e.m.deg_eq _

lemma coat_deg (hp : 0 ≤ p) : (coat d p).deg = -Pole.width p := by
  change (shade e p.1 +ᵥ (d.lines _ _).negative p.depth).deg = _
  rw [Form.vadd_def, Form.deg_reframe, Form.deg_tensor, e.R.rank_unit, one_mul, mul_one,
    Lines.deg_negative, shade_deg, ← Pole.width_add_mass_depth hp]
  abel

lemma coat_add (hp : 0 ≤ p) (hr : 0 ≤ r) : coat d (p + r) = coat d p + coat d r := by
  have hd : Pole.depth (p+r) = p.depth + r.depth :=
    Profile.ext fun _ ↦ by
      rw [Profile.add_apply, Pole.depth_apply (add_nonneg hp hr), Pole.depth_apply hp, Pole.depth_apply hr]
      rfl
  unfold coat Diagonal.negative
  rw [Prod.fst_add, shade_add, hd, Lines.negative_add, add_add_add_comm]

lemma coat_zero : coat d 0 = 0 :=
  (coat_pin d 0).trans (shade_zero e)

lemma coat_anti (hp : 0 ≤ p) (hpr : p ≤ r) : coat d r ≤ coat d p := by
  have h := sub_nonneg.mpr hpr
  rw [← add_sub_cancel p r, coat_add _ hp h]
  exact add_le_of_nonpos_right (coat_nonpos _ h)

lemma coat_anchor {a : Anchor T.K} (ha : 0 ≤ a) :
    coat d (Pole.anchor a) = d.negative false (by decide) (Anchor.profile ha) := by
  simp [coat, ha, shade_zero]

variable [e.Valid] [SendAPI] {q : LieQuotient T.K} (X : Deck q) (hx : 0 ≤ X.w)

variable (e) in
/-- Escaped prior. -/
def bright (hx : 0 ≤ X.w) (p : Pole T.K) : (X.send e).source.Cut :=
  e.m.g.sub (kPin q X.label X.w p.1) ⊓ X.escape e hx p.depth

variable (e) in
/-- Its saturation. -/
abbrev white (hx : 0 ≤ X.w) (p : Pole T.K) : Sb (X.send e).source.obj :=
  (X.send e).source.sat (X.bright e hx p)

variable (e) in
/-- Imported saturated pin. -/
abbrev grey (x : Pin) : Sb (X.send e).source.obj :=
  e.m.c.sub (X.notch x)

variable [T.Valid] [SecondCountableTopology T.K] [KnobAPI]

lemma step_prior (hp : Pole.Valid q p) :
    (X.step e hx).rel (X.prior p) (X.bright e hx p) :=
  (Scatter.pass e (X := X.wire hx) ((X.valid.knob hx).clear hp.nonneg.1 hp.fits.fst)).inf
    (X.step_ker e hx _)

lemma bright_clear (hp : Pole.Valid q p) : (X.send e).source.Clear (X.bright e hx p) :=
  Scatter.clear e (X.step_prior hx hp)

include hx
lemma pin_import {x : Pin} (ix : 0 ≤ x) (jx : x.Fits q) :
    (X.send e).source.Clear (e.m.g.sub (kPin q X.label X.w x)) := by
  exact Scatter.clear e (Scatter.pass e (X := X.wire hx) ((X.valid.knob hx).clear ix jx))

omit [KnobAPI] in
lemma escape_clear (f : Profile T.K) : (X.send e).source.Clear (X.escape e hx f) :=
  Scatter.clear e (X.step_ker e hx _)

lemma grey_sat {x : Pin} (ix : 0 ≤ x) (jx : x.Fits q) :
    X.grey e x =
      (X.send e).source.sat (e.m.g.sub (kPin q X.label X.w x)) :=
  Shade.map_sat _ ((X.valid.knob hx).clear ix jx).asRat

lemma white_inf (hp : Pole.Valid q p) :
    X.white e hx p = X.grey e p.1 ⊓ (X.send e).source.sat (X.escape e hx p.depth) := by
  rw [X.grey_sat hx hp.nonneg.1 hp.fits.fst]
  exact (X.pin_import hx hp.nonneg.1 hp.fits.fst).asRat.sat_inf
    (X.escape_clear hx p.depth).asRat

lemma bright_pin [MasterAPI] {x : Pin} (ix : 0 ≤ x) (jx : x.Fits q) :
    X.bright e hx (Pole.pin T.K x) = e.m.g.sub (kPin q X.label X.w x) := by
  have k := X.step_prior (e := e) hx ((Pole.valid_pin _).mpr ⟨jx, ix⟩)
  rw [X.prior_pin hx] at k
  exact (k.eq (Scatter.pass e (X := X.wire hx) ((X.valid.knob hx).clear ix jx))).mp rfl

lemma white_pin [MasterAPI] {x : Pin} (ix : 0 ≤ x) (jx : x.Fits q) :
    X.white e hx (Pole.pin T.K x) = X.grey e x := by
  rw [white, X.bright_pin hx ix jx, X.grey_sat hx ix jx]

lemma bright_anchor {a : Anchor T.K} (ia : 0 ≤ a) :
    X.bright e hx (Pole.anchor a) = X.escape e hx (Anchor.profile ia) := by
  simp [bright, (X.valid.knob hx).zero, ia]

omit hx [KnobAPI] [T.Valid] [SecondCountableTopology T.K] in
lemma send_blank {y : Pin} (iy : 0 ≤ y) :
    e.m.c.sub (X.blank y) = (X.send e).source.dark (coat d (Pole.pin T.K y)) := by
  rw [coat_pin]
  exact Shade.map_dark _ _ (negative_pin B iy)

omit hx [KnobAPI] [T.Valid] [SecondCountableTopology T.K] in
lemma send_sat {g : Profile q.G} (hr : X.source.Rational (X.label.kernel X.w g)) :
    e.m.c.sub (X.source.sat (X.label.kernel X.w g)) =
      (X.send e).source.sat ((X.send e).label.kernel X.w g) := by
  change _ = (X.send e).source.sat ((X.send e).label.kernel (X.send e).w g)
  rw [X.send_kernel e]
  exact Shade.map_sat _ hr

omit hx [KnobAPI] [T.Valid] [SecondCountableTopology T.K] in
lemma send_rational (g : Profile q.G) :
    (X.send e).source.Rational ((X.send e).label.kernel (X.send e).w g) ↔
      X.source.Rational (X.label.kernel X.w g) := by
  rw [X.send_kernel e, ← Bundle.d_ne_bot, ← Bundle.d_ne_bot]
  exact iff_of_eq (congrArg (· ≠ ⊥) (e.strong.d X.source _))

omit [KnobAPI] in
lemma reach [DeepDiagonalAPI] [d.Good]
    {a b : Profile T.K} {g : Profile q.G}
    (h : (Level.lie (T := T) q).CoversDiagonal (drop q a) g b)
    (hr : X.source.Rational (X.label.kernel X.w g)) :
    (X.send e).source.sat (X.escape e hx a) ≤
      (X.send e).source.sat ((X.send e).label.kernel (X.send e).w g) ⊔
        (X.send e).source.dark (d.negative false (by decide) b) := by
  have rat := (X.send_rational (e := e) g).mpr hr
  rw [← X.active_kernel e hx] at rat ⊢
  exact d.deep.through false _ X.valid h hx rat

/-- Reach jointly if the pin can reach in the native model and
the anchor covers the diagonal. -/
lemma through [DeepDiagonalAPI] [d.Good]
    (hp : Pole.Valid q p) (ir : 0 ≤ r) {g : Profile q.G}
    (h : (Level.lie (T := T) q).CoversDiagonal (drop q p.depth) g r.depth)
    (hr : X.source.Rational (X.label.kernel X.w g))
    (press : X.notch p.1 ≤ X.source.sat (X.label.kernel X.w g) ⊔ X.blank r.1) :
    X.white e hx p ≤
      (X.send e).source.sat ((X.send e).label.kernel (X.send e).w g) ⊔
        (X.send e).source.dark (coat d r) := by
  have through := e.m.c.sub_mono press
  rw [e.m.exactC.sub_sup, X.send_sat hr, X.send_blank d ir.1, coat_pin] at through
  rw [X.white_inf hx hp]
  exact (Shade.apart d (negative_pin B ir.1) r.depth).combine
    (shade_nonpos _ ir.1) ((d.lines _ _).negative_le _)
    (inf_le_left.trans through)
    (inf_le_right.trans (X.reach d hx h hr))

end Deck
end OAI.NumberTheory.Langlands.BlochKato.TP
