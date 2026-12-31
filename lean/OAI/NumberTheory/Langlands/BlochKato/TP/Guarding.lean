module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw

/-!
# Native guards from coherent inequalities

`LiftLaw` takes integral cutting inequalities (or the anchor
triangle criterion), with H¹ control on the overlap, to
cutting inequalities on seam wires with no additional priors.

In particular it does not require constructing the coherent
inequality in a model **with a second axis already present**.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve

variable {B : Base} {T : Tower B}

namespace Deck
variable {q : LieQuotient T.K} (X : Deck q)

/-- Shadow of a (nonnegative) pin. -/
def blank (p : Pin) : Sb X.source.obj :=
  X.source.shadow ((-pinLine B p).form +ᵥ X.source.form)

/-- Saturated pin kernel. -/
abbrev notch (p : Pin) : Sb X.source.obj :=
  X.source.sat (kPin q X.label X.w p)

end Deck

variable (T)
variable [B.Valid]

/-- Blanking an ink kernel. -/
structure BlankLaw : Prop where
  fiber {q : LieQuotient T.K} (X : Deck q) {p : Pin} :
    0 ≤ p → X.source.fiber (X.blank p) = ⊤
  fade {q : LieQuotient T.K} (X : Deck q) {p : Pin} :
    0 ≤ p → ∀ {f}, X.source.Rational (X.ker f) → ∀ v,
      afterimage v (X.ink f ⊓ X.blank p) = afterimage (v - Pin.width p) (X.ink f)

/-- Lift to no-priors guards. -/
structure LiftLaw : Prop where
  split {q : LieQuotient T.K} (X Y : Deck q)
      (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) {a b f : Profile T.K} {y : Pin}
      (ha : GentleAt q a) (hb : GentleAt q b) (hf : GentleAt q f)
      (iy : 0 ≤ y) (jy : y.Fits q)
      (coherent : X.ink f ⊓ X.blank y ≤ X.ink a ⊔ X.ink b)
      (faded : afterimage Y.w (X.ink (a ⊔ b)) = 0) :
    X.Z Y f 0 (Pole.pin T.K y) ≤ X.J Y a ⊔ X.J Y b
  pin {q : LieQuotient T.K} (X Y : Deck q)
      (hx : 0 ≤ X.w) {f : Profile T.K} {x y : Pin}
      (hf : GentleAt q f)
      (ix : 0 ≤ x) (jx : x.Fits q) (iy : 0 ≤ y) (jy : y.Fits q)
      (high : Pin.width y ≤ Y.w)
      (coherent : X.notch x ≤ X.ink f ⊔ X.blank y)
      (faded : afterimage (Y.w - Pin.width y) (X.ink f) = 0) :
    X.box Y (Pole.pin T.K x) 0 ≤ X.J Y f ⊔ X.box Y 0 (Pole.pin T.K y)

  plateau {q : LieQuotient T.K} (X Y : Deck q)
      (hx : 0 ≤ X.w) {f : Profile T.K} {x y : Pin}
      (hf : GentleAt q f)
      (ix : 0 ≤ x) (jx : x.Fits q) (iy : 0 ≤ y) (jy : y.Fits q)
      (high : Pin.width y ≤ Y.w)
      (coherent : X.ink f ≤ X.notch x ⊔ X.blank y) :
    X.J Y f ≤ X.box Y (Pole.pin T.K x) 0 ⊔ X.box Y 0 (Pole.pin T.K y)
  anchor {q : LieQuotient T.K} (X Y : Deck q)
      (hx : 0 ≤ X.w) {f : Profile T.K} {x y : Anchor T.K}
      (hf : GentleAt q f)
      (ix : 0 ≤ x) (jx : OnLevel q x) (iy : 0 ≤ y) (jy : OnLevel q y)
      (high : Anchor.width y ≤ Y.w)
      (covers : ∀ u z, 0 < f u → 0 < y z →
        f u + y z / TimeGroup.scale u ≤ x (u * z))
      (faded : afterimage (Y.w - Anchor.width y) (X.ink f) = 0) :
    X.box Y (Pole.anchor x) 0 ≤ X.J Y f ⊔ X.box Y 0 (Pole.anchor y)

end OAI.NumberTheory.Langlands.BlochKato.TP
