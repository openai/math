module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- Add a spectator on the right, but before a tail B. -/
def cyl {C : Sheet} [C.Tensor] [C.Rectangle] (B P Q : C.Ob) (x : C.Cut) : C.Cut :=
  (Q.swap P * B.id).map (Q.full * x)

variable {W : Coh}

/-- Slope law on a generic interval at rational endpoints. -/
def cellLaw (P : W.C.Ob) (x y : W.G.Cut) : SLaw := ((W.D P).interval x y).slope

abbrev gen (P : W.C.Ob) : W.G.Ob := W.η.ob P

abbrev gcyl (B P Q : W.C.Ob) : W.G.Cut → W.G.Cut := cyl (gen B) (gen P) (gen Q)

def rect (B P Q : W.C.Ob) (x y : W.G.Cut) : W.G.Cut :=
  gcyl B P Q x ⊓ (gen P).full * y

/-- Candidate predicate on rational cuts. -/
structure Retention (B : W.C.Ob) where
  Keep : W.C.Ob → W.G.Cut → Prop

namespace Retention

variable {B : W.C.Ob} (R : Retention B)

/-- Requirements for building the shared-factor extension. -/
structure Good : Prop where
  anchor : W.Bundle B
  slope : W.slope B = 1
  bundle {P x} : R.Keep P x → W.Bundle P
  reg {P x} : R.Keep P x → W.Reg (P*B) x
  old {P x} : W.Reg P x → R.Keep P (x * (gen B).full)
  inf {P x y} : R.Keep P x → R.Keep P y → R.Keep P (x ⊓ y)
  sup {P x y} : R.Keep P x → R.Keep P y → R.Keep P (x ⊔ y)
  left {P Q x} : W.Bundle P → R.Keep Q x → R.Keep (P*Q) ((gen P).full * x)
  map {P Q g x} : W.Integral P Q g → R.Keep P x → R.Keep Q ((g * (gen B).id).map x)
  closed {P} : W.Bundle P →
    IsClosed {z : W.G.Cut × ℝ | R.Keep P z.1 ∧ z.2 ≤ W.deg (P*B) z.1}
  opt {P x y} : R.Keep P x → R.Keep P y → x ≤ y → ∀ t,
    ∃ z : Set.Icc x y, R.Keep P z ∧ ((W.D (P*B)).interval x y).Opt t z
  grid {P Q x x' y y'} :
    R.Keep P x → R.Keep P x' → x ≤ x' → R.Keep Q y → R.Keep Q y' → y ≤ y' →
    cellLaw (P*Q*B) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') =
      cellLaw (P*B) x x' * cellLaw (Q*B) y y'

/-- Returning cuts on one symbol. -/
structure Back (P : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  reg {x} : R.Keep P x → W.Reg P (f x)
  deg {x} : R.Keep P x → W.deg P (f x) = W.deg (P*B) x
  length {x} : R.Keep P x → len (f x) = len x
  sup {x y} : R.Keep P x → R.Keep P y → f (x ⊔ y) = f x ⊔ f y
  inf {x y} : R.Keep P x → R.Keep P y → f (x ⊓ y) = f x ⊓ f y

def Returns : Prop :=
  ∀ ⦃P Q⦄, W.Bundle P → W.Bundle Q →
    ∀ {I : Type} (old : I → W.G.Cut), (∀ i, W.Reg (P*Q) (old i)) →
      ∃ f g, R.Back P f ∧ R.Back (P*Q) g ∧
        (∀ i, g (old i * (gen B).full) = old i) ∧
        (∀ x, R.Keep P x → g (gcyl B P Q x) = f x * (gen Q).full) ∧
        (P = Q → ∀ x, R.Keep P x → g ((gen P).full * x) = (gen P).full * f x)

end Retention

/-- Return property needed for splitting and descent. -/
def ReturnsRetained (W : Coh) : Prop :=
  ∀ {B : W.C.Ob} (R : Retention B), R.Good → R.Returns

end OAI.NumberTheory.BSD.RADCOM.Split
