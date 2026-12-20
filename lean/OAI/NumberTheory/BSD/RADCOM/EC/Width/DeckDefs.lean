module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Shift

/-!
# Deck definitions

We make deck translation independent of a supplied denominator n,
using the order of t. The deck API applies whenever a suitable n
is supplied. See `Deck`.

For infinite axes take t killed by n on all axes. This does not
cause a problem if one wants to translate on an object with
finitely many active axes; use zero/ignored shifts on the others.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]

/-- Deck translation on the unary theta power of degree d. Use
with positive n killing t, where n² divides d. Orientation:
the section value at x+t becomes the value at x (up to unit). -/
def thetaDeck (d : ℕ) (t : pt A ⟶ E.X A) :
    (E.X A).Fn →ₗ[A] (E.X A).Fn :=
  let n := addOrderOf t
  (d • E.theta A).shift
    (((d / n ^ 2) • E.theta A).pull (n • 𝟙 _)) t

variable {ι : Type} (I : OptI A) (c : ι → Color)

/-- Deck translation for width W. Use with positive n killing t
such that W = n²•V for V standard. -/
def deck (W : HMat ι) (t : pt A ⟶ E.powX A c) :
    (E.powX A c).Fn →ₗ[A] (E.powX A c).Fn :=
  let n := addOrderOf t
  (E.width I c W).shift
    ((E.width I c (((n : ℝ)^2)⁻¹ • W)).pull (n • 𝟙 _)) t

end OAI.NumberTheory.BSD.RADCOM.Curve
