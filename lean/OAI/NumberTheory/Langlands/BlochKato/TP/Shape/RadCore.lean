module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Slide
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Fill

/-!
# Shapes and pulses: core algebraic API

Imports the regular shapes, operations and pulse definitions (pre-entropy).
RAD §15491ff.
This file: a few pulse convenience lemmas for rate changes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}
variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {X : Shape B S} (G : Type*) [AddCommGroup G]

theorem Regular.change_pulse
    {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
    [IsOrderedAddMonoid T] [PosSMulMono ℝ T]
    (h : X.Regular) {f : T → S} (hf : Rate f) (a : U) (t : T) :
    (X.change f).pulse G a t = X.pulse G a (f t⁺) :=
  pulse_eq (h.change_cone hf ..)

theorem Regular.pay_pulse (h : X.Regular) {f : S → U} (hf : Rate f) (a : U) (s : S) :
    (X.pay f).pulse G a s = X.pulse G (a - f s⁺) s :=
  pulse_eq (h.pay_cone hf ..)

theorem unary_pulse (h : B.Closed) {a : U} (ha : 0 ≤ a) (b : U) (s : ℝ) :
    (unary B a).pulse G b s = B.pulse G (b - s⁺ • a) := by
  refine pulse_eq ?_
  rw [unary_cone h ha, cone, flat_family]

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
