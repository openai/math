module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide

/-!
# Operators for tidal probing: structural laws

Reflecting proof, ADS `iprice`.

These are the operators of the *flat cell model*. For packet states
they are related, very accurately, to the actual quadratic tidal and
spin readouts. This part of the API concerns just their algebra and
regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix
open scoped Matrix

namespace Tide

variable [Zoom]

/-- A row away from zero impact parameter. -/
structure Impact (p : ℝ) (s : RayRow) : Prop extends RowGood p s where
  far (φ : K) : Low 0 (s.G φ / s.F 0)

/-- Regularity and support regime for the coarser laws. -/
structure Test (p : ℝ) (χ : Signal) : Prop where
  cut {t} : χ t ≠ 0 → Price 0 t
  reg : RegularZ p χ Set.univ

def rot (q : KS3) (χ : Signal) : Signal :=
  fun t => Spectrum.observe q.rotate.transpose (χ t)

def dTilt (a : Fin 3 → K) (χ : Signal) : Signal :=
  fun t => difZ (fun Q => Spectrum.observe Q (χ t)) 1 (Lab.skewAxle a)

def grad (χ : Signal) : Signal :=
  fun t => difZ χ t 1

end Tide

open Tide

/-- Laws for arbitrary fields, and at positive bandwidth on packets. -/
class TideDetail [Tide] : Prop where
  op_add [Zoom] χ x y : op χ (x + y) = op χ x + op χ y
  op_smul [Zoom] (c : KC) χ x : op χ (c • x) = c • op χ x
  add_op [Zoom] χ κ x : op (χ + κ) x = op χ x + op κ x
  smul_op [Zoom] (c : K) χ x : op (c • χ) x = c • op χ x

  op_adjoint [Zoom] {p : ℝ} {χ x y} : 0 < p → Test p χ → RadBand p x → RadBand p y →
    kip2 x (op χ y) = kip2 (op χ x) y
  op_price [Zoom] {p a b : ℝ} {χ x} : 0 < p → Test p χ → RadBand p x →
    Price a χ → Price b x → Price (a + b - 10^10 * p) (op χ x)
  op_flip [Zoom] {p : ℝ} {χ x} : 0 < p → Test p χ → RadBand p x →
    op χ (rflip x) = rflip (op χ x)
  op_spin [Zoom] {p : ℝ} {χ x} (q : KS3) : 0 < p → Test p χ → RadBand p x →
    op (rot q χ) (rspin q x) = rspin q (op χ x)
  op_shift [Zoom] {p : ℝ} {χ x t} : 0 < p → Test p χ → RadBand p x → Price 0 t →
    op (fun u => χ (u - t)) (rshift t x) = rshift t (op χ x)
  op_tube [Zoom] {p : ℝ} {χ x s} : 0 < p → Test p χ → Impact p s →
    Tube p s x → Tube p s (op χ x)

  op_lifts [Zoom] {A R : Type} [Reps A R] {S : Set A}
    {p a b : ℝ} {χ : A → Signal} {x : A → Rad} :
    0 < p →
    (∀ i ∈ S, Test p (χ i)) → (∀ i ∈ S, RadBand p (x i)) →
    (∀ i ∈ S, Price a (χ i)) → (∀ i ∈ S, Price b (x i)) →
    LiftsOn (Function.uncurry χ) (S ×ˢ Set.univ) →
    LiftsOn (Function.uncurry x) (S ×ˢ Set.univ) →
    LiftsOn (fun z => op (χ z.1) (x z.1) z.2) (S ×ˢ Set.univ)

  spin_add [Zoom] u x y : Tide.spin u (x + y) = Tide.spin u x + Tide.spin u y
  spin_smul [Zoom] (c : KC) u x : Tide.spin u (c • x) = c • Tide.spin u x
  add_spin [Zoom] u κ x : Tide.spin (u + κ) x = Tide.spin u x + Tide.spin κ x
  smul_spin [Zoom] (c : K) u x : Tide.spin (c • u) x = c • Tide.spin u x

  spin_adjoint [Zoom] {p : ℝ} {u x y} : 0 < p → RadBand p x → RadBand p y →
    kip2 x (Tide.spin u y) = kip2 (Tide.spin u x) y
  spin_price [Zoom] {p a b : ℝ} {u x} : 0 < p → RadBand p x →
    Price a u → Price b x → Price (a + b - 10^10 * p) (Tide.spin u x)
  spin_flip [Zoom] {p : ℝ} {u x} : 0 < p → RadBand p x →
    Tide.spin u (rflip x) = rflip (Tide.spin u x)
  spin_spin [Zoom] {p : ℝ} {u x} (q : KS3) : 0 < p → RadBand p x →
    Tide.spin (q.rotate *ᵥ u) (rspin q x) = rspin q (Tide.spin u x)
  spin_shift [Zoom] {p : ℝ} {u x t} : 0 < p → RadBand p x → Price 0 t →
    Tide.spin u (rshift t x) = rshift t (Tide.spin u x)
  spin_tube [Zoom] {p : ℝ} {u x s} : 0 < p → Impact p s →
    Tube p s x → Tube p s (Tide.spin u x)

  spin_lifts [Zoom] {A R : Type} [Reps A R] {S : Set A}
    {p a b : ℝ} {u : A → Fin 3 → K} {x : A → Rad} :
    0 < p →
    (∀ i ∈ S, RadBand p (x i)) →
    (∀ i ∈ S, Price a (u i)) → (∀ i ∈ S, Price b (x i)) →
    LiftsOn u S →
    LiftsOn (Function.uncurry x) (S ×ˢ Set.univ) →
    LiftsOn (fun z => Tide.spin (u z.1) (x z.1) z.2) (S ×ˢ Set.univ)

  ward_time [Zoom] {p : ℝ} {χ x} : 0 < p → Test p χ → RadBand p x →
    (kip2 x (op (Tide.grad χ) x)).re =
      2 * (kip2 (op χ x) (KC.I • mADens 1 x)).re

  ward_tilt [Zoom] {p : ℝ} {χ x} (a : Fin 3 → K) :
    0 < p → Test p χ → RadBand p x →
    (kip2 x (op (dTilt a χ) x)).re =
      2 * (kip2 (op χ x) (-KC.I • rang a x)).re

  op_band [Zoom] {p : ℝ} {χ x} :
    0 < p → Test p χ → RadBand p x → RadBand p (op χ x)

  spin_band [Zoom] {p : ℝ} {u x} :
    0 < p → RadBand p x → RadBand p (Tide.spin u x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
