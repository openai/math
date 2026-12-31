module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Patch

/-!
# Packets ([V] D1.1)

Regular sequences are asymptotically smooth with polynomial bounds, for
each fixed derivative. On the torus we add the packet condition: Fourier
coefficients negligible outside a specified band, in power exponents.
On punctured space we just ask for this after localization on any annulus
(rescaling to a fixed torus).

These sequence-level (`ℋ`) conditions are well suited for working with
products and negligible errors. Packet condition strong enough to imply
derivative bounds commensurate with the band's upper exponent.
Targets are fixed; think finite-dimensional (as in packet estimates).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open Torus

variable (K : Scale) {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular on torus: smooth to each fixed order with polynomial bounds. -/
structure RegT (f : ℋ (X d → E)) : Prop where
  per : Ev (Per f)
  uc (x : ℋ (X d)) : UCAt ⊤ f x
  modt (w : List (Fin d)) (x : ℋ (X d)) : K.Modt (pds w f x)

/-- Packet on torus: regular, Japanese bracket in band `[a, b]` (power exponents)
modulo negligible coefficients. -/
structure BandT (a b : ℝ) (f : ℋ (X d → E)) : Prop where
  reg : K.RegT f
  tail (c : E →L[ℝ] ℂ) (k : ℋ (Z d)) :
    ¬ (K.Lo a (wt k) ∧ K.Bd b (wt k)) → K.Negl (fc (c ∘ f) k)

/-- Regularity on punctured space; no condition at zero, no echo condition. -/
def Reg (f : ℋ (X d → E)) : Prop := ∀ i : ℋ ℤ, K.RegT (DSS.loc DSS.χ i f)

/-- Band localization on punctured space; no condition at zero, no echo condition. -/
def Band (a b : ℝ) (f : ℋ (X d → E)) : Prop :=
  ∀ i : ℋ ℤ, K.BandT a b (DSS.loc DSS.χ i f)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
