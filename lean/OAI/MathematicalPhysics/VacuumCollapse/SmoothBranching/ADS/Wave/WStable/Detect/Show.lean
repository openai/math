module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# Instantaneous measurement

Hypotheses at block scale, for the ADS argument.

`o t ν` is the instantaneous observation at time `t`, direction
`ν`, unit energy. Average it in longitude (`circle`),
and zoom in on the equatorial belt.

In `Shows.limit`, `P` identifies well-conditioned dual measurement
coordinates with original dual coordinates. `C` is the limit scaled
backward generator on these dual vectors. In the same coordinates
the azimuthal reading tends to the vector of transitions with
coefficient matrix `Q`. Last hypothesis: stacked full column rank.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open WGeo ZoomCalc Matrix

variable {n : ℕ}

def circle [Zoom] (o : K → KS2 → Fin n → K) (t z : K) : Fin n → K :=
  (2*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, o t (KS2.longitude φ z)

variable [Request] [Design]

def beltK [Zoom] : K := mon (1 - a₀)

variable [Book] [Block]

structure Shows (o : K → KS2 → Fin n → K)
    (A : Matrix (Fin n) (Fin n) K) : Prop where
  bounded (t ν) : Price (-(c 60 : ℝ)) (o t ν)
  close (t) (ν ν' : KS2) :
    Price (0.01 * (s 600 : ℝ)) (ν.val - ν'.val) → Price (c 72) (o t ν - o t ν')
  still (t y) : Limited y →
    Price (c 72) (circle o t (beltK*y) - circle o 0 (beltK*y))
  limit : ∃ (P J : Matrix (Fin n) (Fin n) K)
      (C : Matrix (Fin n) (Fin n) ℝ)
      (Q : Matrix Chamber (Fin n) ℝ),
    P * J = 1 ∧ J * P = 1 ∧
    Price (-(c 60 : ℝ)) P ∧ Price (-(c 60 : ℝ)) J ∧
    Shadows ((-beltK) • (J * Aᵀ * P)) C ∧
    C.det ≠ 0 ∧
    (∀ y y', Shadows y y' →
      Shadows (Pᵀ *ᵥ circle o 0 (beltK*y)) (Qᵀ *ᵥ (fun i => erf (y' / book.width i)))) ∧
    ∀ x, Q *ᵥ x = 0 → Q *ᵥ (C *ᵥ x) = 0 → x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect
