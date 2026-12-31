module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant

/-!
# Global parameter choices for calibration

We can fix convenient very widely
separated scales in the ultrapower (`Ultra.giant`). Recall that level zero is
the ordinary notion of standard. Roughly:

* `W`, `M` come after downstream regularity requests;
* `α` after these geometric orders;
* the Cc2.1 "base" parameters after `α`;
* `A` after the base;
* `B` after even various computation parameters depending on `A`;
* `S` after all these;
* `YY`: level at which the generic station is standard;
* `TicketLvl`: level at which even the numerical advice is standard;
* year tending to infinity (nonstandard even at `TicketLvl`).

See manuscript Za2.2, Hc1.2, Cc2, Ct2, Vb1.2, Vl1.1.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param

set_option autoImplicit false
noncomputable section

open Ultra

def ReaderLvl : ℕ := 1400
def YY : ℕ := 9000
def TicketLvl : ℕ := 10000

@[upar_def] def W : Hy ℕ := giant 10
@[upar_def] def M : Hy ℕ := giant 20
@[upar_def] def G : Hy ℕ := giant 100

@[upar_def] def invHalf : Hy ℕ := 75 * giant 1000 + 37

/-- Its reciprocal is a nonintegral half-integer. The precise formula will
allow convenient choices of mask parameters. -/
@[upar_def] def α : Hy ℝ := ((invHalf : ℝ) + 0.5)⁻¹

/-- Large constant for bridges (not a cosmological constant). -/
@[upar_def] def Λ : Hy ℝ := giant 1120

/-! ### Cc2.1 (with Vb1.2 modification)

In increasing order (earlier entries infinitesimally smaller):

`q0 ρ ι Λ⁻¹ e eB σ0 σpin σW σI σR σS σT eR β δ`

Here σF is between .74δ and .76δ; σE between 1.29δ and 1.31δ.
Also σPitch := σT/2.
-/

@[upar_def] def bStar : ℝ := 1 / 10 ^ 12
@[upar_def] def b : ℝ := 1 / 10 ^ 16
@[upar_def] def b0 : ℝ := 1 / 10 ^ 22

-- Infinitesimal margin rather than the fixed 10⁻²⁶.

@[upar_def] def eta : Hy ℝ := (giant 999 : ℝ)⁻¹

@[upar_def] def δ : Hy ℝ := α / 5
@[upar_def] def β : Hy ℝ := (giant 1010 : ℝ)⁻¹
@[upar_def] def eR : Hy ℝ := (giant 1020 : ℝ)⁻¹
@[upar_def] def σT : Hy ℝ := (giant 1030 : ℝ)⁻¹
@[upar_def] def mS : Hy ℕ := giant 1040
@[upar_def] def mR : Hy ℕ := giant 1050
@[upar_def] def mI : Hy ℕ := giant 1060
@[upar_def] def mW : Hy ℕ := giant 1070
@[upar_def] def σpin : Hy ℝ := (giant 1080 : ℝ)⁻¹
@[upar_def] def σ0 : Hy ℝ := (giant 1090 : ℝ)⁻¹
@[upar_def] def eB : Hy ℝ := (giant 1100 : ℝ)⁻¹
@[upar_def] def e : Hy ℝ := (giant 1110 : ℝ)⁻¹

-- Λ as above.

@[upar_def] def D : Hy ℕ := 2 * giant 1130
@[upar_def] def ι : Hy ℝ := (D : ℝ)⁻¹
@[upar_def] def ρ : Hy ℝ := (giant 1140 : ℝ)⁻¹
@[upar_def] def q0 : Hy ℝ := (giant 1150 : ℝ)⁻¹

@[upar_def] def σPitch : Hy ℝ := σT / 2

@[upar_def] def mF : Hy ℕ := 125 * (2 * giant 1000 + 1)
@[upar_def] def mE : Hy ℕ := 72 * (2 * giant 1000 + 1)

@[upar_def] def σW : Hy ℝ := (1 - 2 * ι) / (2 * (mW : ℝ))
@[upar_def] def σI : Hy ℝ := (1 - 2 * ι) / (2 * (mI : ℝ))
@[upar_def] def σR : Hy ℝ := (1 - 2 * ι) / (2 * (mR : ℝ))
@[upar_def] def σS : Hy ℝ := (1 - 2 * ι) / (2 * (mS : ℝ))
@[upar_def] def σF : Hy ℝ := (1 - 2 * ι) / (2 * (mF : ℝ))
@[upar_def] def σE : Hy ℝ := (1 - 2 * ι) / (2 * (mE : ℝ))

/-! ### Beyond base -/

@[upar_def] def A : Hy ℕ := giant 1200

-- Cg2.1 stack count and fraction

@[upar_def] def m : Hy ℕ := giant 1280
@[upar_def] def w : Hy ℝ := (1 - δ) / ((m : ℝ) - 1 / 3)

@[upar_def] def B : Hy ℕ := giant 1500
@[upar_def] def J : Hy ℕ := giant 1800

/-- Large odd number controlling regularity. The planning value of the
exponent in the CPU construction (S of Cc2) is `Splan`. -/
@[upar_def] def S : Hy ℕ := giant 2000 + 1

@[upar_def] def Splan : Hy ℝ := (S : ℝ) - 0.2

/-! ### Voltage choices of Cc3.2 -/

@[upar_def] def a : Hy ℝ := 0.244 * Splan
@[upar_def] def aW : Hy ℝ := ((1 - σE) * Splan - 200) / 4
@[upar_def] def aG : Hy ℝ := 4 * a + 2 - 2 * ι

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param
