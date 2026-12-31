module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSenseDisc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs

/-!
# Reduced variation of printing

Specification for early aims. Symbols in print coordinates, stencil
parameter `h=1`. LF variation at zero (`printVar`): on physical
rows (`dPhys`), on constraint rows (`dCon`). For `red` subtract
the reset acting on the *target* physical symbol (identity or zero).
The sharp estimate is for `red`, on Core, where the nominal symbol
indeed has the calibrated physical rows. On triples `red` detects
differences of discrepancies for calibrating the geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Packet ER
open Ep (K RefTime printVar linLowLF)
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Loss in growth of reduced variation from SZ growth. -/
@[price_unfold] def Tint.loss : Tint → ℝ
  | .Q => 0.001 * Ep.q
  | _ => 0.002

namespace Aim

section
variable [Cur]

def dPhys (a : Aim) (i : ℤ) (l : LF) (z : PS.Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  printVar l (fun L => a.phys (L, 0) i z)

def dCon (a : Aim) (i : ℤ) (l : LF) (z : PS.Z3) : Matrix (Fin 4) (Fin 2) ℂ :=
  printVar l (fun L => a.con (L, 0) i z)

/-- Reduced variation symbol. -/
def red (a : Aim) (c : Tint) (i : ℤ) (l : LF) (z : PS.Z3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  a.dPhys i l z - (if a.trip then 0 else Ep.reset c.r i l 1 (slice z))

end

/-- Guarantees on the response of an early screen. -/
structure Response (a : ℋ Aim) (c : Tint) : Prop where
  sym (i : ℋ ℤ) {l : ℋ LF} (hl : Ep.PrintDir l) {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.ASym c.cap 70 (a.red c i l) z
  radial (i : ℋ ℤ) {l : ℋ LF} (hl : Ep.PrintDir l) (z : ℋ PS.Z3)
      (hz : ∀ t : ℋ ℝ, K.PlotDom .laur t → Zone a c (z.1, t • z.2)) :
    K.Plot .laur (fun t => a.red c i l (z.1, t • z.2))
  add (i : ℋ ℤ) {l l' : ℋ LF} (hl : Ep.PrintDir l) (hl' : Ep.PrintDir l')
      {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Negl (a.red c i (l + l') z - (a.red c i l z + a.red c i l' z))
  smul (i : ℋ ℤ) {l : ℋ LF} (hl : Ep.PrintDir l) {t : ℋ ℝ} (ht : K.Bd 0 t)
      {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Negl (a.red c i (t • l) z - t • a.red c i l z)
  sync {τ : RefTime} {l l' : ℋ LF} (hl : Ep.PrintDir l) (hl' : Ep.PrintDir l')
      (he : τ.Agrees Ep.lfView l l') {i : ℋ ℤ} (hi : τ.has (Ep.mark i))
      {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Negl (a.red c i l z - a.red c (i + τ.epochs) l' z)

  constraint (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.ASym c.cap (-0.065 * Ep.b) (a.dCon i (linLowLF h)) z
  sharp (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h))
      {z : ℋ PS.Z3} (hz : Core a c z) :
    K.ASym c.cap (e + c.loss) (a.red c i (linLowLF h)) z
  triple (trip : Ev (a.trip = true))
      (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h))
      {d : ℝ} (hd : e - 0.02 * Ep.q ≤ d) :
    K.Bd d ((a.red c i (linLowLF h) (a.z, a.ξ)).col 0) →
      K.Bd d (a.disc i (linLowLF h) 0 - a.disc i (linLowLF h) 1)

end Aim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
