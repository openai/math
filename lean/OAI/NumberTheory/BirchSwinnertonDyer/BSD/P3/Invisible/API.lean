module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import Mathlib.Analysis.Fourier.AddCircleMulti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Recital

/-!
# Log determinant of Laurent-polynomial shifts
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory UnitAddTorus

variable {d : ℕ}

def LP.torus (p : LP d) (x : UnitAddTorus (Fin d)) : ℂ :=
  p.coeff.sum fun m c => (c : ℂ) * mFourier m x

def LP.haar (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

/-- Logarithmic Mahler measure. -/
def mahler (p : LP d) : ℝ := ∫ x, Real.log ‖LP.torus p x‖ ∂(LP.haar d)

theorem LP.integrable_log_norm (p : LP d) (hp : p ≠ 0) :
    Integrable (fun x => Real.log ‖LP.torus p x‖) (LP.haar d) ∧
    ∀ᵐ x ∂(LP.haar d), LP.torus p x ≠ 0 := by
  exact Arch.integrable_logVol hp

theorem mahler_near (a : ℕ) (ha : 2 ≤ a) :
    mahler ((a : LP 1) - (LP.X (0 : Fin 1) : LP 1)) = Real.log a := by
  exact Arch.rv_near a ha 0

theorem mahler_nat (d a : ℕ) (_ha : 0 < a) : mahler (a : LP d) = Real.log a := by
  exact Arch.rv_nat a

open _root_.CategoryTheory CategoryTheory BSD.P3.Vol

theorem Desk.det_formula {T : Probe} [T.Saturated] {W : Lat T}
    (D : Desk W.A d) (hd : D.Healthy) (p : LP d) (hp : p ≠ 0)
    (h : IsIso (W.actArchA (D.eval p)).coeHom) :
    logDet (W.actArchA (D.eval p)).coeHom.hom = W.arch.dim * mahler p := by
  exact Arch.finish D hd p hp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
