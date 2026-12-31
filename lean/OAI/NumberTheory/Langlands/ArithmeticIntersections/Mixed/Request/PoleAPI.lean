module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.ArithmeticGeometry.Langlands.TeichCp

/-!
# Finite poles for motion contacts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

open ArithmeticGeometry.Langlands

open Real
variable {p : ℕ} [Fact p.Prime] {F : GField}
variable (r : Request F) (ι : F →+* Cp p)

structure Poles (w : Tilt p (Cp p)) (e : ℕ) (L : ℝ) where
  n : ℕ
  pos : 0 < n
  pole : Fin n → Tilt p (Cp p)
  norm (i) : ‖pole i‖ = ‖w‖
  near (i) : ‖w - pole i‖ ≤ ‖w‖ ^ e
  contact (z) : ‖z‖ < 1 → ∀ (q : ℚ), (q : ℝ) ≤ L →
    (r.Close ι (cpTeich z) (cpTeich w) q ↔ ∏ i, dist z (pole i) ≤ pRad p q ^ n)

class PoleAPI : Prop where
  poles {p : ℕ} [Fact p.Prime] {F : GField} {r : Request F} {ι : F →+* Cp p}
    {w : Tilt p (Cp p)} {e : ℕ} (atLoc : r.At ι e) (hne : w ≠ 0) (h : ‖w‖ < 1) (L : ℝ) :
    Nonempty (r.Poles ι w e L)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
