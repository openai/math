module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Camera
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Absorbing PNT for band mass
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Filter NumberTheory.Langlands.ArithmeticIntersections NumberTheory.Langlands.PNT

theorem BandKit.from_PNT [PrimeTheorem] : BandKit := by
  refine ⟨fun I => ?_⟩
  have h : Window I.lo I.hi I.offsets := ⟨I.lt.le, I.full, I.sub⟩
  let w (t : ℝ) := {x | x - t ∈ I.offsets}
  have t := PrimeTheorem.asymptotic.mass_window _ _ w h.translate
  rw [smul_eq_mul, mul_one] at t
  refine (t.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp, Size.mass, smul_eq_mul, mul_one]
  change ∑ p ∈ primes.window (w n), deltaPrime p = ∑ p ∈ I.win n, deltaPrime p
  have hw : BddAbove (w n) := (h.translate n).bddAbove
  congr 1
  ext p
  rw [primes.mem_window hw, I.mem_win]
  rfl

end OAI.ArithmeticGeometry.Langlands.Viaduct
