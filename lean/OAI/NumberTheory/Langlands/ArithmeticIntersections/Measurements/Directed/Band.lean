module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ArithKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Arith

public theorem bandAPI (R : Arith) [Compatible R] : BandAPI R where
  fits_mono h e := ⟨h.1.trans e, h.2.widen (neg_le_neg e) e⟩
  fits_zero := ⟨le_rfl, by rw [neg_zero]; exact (Bundle.Neutral.zero R).slopesIn⟩
  fits_bip h h' := ⟨h.1, h.2.bip h'.2⟩
  fits_unit := ⟨le_rfl, by rw [neg_zero]; exact NeutralTensor.unit.slopesIn⟩
  fits_tensor h h' :=
    ⟨add_nonneg h.1 h'.1, by rw [neg_add]; exact h.2.tensor h'.2⟩
  bounded A := by
    refine ⟨fun ⟨_, h⟩ ↦ h.2.boundedSlopes, ?_⟩
    rintro ⟨l, u, h⟩
    exact ⟨max 0 (max (-l) u), le_max_left _ _, h.widen
      (neg_le.mp ((le_max_left ..).trans (le_max_right ..)))
      ((le_max_right ..).trans (le_max_right ..))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
