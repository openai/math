module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cells

/-!
# Single-colour pulses

We take the open-band version for lower semicontinuity. The corresponding prior
pole is half-open, but the kernel is unchanged.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology MeasureTheory
open scoped Classical

namespace BSD.P2

namespace FreqBox

variable (B : FreqBox) (F : Level) (g : F.G)

lemma pulse_ae_eq : B.pulse F g =ᵐ[volume] (fun z => B.pole (.single F g) (.inr z)) := by
  filter_upwards [_root_.Filter.eventuallyEqSet_iff.mp (B.cell F g).interior_ae_eq] with z hz
  rw [pulse_apply, pole_single_inr]
  have he : z.t ∈ Ioo B.x B.y ∧ F.res z.g = g ↔ z.t ∈ B.band ∧ F.res z.g = g := by
    simpa only [TimeCell.interior_set] using! hz
  exact if_congr he rfl rfl

end FreqBox

namespace Tape
open H

variable {A : Arith} (T : Tape A)

lemma kernel_pulse [T.Base] (w) (B : FreqBox) (F : Level) (g : F.G) :
    T.kernel w (B.pulse F g) = T.cut w (B.pole (.single F g)) :=
  T.kernel_eq_cut w (B.pulse_nonneg F g) (B.pole_nonneg _) (B.isAnchor_pole _) (B.pulse_ae_eq F g)

lemma rational_kernel_pulse [T.Base] (w) (B : FreqBox) (F : Level) (g : F.G) :
    Rational (T.kernel w (B.pulse F g)) := by
  rw [T.kernel_pulse]
  exact T.rational_cut w (B.pole_nonneg _)

lemma cost_bound_pulse [Shifts A] [T.Good] {B : FreqBox} {w} (hw : B.μ ≤ w)
    (F : Level) (g : F.G) :
    -cutDeg (T.kernel w (B.pulse F g)) ≤
    (B.pulse F g).nu * (w + T.rates (some F) * B.h * B.len⁻¹) := by
  rw [T.kernel_pulse, FreqBox.nu_pulse]
  exact T.cost_bound B (.single F g) hw

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
