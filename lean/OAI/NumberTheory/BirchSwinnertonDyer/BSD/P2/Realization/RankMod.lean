module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous

/-!
## Finite support: rank closure

This is automatic from the lattice operations, by entropy completeness.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.SharedCat
open scoped ERankMetric ENNReal

namespace BSD.P2.Realization

open P3.Support

variable (R : Realization) (m : ℕ) [NeZero m]

private theorem elen_Wmod : elen (R.Wmod m) ≠ ∞ := by
  change (R.Wmod m).entropy ≠ ∞
  rw [entropy_Wmod]
  exact ENNReal.ofReal_ne_top

theorem relations_closed (S : Set ℝ) (I : Type) [Finite I] :
    IsClosed {x : Subobject (Power (R.Wmod m) I) | (R.relations m S).Good x} :=
  (R.relations m S).isClosed_good (R.elen_Wmod m) _

theorem paletteMod_closed (S : Set ℝ) :
    IsClosed (R.paletteMod m S : Set (End (R.Wmod m))) :=
  (R.relations m S).isClosed_maps (R.elen_Wmod m)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
