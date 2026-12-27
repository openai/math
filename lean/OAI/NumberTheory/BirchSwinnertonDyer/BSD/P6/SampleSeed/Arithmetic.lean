module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Clean

/-!
# High samples: arithmetic

* Support gives unramified local factors with the right value.
* Positivity and local vanishing for samples in the major range.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Common P4 _root_.CategoryTheory CategoryTheory

namespace P6.SampleSeed

lemma Supports.falls {Y} {S} (h : Supports Y S) (n : ℕ) :
    (Y.obj n).Falls (Y.δ n) S where
  small p v hv := by
    obtain ⟨hne,hv⟩ := not_or.mp (mt Finset.mem_insert.mpr hv)
    exact h.unram hv (Ne.symm hne) n
  seep _ _ hne hq := by rw [Coeff.seep_det, h.det hq hne.symm]

variable (Y : SampleSeed) (n : ℕ)

theorem clean (h : Y.major n) : (Y.obj n).Clean := by
  exact Y.cleanProof n h

end P6.SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
