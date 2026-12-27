module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Counts
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Prescribed
import OAI.NumberTheory.BirchSwinnertonDyer.Moments
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Truncate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Separation
import OAI.NumberTheory.BirchSwinnertonDyer.Row

/-!
# Putting the page results together
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

open BSD.Common Cubic

private theorem archive : Page.Archive where
  page h := by obtain ⟨E,rfl⟩ := page_ec h; exact ⟨_,rfl⟩

theorem assembly [EC.HalfPlane]
    (h : ∀ E : EC ℚ, E.analyticRank = E.rank ∧ E.leadingCoeff = E.B) : Result where
  records E _ := ⟨_,records E,fun _ k => k.page⟩
  arithmetic E P k := by
    let _ := k.elliptic
    rw [k.page]
    refine arithmetic_data (h _) ?_ (additive E ⟨2,Nat.prime_two⟩)
    intro m W w
    rw [trace_poly E m W w]
    exact (ec E).page_bounds
  same_page _ _ _ _ := same_page
  taylor _ := archive.series
  separation _ h := archive.separation h (competitor h)
  finite := archive.finite
  moments _ h _ := by obtain ⟨E,rfl⟩ := page_ec h; exact E.page_moments
  row _ h := by obtain ⟨E,rfl⟩ := page_ec h; exact E.page_row
  prescribed _ _ := Records.prescribed

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
