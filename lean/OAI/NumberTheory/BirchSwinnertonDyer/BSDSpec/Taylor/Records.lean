module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.Unique
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.BridgeAI

/-!
# Records: the page for a Weierstrass equation
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

open BSD.Common Cubic

theorem records (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Records E (ec E).page where
  elliptic := inferInstance
  positive := (ec E).conductor_pos
  entire z := ((ec E).page_H_entire z).differentiableAt
  central := (ec E).page_H_ne
  reflection := (ec E).page_reflection
  matchesL s hs := by
    rw [EC.page_L, EC.entireL_eq_L _ hs, BSD.Comparator.Elliptic.LSeries_eq E hs]

theorem Records.page {E : WeierstrassCurve ℚ} {P : Page} (h : Records E P) :
    P = (@ec ℚ _ E h.elliptic).page := by
  let _ := h.elliptic
  exact h.unique (records E)

/-- Every analysis problem on pages reduces to elliptic curves. -/
theorem page_ec {P : Page} (h : P ∈ Pages) : ∃ E : EC ℚ, P = E.page :=
  h.elim fun _ k => ⟨_,k.page⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
