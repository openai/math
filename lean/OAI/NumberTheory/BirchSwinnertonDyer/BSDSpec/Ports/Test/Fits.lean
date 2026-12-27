module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

/-- When one has a literal restriction arrow for `a ≤ b`, going between
logs of cutoffs `r`, `s`. For fixed `r`, all sufficiently large `s` work
(the positive locus of the window is bounded and so are its values). -/
def Test.Fits (a b : Test) (r s : ℝ) : Prop :=
  (a.root = b.root → r ≤ s) ∧
  (a.root ≠ b.root → ∀ t, 0 < b.wind a.root t →
    Real.exp t * b.wind a.root t ≤ Real.exp s ∧ r + t ≤ s)

theorem Test.fits_self (a : Test) {r s : ℝ} (h : r ≤ s) : a.Fits a r s :=
  ⟨fun _ => h, fun h' => (h' rfl).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
