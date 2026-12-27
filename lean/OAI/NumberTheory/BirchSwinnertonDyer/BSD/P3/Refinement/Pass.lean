module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.FrameEq

/-! Pass from thick to light. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement
open P2 Log Track

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

abbrev Chain :=
  ∀ n, Scalar (WideLayout _ Seam (ink_nn R p)) (.any _) (M.palettePlus n)

abbrev slice (X : Chain M) (n) :=
  (X n).rename (renameOrd (RefinedPole p) R.ref_nn) (renameOrd_admits _ _ _)

variable {σ : SeatMode p}

def forward {X : Chain M} (e : X = (clothAt M σ).level) (n) :
    (Cloth.ground M n).Eqv (slice M X n) :=
  e.symm ▸ (clothAt M σ).pass n

theorem forward_red {X : Chain M} (e : X = (clothAt M σ).level) {m n : ℕ} (h : m ≤ n) :
    ScalarCore.Eqv.Sent (R.red (pow_dvd_pow c.val h))
      (M.forward e n).toEqv (M.forward e m).toEqv := by
  subst X
  exact (clothAt M σ).pass_red h

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
