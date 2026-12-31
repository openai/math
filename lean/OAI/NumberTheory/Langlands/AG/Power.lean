module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic

/-! # Integer powers of Frobenius on perfect rings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
    [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]

variable (R) in
def pfrobPow (i : ℤ) : R →+* R := (pfrobEquiv R p ^ i).toRingHom

@[simp] lemma pfrobPow_zero : pfrobPow R p 0 = RingHom.id R := by
  rw [pfrobPow, zpow_zero]; rfl

@[simp] lemma pfrobPow_one : pfrobPow R p 1 = pfrob R p := by
  rw [pfrobPow, zpow_one]; rfl

lemma pfrobPow_add (i j : ℤ) :
    pfrobPow R p (i+j) = (pfrobPow R p i).comp (pfrobPow R p j) := by
  rw [pfrobPow, zpow_add]; rfl

lemma pfrobPow_succ (i : ℤ) (x : R) :
    pfrobPow R p (i+1) x = pfrob R p (pfrobPow R p i x) := by
  rw [add_comm, pfrobPow_add, pfrobPow_one]; rfl

lemma map_pfrobPow (i : ℤ) (f : R →+* S) (x : R) :
    f (pfrobPow R p i x) = pfrobPow S p i (f x) := by
  induction i using Int.induction_on with
  | zero => simp
  | succ _ ih => simp [pfrobPow_succ, pfrob_apply, ih]
  | pred _ ih =>
    apply show Function.Injective (pfrob S p) from (pfrobEquiv S p).injective
    rw [pfrob_apply, ← map_pow, ← pfrob_apply, ← pfrobPow_succ, ← pfrobPow_succ]
    simpa

end OAI.NumberTheory.Langlands.AG
