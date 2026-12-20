module

public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.First.GaloisEnv
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

/-!
# The packet fields

We use a tower containing dyadic torsion grids, a fixed positive-height point,
and a square root of -1. Its fields are unramified at all of a fixed cofinite
set of good primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

def NF.imagElt : KB := Classical.epsilon fun x => x^2 = -1

/-- The Gaussian field. -/
def NF.imag : NF := (NF.adjoin (Set.finite_singleton NF.imagElt)).galoisEnv

instance : IsGalois ℚ NF.imag := inferInstanceAs (IsGalois ℚ (NF.adjoin _).galoisEnv)

namespace Curve
variable (E : Curve)

/-- At zero just the Gaussian field to permit absolute cost bounds. -/
def packetField (k : ℕ) : NF :=
  if k = 0 then NF.imag else (NF.imag ⊔ E.seedField ⊔ E.dyadicField k).galoisEnv

def PGood (p : Nat.Primes) : Prop :=
  E.Good p ∧ ∀ k : ℕ, OAI.NumberTheory.RankCircuits.Unram (E.packetField k) p

theorem packetField_zero : E.packetField 0 = NF.imag := ite_eq_left rfl

theorem packetField_of_pos {k} (h : 0 < k) :
    E.packetField k = (NF.imag ⊔ E.seedField ⊔ E.dyadicField k).galoisEnv :=
  ite_eq_right h.ne'

theorem imag_le_packetField (k) : NF.imag ≤ E.packetField k := by
  by_cases hk : k = 0
  · exact le_of_eq (hk ▸ E.packetField_zero.symm)
  rw [E.packetField_of_pos (Nat.pos_of_ne_zero hk)]
  exact (le_sup_left.trans le_sup_left).trans (NF.le_galoisEnv _)

theorem seedField_le_packetField {k} (h : 0 < k) : E.seedField ≤ E.packetField k := by
  rw [E.packetField_of_pos h]
  exact (le_sup_right.trans le_sup_left).trans (NF.le_galoisEnv _)

theorem seed_packetField {k} (h : 0 < k) : E.seed ∈ E.rational (E.packetField k) :=
  E.seedField_le.mp (E.seedField_le_packetField h)

theorem dyadicField_le_packetField (k) : E.dyadicField k ≤ E.packetField k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · apply E.dyadicField_le.mpr
    intro P h
    simp [E.mem_grid] at h
    exact h ▸ (E.rational _).zero_mem
  rw [E.packetField_of_pos h]
  exact le_sup_right.trans (NF.le_galoisEnv _)

theorem packetField_mono : Monotone E.packetField := by
  intro k l h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [E.packetField_zero]
    exact E.imag_le_packetField l
  rw [E.packetField_of_pos hk, E.packetField_of_pos (hk.trans_le h)]
  exact NF.galoisEnv_mono (sup_le_sup_left (E.dyadicField_mono h) _)

theorem rational_packetField_mono : Monotone (fun k => E.rational (E.packetField k)) :=
  fun _ _ h => E.rational_mono (E.packetField_mono h)

theorem grid_le_packetField (k) : E.grid (2^k) ≤ E.rational (E.packetField k) :=
  E.dyadicField_le.mp (E.dyadicField_le_packetField k)

instance packetField_galois (k) : IsGalois ℚ (E.packetField k) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [E.packetField_zero]; infer_instance
  rw [E.packetField_of_pos h]; infer_instance

open Filter

/-- Inputs about all packet fields deferred from their definitions.
To be discharged once. -/
class PacketFields : Prop where
  cof (E : Curve) : ∀ᶠ p in cofinite, E.PGood p
  degree (E : Curve) (k : ℕ) : Module.finrank ℚ (E.packetField k) ≤ 2^(4*k+2)

theorem eventually_pgood [PacketFields] : ∀ᶠ p in cofinite, E.PGood p :=
  PacketFields.cof E

end Curve
end OAI.NumberTheory.BSD.RADCOM
