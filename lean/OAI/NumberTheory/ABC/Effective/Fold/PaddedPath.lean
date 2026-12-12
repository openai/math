module

public import OAI.NumberTheory.ABC.Effective.Fold.Encoding
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# From a folded path to a transport on the pad

Match each block of pads to its right translate by a small mask.
A repair modulo `ℓ^s` connects this translate to the encoded list.
Centrality lets us use the same match at the other end of the path,
after repairing the small translation for `ℓ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

/-- Connector budgets. -/
def connectorCost (p : Params) : p.Label → ℝ :=
  labelCost 0 (p.q * p.X ^ 200)

/-- Each connector combines the leakage from a match and an amendment. -/
def connectorLeak (p : Params) : ℝ :=
  1 / p.X ^ 50 + 1 / p.X ^ 50

private theorem Pad.start {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    FamilyTrip P Subtype.val (fun _ => b.mask) (fun i => b.enc i x)
      (connectorCost p) (connectorLeak p) := by
  rw [← zero_add (connectorCost p)]
  have hx' : FitsLabel (p := p) (fun _ => x) := fun _ => ⟨hx, rfl⟩
  exact (FamilyTrip.of_match P (b.match_small hx) (fun _ => id)).trans (b.to_enc hx')

variable (y : p.Label → ℤ)

private theorem Pad.stop {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (h : FitsLabel (fun i => central p.s (y i) * x)) :
    FamilyTrip P Subtype.val (fun i => b.enc i (central p.s (y none) * x))
      (fun i j => central p.s (y i) * b.mask j) (connectorCost p) (connectorLeak p) := by
  rw [← add_zero (connectorCost p)]
  refine (b.of_enc h).trans (l' := 1 / p.X ^ 50) ?_
  -- Uses centrality to match.
  have comm (i) (u : G p.s ℤ) :
      u * (central p.s (y i) * x) = central p.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact FamilyTrip.of_match P (b.match_small hx).symm (fun i u => central p.s (y i) * u)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

private lemma fits_central {x : G p.s ℤ} (hx : Tiny p.X x) :
    FitsLabel (fun i => central p.s (y i) * x) := by
  intro ℓ
  refine ⟨((Tiny.central (pow_nonneg p.X_pos.le _) (small ℓ)).mul hx).mono
    (by scl only [p.bounds]), ?_⟩
  have he : (y none : ZMod (ℓ.val ^ p.s)) = y (some ℓ) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact cong ℓ
  simp [he]

/-- Wrap a ride realizing a central translation to transport pads. -/
theorem Pad.wrap {J : Type} [Fintype J] {x : J → G p.s ℤ} (hx : ∀ j, Tiny p.X (x j))
    {h : p.Label → ℝ} {l : ℝ}
    (t : b.routing.ride x (fun j => central p.s (y none) * x j) h l) :
    FamilyTrip P Subtype.val (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central p.s (y i) * b.mask j.2)
      (connectorCost p + h + connectorCost p) (connectorLeak p + l + connectorLeak p) := by
  have hx' j : Tiny (p.X ^ 10) (x j) := (hx j).mono (le_self_pow₀ p.one_le_X (by decide))
  have path := FoldRide.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (FamilyTrip.trans ?_ path).trans ?_
  · exact FamilyTrip.batch fun j => b.start (x := x j) (hx' j)
  · exact FamilyTrip.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y small cong (x := x j) (hx j))

end OAI.NumberTheory.ABC.Effective.Fold
