module

public import OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportParameters
import OAI.NumberTheory.ABC.Transport.Good

/-!
# Transports reducing to the identity

The transport calculus of `ABC.Effective.Fold.IdTrip` applies with
modulus `C.modulus a` and height allowance `e * C.rate a` at label `a`.
Conjugating a matrix by a matching permutation preserves its reduction
to the identity.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Existence of transport reducing to the identity. -/
def IdentityTransport (C : Setup P) (a : Label P) (x y : ι → Mask P) (e : ℝ) : Prop :=
  ABC.Effective.Fold.IdTrip C.W (C.modulus a) x y (e * C.rate a) e

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

/-- Constructor using one `DecidableEq` instance. -/
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : BoundedTransport C a x y R e) (red_eq : red (C.modulus a) R = 1) : IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.mk good red_eq

theorem mono (t : IdentityTransport C a x y e) (he : e ≤ e') :
    IdentityTransport C a x y e' :=
  ABC.Effective.Fold.IdTrip.mono t (mul_le_mul_of_nonneg_right he (C.rate_pos a).le) he

theorem trans (t : IdentityTransport C a x y e) (u : IdentityTransport C a y z e') :
    IdentityTransport C a x z (e + e') := by
  unfold IdentityTransport
  rw [add_mul]
  exact ABC.Effective.Fold.IdTrip.trans t u

theorem reindex (t : IdentityTransport C a x y e) (f : κ ≃ ι) :
    IdentityTransport C a (x ∘ f) (y ∘ f) e :=
  ABC.Effective.Fold.IdTrip.reindex t f

/-- Batch repairs indexed by the first factor. -/
theorem batch {x y : ι × κ → Mask P}
    (t : ∀ i, IdentityTransport C a (fun k => x (i, k)) (fun k => y (i, k)) e) :
    IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.batch t

theorem of_close (C : Setup P) (a : Label P)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdentityTransport C a x y e := by
  classical
  exact mk (transport_one close) (red_one _)

theorem refl (C : Setup P) (a : Label P) (x : ι → Mask P) :
    IdentityTransport C a x x 0 :=
  of_close C a (by simp)

/-- Change matched inputs for a repair to target masks determined by the
input mask. Output mismatch costs no more than input mismatch. -/
theorem rematch (f : Mask P → Mask P) (m : Match x y e')
    (t : IdentityTransport C a y (f ∘ y) e) :
    IdentityTransport C a x (f ∘ x) (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdentityTransport C a ((f ∘ y) ∘ π) (f ∘ x) e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdentityTransport C a x (y ∘ π) e' := of_close C a hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  exact (there.trans (t.reindex π)).trans back

end IdentityTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
