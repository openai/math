module

public import OAI.NumberTheory.ABC.Transport.Defs
import OAI.NumberTheory.ABC.Transport.Good

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

/-- Existence of a `Trip` of height ≤ `h`, leakage ≤ `e`, reducing to
the identity mod ℓ. -/
def IdTrip (P : PacketSys M) (ℓ : ℕ) (x y : ι → M) (h e : ℝ) : Prop :=
  ∃ R, Good P x y R h e ∧ ∀ [DecidableEq ι], red ℓ R = 1

namespace IdTrip

variable {P : PacketSys M} {ℓ : ℕ} {x y z : ι → M} {h e h' e' : ℝ}

/-- Constructor using one `DecidableEq` instance. -/
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : Good P x y R h e) (red_eq : red ℓ R = 1) : IdTrip P ℓ x y h e := by
  refine ⟨R, good, ?_⟩
  intro d'
  obtain rfl : d = d' := Subsingleton.elim _ _
  exact red_eq

theorem mono (t : IdTrip P ℓ x y h e) (hh : h ≤ h') (he : e ≤ e') :
    IdTrip P ℓ x y h' e' := by
  obtain ⟨R, ht, hr⟩ := t
  exact ⟨R, ht.mono hh he, hr⟩

theorem trans (t : IdTrip P ℓ x y h e) (u : IdTrip P ℓ y z h' e') :
    IdTrip P ℓ x z (h + h') (e + e') := by
  obtain ⟨R, ht, hr⟩ := t
  obtain ⟨S, hu, hs⟩ := u
  refine ⟨S * R, ht.trans hu, ?_⟩
  intro _
  rw [red_mul, hs, hr, one_mul]

theorem reindex (t : IdTrip P ℓ x y h e) (f : κ ≃ ι) :
    IdTrip P ℓ (x ∘ f) (y ∘ f) h e := by
  classical
  obtain ⟨R, ht, hr⟩ := t
  apply mk (ht.reindex f f)
  change (red ℓ R).submatrix f f = _
  rw [hr, Matrix.submatrix_one_equiv]

/-- Batch repairs indexed by the first factor. -/
theorem batch {x y : ι × κ → M}
    (t : ∀ i, IdTrip P ℓ (fun k => x (i, k)) (fun k => y (i, k)) h e) :
    IdTrip P ℓ x y h e := by
  classical
  choose R ht hr using t
  have u : IdTrip P ℓ (x ∘ Prod.swap) (y ∘ Prod.swap) h e := by
    refine mk (Good.blockDiagonal ht) ?_
    rw [red_blockDiagonal, show (fun i => red ℓ (R i)) = 1 from funext fun i => hr i,
      Matrix.blockDiagonal_one]
  exact u.reindex (.prodComm _ _)

theorem of_close (P : PacketSys M) (ℓ : ℕ)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdTrip P ℓ x y 0 e := by
  classical
  exact mk (Good.one P close) (red_one ℓ)

theorem refl (P : PacketSys M) (ℓ : ℕ) (x : ι → M) :
    IdTrip P ℓ x x 0 0 :=
  of_close P ℓ (by simp)

/-- Change matched inputs for a repair to target masks determined by the
input mask. Output mismatch costs no more than input mismatch. -/
theorem rematch (f : M → M) (m : Match x y e')
    (t : IdTrip P ℓ y (f ∘ y) h e) :
    IdTrip P ℓ x (f ∘ x) h (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdTrip P ℓ ((f ∘ y) ∘ π) (f ∘ x) 0 e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdTrip P ℓ x (y ∘ π) 0 e' := of_close P ℓ hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  simpa only [zero_add, add_zero] using (there.trans (t.reindex π)).trans back

end IdTrip
end OAI.NumberTheory.ABC.Effective.Fold
