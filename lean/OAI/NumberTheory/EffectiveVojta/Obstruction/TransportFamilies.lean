module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportParameters
import OAI.NumberTheory.ABC.Transport.Good

/-!
# Congruent families of transport matrices

Each helper matrix must agree with the target modulo `C.modulus i`.
The leakage bound is common to all labels. The height allowance
scales with the rate at each label.

These conditions are preserved by composition, reindexing, forming
block diagonal matrices and translating the masks on the left.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

/-- Transport between concrete lists, in all scenarios with congruences. -/
def CongruentTransport (C : Setup P) (x y : Label P → ι → Mask P) (l : ℝ) : Prop :=
  ∃ R : Label P → Matrix ι ι ℤ, (∀ i, BoundedTransport C i (x i) (y i) (R i) l) ∧
    ∀ i, red (C.modulus i) (R i) = red (C.modulus i) (R P.star)

namespace CongruentTransport

variable {x y z : Label P → ι → Mask P} {l l' : ℝ}

/-- Combine a target matrix with independent congruent matrices at each helper. -/
theorem mk {R₀ : Matrix ι ι ℤ}
    (target : BoundedTransport C P.star (x P.star) (y P.star) R₀ l)
    (helper : ∀ i, i ≠ P.star → ∃ R, BoundedTransport C i (x i) (y i) R l ∧
      red (C.modulus i) R = red (C.modulus i) R₀) :
    CongruentTransport C x y l := by
  choose R h c using helper
  refine ⟨fun i => if hi : i = P.star then R₀ else R i hi, fun i => ?_, fun i => ?_⟩
  all_goals dsimp only
  · split
    · subst i; exact target
    · exact h i _
  · by_cases hi : i = P.star
    · subst i; rfl
    · rw [dite_eq_right hi, dite_eq_left rfl, c]

theorem mono (t : CongruentTransport C x y l) (hl : l ≤ l') :
    CongruentTransport C x y l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => transport_mono (g i) hl, c⟩

/-- The height and leakage bounds add under composition at each label. -/
theorem trans (t : CongruentTransport C x y l) (u : CongruentTransport C y z l') :
    CongruentTransport C x z (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => transport_trans (g i) (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

/-- Reindex the two endpoints independently (but throughout all scenarios). -/
theorem reindex (t : CongruentTransport C x y l) (e f : κ ≃ ι) :
    CongruentTransport C (fun i => x i ∘ e) (fun i => y i ∘ f) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

/-- Parallelize over the right index. -/
theorem batch_right {x y : Label P → ι × κ → Mask P}
    (t : ∀ k : κ, CongruentTransport C (fun i j => x i (j, k)) (fun i j => y i (j, k)) l) :
    CongruentTransport C x y l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

/-- Parallelize over the left index. -/
theorem batch {x y : Label P → ι × κ → Mask P}
    (t : ∀ j : ι, CongruentTransport C (fun i k => x i (j, k)) (fun i k => y i (j, k)) l) :
    CongruentTransport C x y l := by
  have u : CongruentTransport C (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Reuse a single trip in all scenarios. -/
theorem of_trip {x y : ι → Mask P} {h : ℝ}
    (t : Trip C.W x y h l) (hh : ∀ i, h ≤ l * C.rate i) :
    CongruentTransport C (fun _ => x) (fun _ => y) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun i => g.mono (hh i) le_rfl, fun _ => rfl⟩

/-- Two lists that match give transport after deterministic postprocessing of
the masks. A single matrix works in all scenarios even when the postprocessing
varies with the scenario. -/
theorem of_match (C : Setup P) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Label P → A → Mask P) :
    CongruentTransport C (fun i => f i ∘ x) (fun i => f i ∘ y) l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : CongruentTransport C (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) l := by
    refine ⟨fun _ => 1, fun i => transport_one ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_mono (Set.toFinite _)
      (fun j hj h => hj (congrArg (f i) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

/-- Translate masks on the left, scenario by scenario. -/
theorem leftTranslate (t : CongruentTransport C x y l) (a : Label P → Mask P) :
    CongruentTransport C (fun i j => a i * x i j) (fun i j => a i * y i j) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end CongruentTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
