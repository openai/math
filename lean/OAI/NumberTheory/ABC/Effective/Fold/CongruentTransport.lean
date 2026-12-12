module

public import OAI.NumberTheory.ABC.Transport.Defs
import OAI.NumberTheory.ABC.Transport.Good

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I ι κ : Type} [Fintype ι] [Fintype κ] {m : I → ℕ} {P : PacketSys G}

/-- Transport between concrete lists, in all scenarios with congruences. -/
def FamilyTrip [Mul G] (P : PacketSys G) (m : I → ℕ) (x y : Option I → ι → G)
    (h : Option I → ℝ) (l : ℝ) : Prop :=
  ∃ R : Option I → Matrix ι ι ℤ, (∀ i, Good P (x i) (y i) (R i) (h i) l) ∧
    ∀ i, red (m i) (R (some i)) = red (m i) (R none)

namespace FamilyTrip

variable {x y z : Option I → ι → G} {h k : Option I → ℝ} {l l' : ℝ}

section

variable [Mul G]

theorem mono (t : FamilyTrip P m x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FamilyTrip P m x y k l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => (g i).mono (hh i) hl, c⟩

/-- Composition in each scenario adds the cost and leakage bounds. -/
theorem trans (t : FamilyTrip P m x y h l) (u : FamilyTrip P m y z k l') :
    FamilyTrip P m x z (h + k) (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => (g i).trans (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

/-- Reindex the two endpoints independently (but throughout all scenarios). -/
theorem reindex (t : FamilyTrip P m x y h l) (e f : κ ≃ ι) :
    FamilyTrip P m (fun i => x i ∘ e) (fun i => y i ∘ f) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

/-- Parallelize over the right index. -/
theorem batch_right {x y : Option I → ι × κ → G}
    (t : ∀ k : κ, FamilyTrip P m (fun i j => x i (j, k)) (fun i j => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

/-- Parallelize over the left index. -/
theorem batch {x y : Option I → ι × κ → G}
    (t : ∀ j : ι, FamilyTrip P m (fun i k => x i (j, k)) (fun i k => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  have u : FamilyTrip P m (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) h l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Reuse a single trip in all scenarios. -/
theorem of_trip {x y : ι → G} {h : ℝ} (t : Trip P x y h l) :
    FamilyTrip P m (fun _ => x) (fun _ => y) (fun _ => h) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun _ => g, fun _ => rfl⟩

/-- Two lists that match give transport after deterministic postprocessing of
the masks. A single matrix works in all scenarios even when the postprocessing
varies with the scenario. -/
theorem of_match (P : PacketSys G) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Option I → A → G) :
    FamilyTrip P m (fun i => f i ∘ x) (fun i => f i ∘ y) 0 l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : FamilyTrip P m (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) 0 l := by
    refine ⟨fun _ => 1, fun i => Good.one P ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_mono (Set.toFinite _)
      (fun j hj h => hj (congrArg (f i) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end

/-- Translate masks on the left, scenario by scenario. -/
theorem leftTranslate [Semigroup G] (t : FamilyTrip P m x y h l) (a : Option I → G) :
    FamilyTrip P m (fun i j => a i * x i j) (fun i j => a i * y i j) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end FamilyTrip
end OAI.NumberTheory.ABC.Effective.Fold
