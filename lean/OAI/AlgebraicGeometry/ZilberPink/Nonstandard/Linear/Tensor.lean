module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Filtration
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Rank
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Tensor product of filtrations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

open OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems.FormalFlags

variable (K : Type) [Field K]

lemma asFlt_tensor : ∀ᵂ M, ∀ [IndexWorld M] [HasField M K] (I J : Type)
    [FrameIx I] [FrameIx J] [Finite I] [Finite J]
    (F : iFlt K I) (G : iFlt K J),
    ☆(Antitone F) → ☆(Antitone G) →
    (∃ p, asFlt K I F p = ⊥) → (∃ p, asFlt K J G p = ⊥) →
    (asFlt K I F).tensor (asFlt K J G) = asFlt K (I × J) ✧(F.tensor G) := by
  eventually M =>
  rintro _ _ I J _ _ _ _ F G hf hg ⟨a,ha⟩ ⟨b,hb⟩
  funext k
  apply le_antisymm
  · apply ModuleFlag.tensor_le
    rintro p q rfl
    lin_transfer [Int.cast_add (R := ★ ℤ) p q]
    exact fun e _ hx _ hy => ModuleFlag.tensor_memH e.symm hx hy
  obtain ⟨S,eq⟩ := ‡(asSub_surjective K) (I × J) ((asFlt K I F).tensor (asFlt K J G) k)
  rw [← eq]
  suffices ∀ p q : ★ ℤ, p + q = k →
      ☆(∀ x ∈ F p, ∀ y ∈ G q, vecTensor x y ∈ S) by
    lin_transfer [this]
    exact ModuleFlag.tensor_le
  intro p q e
  rcases le_total (a : ★ ℤ) p with h | h
  · lin_transfer [hf, ha, h]
    intro hf ha h x hx y _
    have hz := hf h hx
    rw [ha, Submodule.mem_bot] at hz
    rw [hz]
    simp
  rcases le_total (b : ★ ℤ) q with l | l
  · lin_transfer [hg, hb, l]
    intro hg hb l x _ y hy
    have hz := hg l hy
    rw [hb, Submodule.mem_bot] at hz
    rw [hz]
    simp
  obtain ⟨p,rfl⟩ := sandwichIndex (a := k - b) (by rw [Int.cast_sub, ← e]; linarith) h
  obtain ⟨q,rfl⟩ := sandwichIndex (a := k - a) (by rw [Int.cast_sub, ← e]; linarith) l
  have e' : p + q = k := by exact_mod_cast e
  have : ∀ x ∈ asFlt K I F p, ∀ y ∈ asFlt K J G q, vecTensor x y ∈ asSub K (I × J) S := by
    rw [eq]
    exact fun _ hx _ hy => ModuleFlag.tensor_memH e' hx hy
  lin_transfer [this]
  exact id

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
