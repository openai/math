module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra

/-!
# Spectral slicing

Compose affine cuts on a virtual spectral algebra to decompose each element
linearly among bins. Neither idempotence nor commutation of cuts required.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n) {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

/-- Split any operator whose contribution is confined to the path so far. -/
private lemma decompose_aux {path : Finset Plane} {d : ℕ} (h : f.Search path d)
    (a : Module.End k A)
    (ha : ∀ j x, A.spec j (a x) ⊆ A.spec j x ∩ {P | ∀ v ∈ path, 0 ≤ P.coord v}) :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = a x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} := by
  induction h generalizing a with
  | leaf i hi =>
    refine ⟨fun b => if b = i then a else 0, ?_, ?_⟩
    · intro x
      simp [apply_ite (fun l : Module.End k A => l x)]
    intro b j x
    dsimp only
    split
    next e =>
      subst b
      intro P hp
      exact ⟨(ha j x hp).1, fun v hv => (ha j x hp).2 v (hi hv)⟩
    · simp
  | branch v _ _ _ plus minus =>
    obtain ⟨L, R, hLR, hL, hR⟩ := A.split v 0
    obtain ⟨p, hp, hp'⟩ := minus (L.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hL j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq, Momentum.coord_neg]
        simpa using hc
      · exact (ha j x hp0).2 w hw)
    obtain ⟨q, hq, hq'⟩ := plus (R.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hR j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq]; exact hc
      · exact (ha j x hp0).2 w hw)
    refine ⟨fun i => p i + q i, ?_, ?_⟩
    · intro x
      simpa only [LinearMap.add_apply, Finset.sum_add_distrib, hp, hq,
        LinearMap.comp_apply] using hLR (a x)
    · intro i j x
      exact (A.spec_add j (p i x) (q i x)).trans (Set.union_subset (hp' ..) (hq' ..))

/-- Decompose the identity into bin operators, compatible with every level of spectra. -/
public theorem decompose :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} :=
  decompose_aux f A (f.search (n + 2) (Nat.lt_two_pow_self.le)) LinearMap.id (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
