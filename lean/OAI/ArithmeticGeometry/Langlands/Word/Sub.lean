module

public import OAI.ArithmeticGeometry.Langlands.Word.RedLin
import OAI.LinearAlgebra.Langlands.Saturate

/-!
# Word submodules and annihilators

Given a vector subspace over the field, reduce its integral vectors
(from the standard saturated lattice). The resulting submodule of word vectors, and its
dot-product annihilator, have exact cardinalities: use a norm-preserving linear change of
variables putting the field subspace into coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Word

open LinearAlgebra.Langlands NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ι κ : Type*}

/-- Reductions of vectors in a field subspace. -/
def wordSub (n : ℕ) (W : Submodule K (ι → K)) :
    Submodule (Word K n) (ι → Word K n) where
  carrier := {w | ∃ x ∈ W, RedVec x w}
  zero_mem' := ⟨_, W.zero_mem, .zero⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    exact ⟨_, W.add_mem hx hy, hx'.add hy'⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, hx'⟩
    exact ⟨_, W.smul_mem _ hx, hx'.smul (red_out a)⟩

variable {n : ℕ} {W : Submodule K (ι → K)} {w : ι → Word K n}

theorem mem_wordSub : w ∈ wordSub n W ↔ ∃ x ∈ W, RedVec x w := Iff.rfl

theorem wordSub_mono : Monotone (wordSub n (K := K) (ι := ι)) := by
  rintro _ _ h _ ⟨_, hx, hx'⟩
  exact ⟨_, h hx, hx'⟩

variable [Fintype ι]

/-- Dot-product annihilator of the reduced submodule. -/
def wordAnn (n : ℕ) (W : Submodule K (ι → K)) :
    Submodule (Word K n) (ι → Word K n) where
  carrier := {w | ∀ v ∈ wordSub n W, v ⬝ᵥ w = 0}
  zero_mem' := fun _ _ ↦ dotProduct_zero _
  add_mem' h h' v hv := by rw [dotProduct_add, h v hv, h' v hv, add_zero]
  smul_mem' _ _ h v hv := by rw [dotProduct_smul, h v hv, smul_zero]

theorem mem_wordAnn : w ∈ wordAnn n W ↔ ∀ v ∈ wordSub n W, v ⬝ᵥ w = 0 := Iff.rfl

theorem wordAnn_anti : Antitone (wordAnn n (K := K) (ι := ι)) :=
  fun _ _ h _ hw v hv ↦ hw v (wordSub_mono h hv)

variable [Fintype κ]

theorem map_mem_wordSub {f : (ι → K) →ₗ[K] (κ → K)} {W' : Submodule K (κ → K)}
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : ∀ x ∈ W, f x ∈ W') (hw : w ∈ wordSub n W) :
    redLin n f w ∈ wordSub n W' := by
  obtain ⟨_, hx, hx'⟩ := hw
  exact ⟨_, h _ hx, hx'.map hf⟩

theorem dotAdj_mem_wordAnn {f : (ι → K) →ₗ[K] (κ → K)} {W' : Submodule K (κ → K)}
    {v : κ → Word K n}
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : ∀ x ∈ W, f x ∈ W') (hv : v ∈ wordAnn n W') :
    dotAdj (redLin n f) v ∈ wordAnn n W := by
  intro w hw
  rw [dot_dotAdj]
  exact hv _ (map_mem_wordSub hf h hw)

theorem mem_wordSub_iff_support (s : Set κ) (e : (ι → K) ≃ₗ[K] (κ → K))
    (he : ∀ x, ‖e x‖ = ‖x‖) (h : ∀ x, x ∈ W ↔ ∀ i ∉ s, e x i = 0) :
    w ∈ wordSub n W ↔ ∀ i ∉ s, redEquiv n e he w i = 0 := by
  classical
  constructor
  · rintro ⟨x, hx, hx'⟩ i hi
    refine (hx'.map (f := e.toLinearMap) (fun _ ↦ (he _).le) i).unique ?_
    rw [LinearEquiv.coe_coe, (h x).mp hx i hi]
    exact .zero
  · intro hw
    obtain ⟨x, hx⟩ := exists_redVec (redEquiv n e he w)
    let y i := if i ∈ s then x i else 0
    have hy : RedVec y (redEquiv n e he w) := by
      intro i
      unfold y
      split
      · exact hx i
      · rw [hw i ‹_›]; exact .zero
    refine ⟨e.symm y, (h _).mpr ?_, ?_⟩
    · rw [e.apply_symm_apply]
      exact fun i hi ↦ ite_eq_right hi
    · rw [← (redEquiv n e he).symm_apply_apply w, redEquiv_symm_apply]
      refine hy.map (fun z ↦ ?_)
      rw [LinearEquiv.coe_coe, ← he, e.apply_symm_apply]

theorem mem_wordAnn_iff_support (s : Set κ) (e : (ι → K) ≃ₗ[K] (κ → K))
    (he : ∀ x, ‖e x‖ = ‖x‖) (h : ∀ x, x ∈ W ↔ ∀ i ∉ s, e x i = 0) :
    w ∈ wordAnn n W ↔ ∀ i ∉ sᶜ, dotAdjEquiv (redEquiv n e he).symm w i = 0 := by
  classical
  let E := redEquiv n e he
  constructor
  · intro hw i hi
    rw [← basisFun_dot i (dotAdjEquiv _ w), dot_dotAdjEquiv]
    apply hw
    rw [mem_wordSub_iff_support s e he h, LinearEquiv.apply_symm_apply]
    exact fun j hj ↦ by
      have hji : j ≠ i := by rintro rfl; exact hi hj
      rw [Pi.basisFun_apply, Pi.single_eq_of_ne hji]
  · intro hw v hv
    have hv' := (mem_wordSub_iff_support s e he h).mp hv
    rw [← E.symm_apply_apply v, ← dot_dotAdjEquiv]
    refine Finset.sum_eq_zero (fun i _ ↦ ?_)
    by_cases hi : i ∈ s
    · rw [hw i (fun h ↦ h hi), mul_zero]
    · rw [hv' i hi, zero_mul]

private theorem card_eq (s : Set ι) (V : Submodule (Word K n) (ι → Word K n))
    (e : (ι → Word K n) ≃ₗ[Word K n] (ι → Word K n))
    (h : ∀ v, v ∈ V ↔ ∀ i ∉ s, e v i = 0) :
    Nat.card V = Nat.card (Word K n) ^ Nat.card s := by
  classical
  let f (v : V) (i : s) := e v i
  have inj : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    apply e.injective
    funext i
    by_cases hi : i ∈ s
    · exact congrFun he ⟨i, hi⟩
    · rw [(h _).mp v.property i hi, (h _).mp w.property i hi]
  have surj : Function.Surjective f := by
    intro x
    refine ⟨⟨e.symm (fun i ↦ if hi : i ∈ s then x ⟨i, hi⟩ else 0), (h _).mpr ?_⟩, ?_⟩
    · rw [e.apply_symm_apply]
      exact fun i hi ↦ dite_eq_right hi
    · ext i; simp [f]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Nat.card_fun]

theorem card_wordSub (W : Submodule K (ι → K)) :
    Nat.card (wordSub n W) = Nat.card (Word K n) ^ Module.finrank K W := by
  obtain ⟨s, e, hs, he, h, -⟩ := exists_isometric_coordinates W
  rw [← hs]
  exact card_eq s _ (redEquiv n e he) (fun _ ↦ mem_wordSub_iff_support s e he h)

theorem card_wordAnn (W : Submodule K (ι → K)) :
    Nat.card (wordAnn n W) = Nat.card (Word K n) ^ (Nat.card ι - Module.finrank K W) := by
  classical
  obtain ⟨s, e, hs, he, h, -⟩ := exists_isometric_coordinates W
  have hs' : Nat.card ↥(sᶜ) = Nat.card ι - Nat.card s := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_compl_set]
  rw [← hs, ← hs']
  exact card_eq sᶜ _ (dotAdjEquiv (redEquiv n e he).symm)
    (fun _ ↦ mem_wordAnn_iff_support s e he h)

end OAI.ArithmeticGeometry.Langlands.Word
