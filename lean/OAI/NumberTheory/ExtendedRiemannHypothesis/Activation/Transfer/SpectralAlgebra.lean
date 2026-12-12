module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

@[simp] lemma spec_zero (i : ℕ) : A.spec i 0 = ∅ :=
  subset_empty_iff.mp ((A.spec_subset_last i).trans (A.spec_last_eq_empty.mpr rfl).subset)

lemma spec_one (i : ℕ) : A.spec i 1 ⊆ {0} :=
  (A.spec_subset_last i).trans A.spec_one_subset

lemma spec_smul (i : ℕ) {c : k} (hc : c ≠ 0) (x : A) :
    A.spec i (c • x) = A.spec i x := by
  refine (A.spec_smul_subset _ _ _).antisymm ?_
  simpa only [inv_smul_smul₀ hc] using A.spec_smul_subset i c⁻¹ (c • x)

@[simp] lemma spec_neg (i : ℕ) (x : A) : A.spec i (-x) = A.spec i x := by
  simpa using A.spec_smul i (neg_ne_zero.mpr one_ne_zero) x

lemma spec_sub (i : ℕ) (x y : A) :
    A.spec i (x - y) ⊆ A.spec i x ∪ A.spec i y := by
  simpa only [sub_eq_add_neg, spec_neg] using A.spec_add i x (-y)

@[simp] lemma pass_bot (x : A) (P : Momentum) : A.Pass 0 x P := by
  simp [Pass, A.spec_bot]

@[simp] lemma pass_zero (i : ℕ) (P : Momentum) : A.Pass i 0 P := by
  simp [Pass]

@[simp] lemma not_pass : ¬A.Pass i x P ↔ P ∈ A.spec i x := not_not

lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h

lemma pass_tau (x : A) (P : Momentum) : A.Pass (A.tau x P) x P :=
  open scoped Classical in Nat.findGreatest_spec (P := (A.Pass · x P))
    (Nat.zero_le m) (A.pass_bot x P)

lemma tau_le (x : A) (P : Momentum) : A.tau x P ≤ m :=
  open scoped Classical in Nat.findGreatest_le m

variable {A}

lemma Pass.of_le (h : A.Pass j x P) (hle : i ≤ j) : A.Pass i x P :=
  fun hp => h (A.spec_mono hle hp)

lemma Pass.of_last (h : A.Pass m x P) (i : ℕ) : A.Pass i x P :=
  fun hp => h (A.spec_subset_last i hp)

lemma Pass.add (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x + y) P :=
  fun hp => (A.spec_add i x y hp).elim hx hy

lemma Pass.sub (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x - y) P :=
  fun hp => (A.spec_sub i x y hp).elim hx hy

lemma Pass.smul (hx : A.Pass i x P) (c : k) : A.Pass i (c • x) P :=
  fun hp => hx (A.spec_smul_subset i c x hp)

lemma Pass.neg (hx : A.Pass i x P) : A.Pass i (-x) P := by
  simpa only [Pass, spec_neg] using hx

lemma Pass.le_tau (hx : A.Pass i x P) (hi : i ≤ m) : i ≤ A.tau x P :=
  open scoped Classical in Nat.le_findGreatest hi hx

variable (A)

lemma pass_iff (hi : i ≤ m) : A.Pass i x P ↔ i ≤ A.tau x P :=
  ⟨fun h => h.le_tau hi, fun h => (A.pass_tau x P).of_le h⟩

lemma tau_lt (h : P ∈ A.spec i x) : A.tau x P < i :=
  lt_of_not_ge fun hle => (A.pass_tau x P).of_le hle h

/-- Failure of tag `i` on a product is witnessed by a momentum splitting across which
the factors' passed tags would be inadequate to force it. -/
lemma spec_mul (h : P ∈ A.spec i (x * y)) :
    ∃ X ∈ A.spec m x, ∃ Y ∈ A.spec m y,
      X.SumsTo Y P ∧ max (A.tau x X) (A.tau y Y) < i ∧
      (X ≠ 0 ∨ Y ≠ 0 → A.tau x X + A.tau y Y < i) := by
  obtain ⟨X,Y,a,b,hp,hx,hy,ha,hb,hadd⟩ := A.product h
  have hxa := Nat.lt_succ_iff.mp (A.tau_lt hx)
  have hyb := Nat.lt_succ_iff.mp (A.tau_lt hy)
  exact ⟨_, A.spec_subset_last _ hx, _, A.spec_subset_last _ hy, hp,
    by omega, fun hn => (add_le_add hxa hyb).trans_lt (hadd hn)⟩

lemma pass_mul_of_forall (h :
    ∀ X ∈ A.spec m x, ∀ Y ∈ A.spec m y, X.SumsTo Y P →
      i ≤ max (A.tau x X) (A.tau y Y) ∨
      ((X ≠ 0 ∨ Y ≠ 0) ∧ i ≤ A.tau x X + A.tau y Y)) :
    A.Pass i (x * y) P := by
  intro hp
  obtain ⟨X,hx,Y,hy,hp',hi,hi'⟩ := A.spec_mul hp
  rcases h X hx Y hy hp' with hmax | ⟨hne, hadd⟩
  · exact hi.not_ge hmax
  · exact (hi' hne).not_ge hadd

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
