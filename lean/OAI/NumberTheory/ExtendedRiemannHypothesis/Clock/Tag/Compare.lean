module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Correction
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run

/-!
# Comparing actual splits with linear cuts

This is the comparison in the manuscript's lemma "Comparison of the two computations".
Here we compare *before* dividing by powers of `γ`. Up to the maximum degree, discrepancies
don't reach the target region. Splits of a zero input need not be zero. Only the sum identity
and spectral confinement are used, not uniqueness of splits.

Taken together with the correction formula in the linear model, this yields the one-job tag
claim abstracted inside the virtual spectral algebra (`trace_tag`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

open scoped Matrix.Module

variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}

/-- Spectral confinement supplied by the walls in a fan split. -/
def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i

namespace Speed

variable (w : Speed p s) (A)

/-- Allowed discrepancy at a node of degree `n`. -/
private def errors (n : ℕ) : Submodule k A :=
  confined A p.m (w.target n)ᶜ

private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)

variable {A} [Fintype C] (D : Cuts A s.cone)

/-- Discrepancy between the linear cut and an actual split. -/
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))

/-- One block step. -/
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)

variable [DecidableEq C] {L : Type}

/-- Through any run, each discrepancy lies in the allowed submodule. -/
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [ite_eq_right h, ite_eq_right h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i

include w D in
/-- Tag verification of one job, inside the spectral algebra.

On endpoints: each end cell of the actual output agrees with that component of the linear cut
of the target; the cut components in other cells can't contribute.

On the remaining horizontal band: all actual end-cell components are ruled out directly by
their walls. This part does not use the comparison. -/
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [ite_eq_left hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [ite_eq_right hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
