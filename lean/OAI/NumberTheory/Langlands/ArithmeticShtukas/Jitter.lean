module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Jitter without auxiliary-filter repetition

For the repetition criterion used to deduce finite interpolation (Paper 5, "Repetition"),
we save on comparisons across different speeds: the geometric repeat comparison is needed
only for a speed followed by itself (no auxiliary filter). We can absorb the remaining ℕ
index in `IsRepeating` by slow diagonalization.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Topology

variable {I : Type*} (U : UFrame I) [U.CI]

private theorem viaDiag {P : I → ℕ → I → Prop} (h : ∀ f : I → I → ℕ,
    (∀ i, Tendsto (f i) U.f atTop) → ∀ᶠ i in U.f, ∀ᶠ k in U.f, P i (f i k) k) :
    ∀ᶠ i in U.f, ∀ᶠ j in hyperfilter ℕ, ∀ᶠ k in U.f, P i j k := by
  let F := {f : I → ℕ // Tendsto f U.f atTop}
  have : Nonempty F := by
    obtain ⟨f, h⟩ := UFrame.CI.exists_tendsto U
    exact ⟨f, h⟩
  have tall : ∀ᶠ i in U.f, ∀ f : F, ∀ᶠ k in U.f, P i (f.val k) k :=
    U.eventually_forall.mpr fun f => h _ fun i => (f i).property
  refine tall.mono fun i hi => ?_
  by_contra bad
  have hbad : ∀ᶠ j in hyperfilter ℕ, ∀ᶠ k in U.f, ¬P i j k := by
    simp only [Ultrafilter.eventually_not]
    exact bad
  -- Take j tending to infinity slowly enough that failure persists.
  have sat (n : ℕ) : ∀ᶠ k in U.f, ∃ j, ∀ l < n, l ≤ j ∧ ¬P i j k := by
    obtain ⟨j, hj, tj⟩ := (hbad.and ((eventually_ge_atTop n).filter_mono
      Nat.hyperfilter_le_atTop)).exists
    exact hj.mono fun _ hjk => ⟨j, fun _ hl => ⟨hl.le.trans tj, hjk⟩⟩
  obtain ⟨j, hj⟩ := U.saturation_nat sat
  have tj : Tendsto j U.f atTop :=
    tendsto_atTop.mpr fun l => (hj l).mono fun _ => And.left
  obtain ⟨k, ⟨_, hk⟩, he⟩ := ((hj 0).and (hi ⟨j, tj⟩)).exists
  exact hk he

variable {X H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Square rule for repetition.

Suppose we can measure `M` on families as well as ordinary motions (`extend`), such that the
repetition square `square` holds. Only families inside a compact are used. Each row of
an array is measured on a repeat; on taking row limit we get the measurement on the family
of row limits.
-/
theorem isRepeating_of_square (m : X → H → ℂ) (acc : X → I → X)
    (M : X → (I → H) → ℂ) (extend : ∀ x g, M x (fun _ => g) = m x g)
    (square : ∀ x (C : Set H), IsCompact C →
      ∀ (a : I → I → H) (b : I → H), (∀ i k, a i k ∈ C) → (∀ i, b i ∈ C) →
        (∀ i, Tendsto (a i) U.f (𝓝 (b i))) →
        Tendsto (fun i => M (acc x i) (a i)) U.f (𝓝 (M x b))) :
    IsRepeating m U.ultra acc := by
  -- Row-constant arrays already give:
  have once (x) {C : Set H} (hc : IsCompact C) (b : I → H) (hb : ∀ i, b i ∈ C) :
      Tendsto (fun i => m (acc x i) (b i)) U.f (𝓝 (M x b)) := by
    simpa only [extend] using square x C hc (fun i _ => b i) b (fun i _ => hb i) hb
      (fun _ => tendsto_const_nhds)
  constructor
  · intro x g
    rw [← extend]
    exact once x (isCompact_singleton (x := g)) (fun _ => g) (fun _ => Set.mem_singleton _)
  · intro x C hc g h hg hh close ε hε
    apply viaDiag U
    intro f hf
    -- On the diagonal j = f i k, the k limits agree.
    let a i k := g i (f i k) k
    let a' i k := h i (f i k) k
    have ha : ∀ i k, a i k ∈ C := fun i k => hg i _ k
    have ha' : ∀ i k, a' i k ∈ C := fun i k => hh i _ k
    have ex (i) : ∃ b ∈ C, Tendsto (a i) U.f (𝓝 b) :=
      hc.ultrafilter_le_nhds' (U.ultra.map (a i))
        (show ∀ᶠ k in U.f, a i k ∈ C from Eventually.of_forall (ha i))
    choose b hb t using ex
    have t' (i) : Tendsto (a' i) U.f (𝓝 (b i)) := by
      have t1 : Tendsto (fun k => (a i k)⁻¹ * a' i k) U.f (𝓝 1) := by
        intro S hS
        exact ((hf i).eventually (close S hS)).mono fun k hk => hk i k
      simpa only [mul_inv_cancel_left, mul_one] using (t i).mul t1
    have tt := (square x C hc a b ha hb t).dist (square x C hc a' b ha' hb t')
    rw [dist_self] at tt
    refine (tt.eventually (gt_mem_nhds hε)).mono fun i hi => ?_
    exact ((once _ hc (a i) (ha i)).dist (once _ hc (a' i) (ha' i))).eventually
      (gt_mem_nhds hi)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
