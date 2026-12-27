module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Numeric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Specialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles.Patch.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Lefschetz
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Hodge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric

open Abelian Sato Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

open Cycles

set_option autoImplicit false

omit [NumberField K] in
private theorem twice (M : Mark A η) : M.n = 2 * M.d := by
  simpa [Module.finrank_pi_fintype, mul_comm] using
    (Module.finrank_eq_card_basis M.periods.P).symm

private theorem shift {n d i j k : ℕ} {X : Patch n} {h : Coh n 2}
    {z : ExteriorAlgebra ℂ (Fin n → ℂ)}
    (e : j = k + i) (hz : z ∈ geom X d h false i) :
    h.val ^ k * z ∈ geom X d h false j := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, ej, y, C, hC, hy, rfl⟩ := hx
    rw [← mul_assoc, ← pow_add]
    exact Submodule.subset_span ⟨k + a, b, by omega, y, C, hC, hy, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

variable {M : Mark A η} {v : View} {X : Patch M.n} {h : Coh M.n 2} {j : ℕ}

omit [NumberField K] in
/-- Pass to complementary high codimension using hard Lefschetz. -/
private theorem HC.other {i : ℕ} (hl : Lefschetz M v h)
    (hc : HC M X h i) (hi : i ≤ j) (e : i + j = M.d) :
    HC M X h j := by
  intro y hy
  obtain ⟨x, hr, he, hu⟩ := hard_lefschetz (m := 2 * i) (k := j - i) (twice M)
    (by omega) (by omega) h hl.1 hl.2.1.1 y hy.1
  rw [← he]
  refine shift (i := i) (by omega) (hc x ⟨hr, fun z => hu _ ?_⟩)
  calc
    _ = (pull 2 (rotation M z) h).val ^ (j - i) *
          (pull (2 * i) (rotation M z) x).val := by rw [hl.2.1.2 z]
    _ = y.val := by
      rw [val_pull, val_pull, ← map_pow, ← map_mul, he, ← val_pull, hy.2]

/-- Spread without a Hilbert scheme. -/
private theorem spread {n d : ℕ} (X : Patch n) (h : Coh n 2) (j : ℕ) :
    geom X d h false j = geom X d h true j := by
  unfold geom
  simp_rw [Patch.realizes_iff]

/-- Invariants are spanned by K-classes: the spanning lemma gives
potentially invariant rational Hodge generators; spread and average. -/
private theorem HC.classes (hA : A.IsAV) (v : View)
    (hc : HC M X h j) : arithmetic M v X h j = (tateRep M v j).ρ.invariants := by
  apply norms_eq
  intro x hx
  refine Submodule.span_mono ?_ (span_hodge hA M v j x hx)
  rintro y ⟨hy, hg⟩
  exact ⟨show y.val ∈ geom X M.d h true j from (spread ..) ▸ hc y hy, hg⟩

private theorem HC.rank (hA : A.IsAV) (hl : Lefschetz M v h)
    (hj : j ≤ M.d) (hc : HC M X h (min j (M.d - j)))
    (hs : (tateRep M v (M.d - j)).Semisimple) :
    numericRank M v X h j = (tateRep M v j).invDim := by
  obtain ⟨hi, hk⟩ : HC M X h j ∧ HC M X h (M.d - j) := by
    rcases le_total j (M.d - j) with e | e
    · rw [min_eq_left e] at hc
      exact ⟨hc, hc.other hl e (by omega)⟩
    · rw [min_eq_right e] at hc
      exact ⟨hc.other hl e (by omega), hc⟩
  have bot : radical M v X h j = ⊥ := by
    unfold radical
    rw [hi.classes hA v, hk.classes hA v]
    refine bot_unique (Submodule.span_le.mpr ?_)
    rintro x ⟨hx, hz⟩
    exact poincare (by rw [twice M]; omega) x
      (cup_test M v (twice M) (by omega) hl.1 hl.2.2 hs hx hz)
  unfold numericRank
  rw [hi.classes hA v, bot, finrank_bot, Nat.sub_zero]
  rfl

theorem goal : Goal canonical := by
  intro K _ _ _ A hA η M j hj
  have H (i : ℕ) := from_schur Schur.goal hA M i (wedge_realizes hA M _)
  obtain ⟨B, hB⟩ := H j
  refine ⟨B, fun v => ⟨(hB v).2.1, (hB v).2.2.1, (hB v).2.2.2, fun X h hl => ⟨?_, ?_⟩⟩⟩
  · exact (Nat.sub_le ..).trans (Submodule.finrank_mono (norms_le ..))
  · obtain ⟨_, hs⟩ := H (M.d - j)
    exact fun hc => hc.rank hA hl hj (hs v).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
