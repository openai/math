module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.BLine.Box.Test
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.Mean.Arbitrage

/-! # Minorants from Jensen tests -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology Set
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

/-- Dual test. To minorize against one obstacle, it suffices to test
it against all Jensen means. -/
theorem Box.minorant {b : Box K} {f : b.Sample → ℝ} (hf : HasBound f)
    (z : b.Sample) (c : ℝ) (h : ∀ T : b.Test, T.center = z → c < T.source f) :
    ∃ g, WPSHOn b.set g ∧ (∀ x : b.Sample, g x ≤ f x) ∧ c < g z := by
  by_contra! hn
  let P (a : b.Sample → ℝ) :=
    ∃ g, WPSHOn b.set g ∧ ∃ r : ℝ, 0 ≤ r ∧ r*c ≤ g z ∧ ∀ x : b.Sample, g x - r*f x ≤ a x
  obtain ⟨μ,hμ⟩ : ∃ μ : Mean b.Sample, ∀ ⦃a⦄, HasBound a → P a → 0 ≤ μ a := by
    apply Mean.of_no_arbitrage
    · rintro _ _ ⟨_,hg,r,hr,hrz,hg'⟩ ⟨_,hk,s,hs,hsz,hk'⟩
      refine ⟨_,hg.add hk,r+s,add_nonneg hr hs,by rw [add_mul]; exact add_le_add hrz hsz,fun x => ?_⟩
      rw [add_mul,add_sub_add_comm]
      exact add_le_add (hg' x) (hk' x)
    · rintro t ht _ ⟨_,hg,r,hr,hrz,hg'⟩
      refine ⟨_,hg.const_mul ht,t*r,mul_nonneg ht hr,?_,fun x => ?_⟩
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrz ht
      rw [mul_assoc, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hg' x) ht
    · intro _ nn
      exact ⟨_,wpshOn_const 0,0,le_rfl,by simp,by simpa using nn⟩
    · rintro d ⟨g,hg,r,hr,hrz,hg'⟩
      rcases hr.eq_or_lt with rfl|hr
      · linarith [hg' z]
      have t := hn _ ((hg.add (wpshOn_const (-d))).const_mul (inv_nonneg.mpr hr.le))
        (fun x => (inv_mul_le_iff₀ hr).mpr (by linarith [hg' x]))
      linarith [(inv_mul_le_iff₀ hr).mp t]
  have hW {g} (hg : WPSHOn b.set g) : g z ≤ μ (fun x => g x) := by
    have t := hμ ((wpsh_hasBound hg).add (HasBound.const (-(g z))))
      ⟨_,hg.add (wpshOn_const (-(g z))),0,le_rfl,by simp,by simp⟩
    rwa [μ.add,μ.const,← sub_eq_add_neg, sub_nonneg] at t
  obtain ⟨T,-⟩ := exists_test z
  have gt : c < μ f :=
    h {
      T with
      center := z
      source := μ
      harmonic := by
        intro a ha
        obtain ⟨g,hg,rfl⟩ := (T.mem_h a).mp ha
        exact le_antisymm (by
          rw [← neg_le_neg_iff, ← μ.neg]
          exact hW hg.neg.wpshOn) (hW hg.wpshOn)
      good := hW
    } rfl
  have t := hμ ((HasBound.const c).sub hf)
    ⟨_,wpshOn_const c,1,zero_le_one,by simp,by simp⟩
  rw [μ.sub,μ.const,sub_nonneg] at t
  exact gt.not_ge t

end OAI.NumberTheory.Langlands.BLine
