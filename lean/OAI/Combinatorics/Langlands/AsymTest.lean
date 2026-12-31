module

public import OAI.Combinatorics.Langlands.GapInf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Asymptotic test hulls

A section (in an abstract complete lattice with a rank) is specified by
an infinitesimal gap bound, uniform in a position parameter. A useful
certificate of maximality is approximability by finite intersections of
arbitrarily thin tests, with bounded total weight at any given precision.

We work with index types for finite families in `Type` (universe zero).
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open Filter

/-- Infinitesimal test setup on `L`, with profile space `P` and position space `Z`. -/
structure AsymTest (P Z L : Type*) where
  thin : Filter P
  weight : P → ℝ
  test : P → Z → L

namespace AsymTest

open NumberTheory.Langlands

variable {P Z L : Type*}

/-- A finite list of tests. -/
structure Batch (P Z : Type*) where
  I : Type
  [fin : Fintype I]
  p : I → P
  z : I → Z

attribute [instance] Batch.fin

def Batch.sum (a : Batch P Z) (b : P → ℝ) : ℝ := ∑ i, b (a.p i)

variable [CompleteLattice L] (T : AsymTest P Z L)

/-- Joint test. -/
def meet (a : Batch P Z) : L := ⨅ i, T.test (a.p i) (a.z i)

variable [Ranked L]

/-- Infinitesimal condition. -/
def Section (x : L) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ p in T.thin, ∀ z, gap x (T.test p z) ≤ T.weight p * ε

/-- Approximability certificate. -/
def Approx (x : L) : Prop :=
  ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ U ∈ T.thin,
    ∃ a : Batch P Z, (∀ i, a.p i ∈ U) ∧ a.sum T.weight ≤ B ∧ rdist x (T.meet a) ≤ ε

variable {T} {x y : L}

lemma Section.of_le (hy : T.Section y) (h : x ≤ y) : T.Section x := by
  intro ε hε
  filter_upwards [hy ε hε] with p hp z
  exact (gap_mono_left h _).trans (hp z)

/-- Certificate implies an upper bound on all sections. -/
lemma Section.le (hx : T.Section x) (hy : T.Approx y) : x ≤ y := by
  rw [← gap_nonpos]
  by_contra! hxy
  let ε := gap x y / 3
  have he : 0 < ε := div_pos hxy (by norm_num)
  obtain ⟨B, hB, ha⟩ := hy ε he
  obtain ⟨a, hp, hw, hd⟩ := ha _ (hx (ε/B) (div_pos he hB))
  have hg : gap x (T.meet a) ≤ ε := calc
    _ ≤ ∑ i, gap x (T.test (a.p i) (a.z i)) := gap_iInf_right_finite _ x
    _ ≤ a.sum T.weight * (ε/B) := by
      rw [Batch.sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hp i (a.z i)
    _ ≤ B * (ε/B) := mul_le_mul_of_nonneg_right hw (div_pos he hB).le
    _ = ε := mul_div_cancel₀ _ hB.ne'
  rw [rdist_comm] at hd
  dsimp only [ε] at hg hd
  linarith only [hg, hd, hxy, gap_triangle x (T.meet a) y, gap_le_rdist (T.meet a) y]

variable {M : Type*} [CompleteLattice M] [Ranked M] {S : AsymTest P Z M}

/-- A gap estimate at target follows by carrying tests. The weight factor
`w` here compares source to target. -/
lemma Section.map (hx : T.Section x) (F : L → M)
    {c w : ℝ} (hc : 0 < c) (hg : ∀ x y, gap (F x) (F y) ≤ c * gap x y)
    (hf : S.thin ≤ T.thin)
    (hw : 0 < w) (hweight : ∀ p, T.weight p ≤ w * S.weight p)
    (ht : ∀ᶠ p in S.thin, ∀ z, F (T.test p z) ≤ S.test p z) :
    S.Section (F x) := by
  intro ε hε
  have hd := div_pos hε (mul_pos hc hw)
  filter_upwards [ht, (hx _ hd).filter_mono hf] with p hp hg' z
  calc
    _ ≤ gap (F x) (F (T.test p z)) := gap_anti_right (hp z) _
    _ ≤ c * gap x (T.test p z) := hg ..
    _ ≤ c * ((w * S.weight p) * (ε / (c*w))) :=
      mul_le_mul_of_nonneg_left
        ((hg' z).trans (mul_le_mul_of_nonneg_right (hweight _) hd.le)) hc.le
    _ = _ := by
      rw [mul_assoc, ← mul_assoc c w, mul_left_comm (c*w), mul_div_cancel₀ _ (mul_pos hc hw).ne']

lemma Approx.map (hx : T.Approx x) (F : L → M)
    (hi : ∀ x y, F (x ⊓ y) = F x ⊓ F y) (h1 : F ⊤ = ⊤)
    {c w : ℝ} (hc : 0 < c) (hg : ∀ x y, gap (F x) (F y) ≤ c * gap x y)
    (hf : T.thin ≤ S.thin)
    (hw : 0 < w) (hweight : ∀ p, S.weight p ≤ w * T.weight p)
    (ht : ∀ᶠ p in T.thin, ∀ z, F (T.test p z) = S.test p z) :
    S.Approx (F x) := by
  intro ε hε
  obtain ⟨B, hB, ha⟩ := hx _ (div_pos hε hc)
  refine ⟨w*B, mul_pos hw hB, fun U hU => ?_⟩
  obtain ⟨a, hp, hb, hd⟩ := ha _ (inter_mem (hf hU) ht)
  refine ⟨a, fun i => (hp i).1, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hw.le)
    unfold Batch.sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => hweight _
  · have he : F (T.meet a) = S.meet a := by
      let H : InfTopHom L M := { toFun := F, map_inf' := hi, map_top' := h1 }
      unfold meet
      change H _ = _
      rw [← Finset.inf_univ_eq_iInf, map_finset_inf, Finset.inf_univ_eq_iInf]
      exact iInf_congr fun i => (hp i).2 (a.z i)
    rw [← he]
    refine le_trans ?_ ((le_div_iff₀' hc).mp hd)
    rw [rdist, rdist, mul_add]
    exact add_le_add (hg ..) (hg ..)

end AsymTest
end OAI.Combinatorics.Langlands
