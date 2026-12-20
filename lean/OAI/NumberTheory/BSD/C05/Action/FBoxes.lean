module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open Filter Topology

structure FBoxes (G : Type*) [AddCommGroup G] where
  left : ℕ → Finset G
  right : ℕ → Finset G
  left_nonempty (n : ℕ) : (left n).Nonempty
  subset (n : ℕ) : left n ⊆ right n
  tendsto : Tendsto (fun n => ((left n).card : ℝ) / (right n).card) atTop (𝓝 1)
  translate (d : G) : ∀ᶠ n in atTop, ∀ x ∈ left n, x + d ∈ right n

namespace FBoxes
variable {G : Type*} [AddCommGroup G]

lemma right_nonempty (F : FBoxes G) (n : ℕ) : (F.right n).Nonempty :=
  (F.left_nonempty n).mono (F.subset n)

private lemma exists_ratio {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (a : ℕ → ℝ) (ha : 1 ≤ a 0)
    (k : ℕ) (hb : ∀ n, a n ≤ (n + 1 : ℝ) ^ k) :
    ∃ n, c * a (n+1) ≤ a n := by
  by_contra! h
  have h₁ (n : ℕ) : c ≤ a n * c ^ (n+1) := by
    induction n with
    | zero => simpa using mul_le_mul_of_nonneg_right ha hc.le
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ' c (n+1), ← mul_assoc, mul_comm (a (n+1))]
      exact mul_le_mul_of_nonneg_right (h n).le (pow_nonneg hc.le _)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one k hc.le hc'
  obtain ⟨n, hn⟩ := ((h₂.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hc)).exists
  apply (h₁ n).not_gt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hc.le _))
  simpa using hn

lemma exists_pair (S : Finset G) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ s t : Finset G, s.Nonempty ∧ s ⊆ t ∧
      c ≤ (s.card : ℝ) / t.card ∧
      ∀ d ∈ S, ∀ x ∈ s, x + d ∈ t := by
  classical
  let box (n : ℕ) : Finset G :=
    Finset.univ.image fun f : S → Fin (n+1) => ∑ i, (f i).val • i.val
  have ne (n) : (box n).Nonempty := Finset.univ_nonempty.image _
  have bound (n) : ((box n).card : ℝ) ≤ (n + 1 : ℝ) ^ S.card := by
    norm_cast
    exact Finset.card_image_le.trans (by simp)
  obtain ⟨n, hn⟩ := exists_ratio hc hc' (fun n => (box n).card)
    (by exact_mod_cast (ne 0).card_pos) S.card bound
  refine ⟨box n, box (n+1), ne n, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨fun i => (f i).castSucc, Finset.mem_univ _, rfl⟩
  · exact (le_div_iff₀ (by exact_mod_cast (ne _).card_pos)).mpr hn
  · intro d hd x hx
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
    let j : S := ⟨d, hd⟩
    let g (i : S) : Fin (n+1+1) :=
      ⟨(f i).val + if i = j then 1 else 0, by split <;> omega⟩
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
    simp [g, add_smul, Finset.sum_add_distrib, ite_smul, j]

instance [Countable G] : Nonempty (FBoxes G) := by
  classical
  obtain ⟨c, _, hc, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  choose L R ne sub ratio trans using fun n =>
    exists_pair ((Finset.range n).image f) (hc n).1 (hc n).2
  refine ⟨⟨L, R, ne, sub, ?_, ?_⟩⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ratio
    intro n
    have h : (0 : ℝ) < (R n).card := by exact_mod_cast ((ne n).mono (sub n)).card_pos
    exact (div_le_one h).mpr (by exact_mod_cast Finset.card_le_card (sub n))
  · intro d
    obtain ⟨m, rfl⟩ := hf d
    exact (eventually_gt_atTop m).mono fun n hn =>
      trans n _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))

end FBoxes
end OAI.NumberTheory.BSD
