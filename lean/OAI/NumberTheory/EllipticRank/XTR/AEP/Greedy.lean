module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Couple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

variable {A B : Type} [Finite A] [Finite B] [Nonempty B]

/-- Sampling when bad mass small. -/
lemma sampler (p : Prob A) (bad : A → Prop) {δ : ℝ} (pos : 0 ≤ δ)
    (large : ∀ a, ¬bad a → 1 ≤ δ * p.mass a * Nat.card B) :
    ∃ g : B → A, p.tv (law g) ≤ δ + p.event bad := by
  obtain ⟨g,h⟩ := p.exists_sample (P := B)
  refine ⟨g, p.tv_le_bad _ _ pos (fun a ha => ?_)⟩
  rw [mass_law_card,le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  have k := (Nat.lt_floor_add_one (p.mass a * Nat.card B)).le
  have r := (Nat.cast_le (α := ℝ)).mpr (h a)
  linarith [large a ha]

open Finset

private def load (p : Prob A) (s : Finset A) (f : A → B) (b : B) :=
  ∑ a ∈ s, if f a = b then p.mass a else 0

omit [Finite A] in
private lemma greedy (p : Prob A) {r : ℝ} (pos : 0 ≤ r)
    (s : Finset A) (ok : ∀ a ∈ s, p.mass a ≤ r) :
    ∃ f : A → B, ∀ b c, load p s f b ≤ load p s f c + r := by
  let := Fintype.ofFinite B
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _, by simpa [load]⟩

  | @insert a s ha ih =>
    obtain ⟨f,h⟩ := ih (fun x hx => ok x (mem_insert_of_mem hx))
    obtain ⟨d,_,m⟩ := exists_min_image univ (load p s f) univ_nonempty
    let g x := if x = a then d else f x
    have eq b : load p (insert a s) g b = (if d = b then p.mass a else 0) + load p s f b := by
      unfold load
      rw [sum_insert ha,show g a = d by simp [g]]
      congr 1
      refine sum_congr rfl (fun x hx => ?_)
      have ne : x ≠ a := by rintro rfl; contradiction
      simp [g,ne]
    refine ⟨g, fun b c => ?_⟩
    rw [eq,eq]
    have nn : 0 ≤ if d = c then p.mass a else 0 := by split; exact p.mass_nonneg a; exact le_rfl
    split
    next q => subst b; linarith [m c (mem_univ _),ok a (mem_insert_self ..)]
    next => linarith [h b c]

/-- Extract roughly uniform bins. -/
lemma extract (p : Prob A) (bad : A → Prop) {δ : ℝ} (pos : 0 ≤ δ)
    (small : ∀ a, ¬bad a → p.mass a * Nat.card B ≤ δ) :
    ∃ f : A → B, (p.map f).tv (unif B) ≤ δ + p.event bad := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have n : 0 < (Nat.card B : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let s := univ.filter (fun a => ¬bad a)
  obtain ⟨f,h⟩ := greedy (B := B) p (div_nonneg pos n.le) s
    (fun a ha => (le_div_iff₀ n).mpr (small a ((mem_filter.mp ha).2)))
  have total : (∑ c, load p s f c) = 1 - p.event bad := by
    unfold load
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,↓reduceIte,s,sum_filter]
    rw [Prob.event_eq,Prob.avg_eq_sum,← p.sum_mass]
    -- also rewrites the 1 in indicator
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun a _ => by by_cases e : bad a <;> simp [e])
  have dom b : load p s f b ≤ (p.map f).mass b := by
    rw [Prob.mass_map,Prob.event_eq,Prob.avg_eq_sum]
    simp only [load,s,sum_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs <;> simp [p.mass_nonneg]

  refine ⟨f, ?_⟩
  rw [Prob.tv_comm]
  have zero : (unif B).event (fun _ => False) = 0 := by simp [Prob.event]
  refine ((unif B).tv_le_bad _ (fun _ => False)
    (add_nonneg pos (p.event_nonneg bad)) (fun b _ => ?_)).trans (by rw [zero,add_zero])
  apply le_trans _ (dom b)
  have u := sum_le_sum (s := univ) (fun c _ => h c b)
  rw [total,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    mul_add,mul_div_cancel₀ _ n.ne'] at u
  rw [mass_unif,← div_eq_mul_inv,div_le_iff₀ n]
  linarith
