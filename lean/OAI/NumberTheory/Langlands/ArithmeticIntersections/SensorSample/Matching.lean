module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Pigeonhole

/-!
# An entropic matching principle for finite sets

If two sets A, B have the same nonzero cardinality and |A−B|≤K|A|,
match the elements in pairs with a low-entropy difference. Moreover
if the sets are nearly equal, the entropy bound is small.

This is a version of a matching argument in P1. We formalize
with an extremal partial matching, optimizing a cost functional which
includes a penalty for unmatched elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Matching

open Finset Function
open Real (log negMulLog)

/-- Penalty for a fraction `t` left unmatched. -/
def penalty (K t : ℝ) := t * (3 + log K) + 2 * negMulLog t

@[simp] lemma penalty_zero (K : ℝ) : penalty K 0 = 0 := by simp [penalty]
@[simp] lemma penalty_one (K : ℝ) : penalty K 1 = 3 + log K := by simp [penalty]

private lemma support {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y ≤ x - y - y * log x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.negMulLog_le_one_sub_self (div_nonneg hy hx.le)) hx.le
  have e := Real.negMulLog_mul x (y/x)
  rw [mul_div_cancel₀ _ hx.ne'] at e
  rw [e, Real.negMulLog]
  refine (add_le_add le_rfl h).trans ?_
  apply le_of_eq
  field_simp
  ring

private lemma penalty_gain {K t d : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hd : t ^ 2 / K ≤ d) (hs : d ≤ t) :
    negMulLog d + penalty K (t - d) < penalty K t := by
  have hpos : 0 < t ^ 2 / K := by positivity
  have h := Real.log_le_log hpos hd
  rw [Real.log_div (by positivity) hK.ne', Real.log_pow, Nat.cast_ofNat] at h
  have hd' := lt_of_lt_of_le hpos hd
  have hl := support ht (sub_nonneg.mpr hs)
  unfold penalty
  unfold Real.negMulLog at hl ⊢
  linarith [mul_le_mul_of_nonneg_left h hd'.le]

section Cost

variable {X C : Type*} [DecidableEq C] (c : X → C) (N : ℝ)

private def cost (s : Finset X) : ℝ :=
  (∑ x ∈ s, - log (#{y ∈ s | c y = c x} / N)) / N

private lemma single_color (s : Finset X) (z : C) (hs : ∀ x ∈ s, c x = z) :
    cost c N s = negMulLog (#s / N) := by
  have he (x) (hx : x ∈ s) : {y ∈ s | c y = c x} = s :=
    filter_true_of_mem fun y hy => (hs y hy).trans (hs x hx).symm
  unfold cost
  rw [sum_congr rfl (g := fun _ => -log (#s / N)) (fun x hx => by rw [he x hx]),
    sum_const, nsmul_eq_mul, Real.negMulLog]
  ring

private lemma union [DecidableEq X] (hN : 0 < N) (r s : Finset X) (h : Disjoint r s) :
    cost c N (r ∪ s) ≤ cost c N r + cost c N s := by
  have H (t) (ht : t ⊆ r ∪ s) (x) (hx : x ∈ t) :
      -log (#{y ∈ r ∪ s | c y = c x} / N) ≤ -log (#{y ∈ t | c y = c x} / N) := by
    refine neg_le_neg (Real.log_le_log (div_pos ?_ hN)
      (div_le_div_of_nonneg_right ?_ hN.le))
    · exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
    · exact_mod_cast card_le_card (filter_subset_filter _ ht)
  unfold cost
  rw [sum_union h, ← add_div]
  exact div_le_div_of_nonneg_right
    (add_le_add (sum_le_sum (H _ subset_union_left)) (sum_le_sum (H _ subset_union_right)))
    hN.le

end Cost

section Finite

variable {A B C : Type*}

private def Valid (r : Finset (A × B)) : Prop :=
  Set.InjOn Prod.fst (r : Set (A × B)) ∧ Set.InjOn Prod.snd (r : Set (A × B))

variable [Fintype A] [Nonempty A] [Fintype B]

local notation "N" => (Fintype.card A : ℝ)

omit [Nonempty A] [Fintype B] in
private lemma valid_card {r : Finset (A × B)} (hr : Valid r) : #r ≤ Fintype.card A := by
  classical
  rw [← card_image_iff.mpr hr.1]
  exact card_le_univ _

private lemma complete [DecidableEq C] (c : A × B → C) (K : ℝ) (hK : 0 < K)
    (hab : Fintype.card A = Fintype.card B)
    (latin : ∀ (z : C) (s), (∀ p ∈ s, c p = z) → Valid s)
    (hc : (#(univ.image c) : ℝ) ≤ K * N)
    (q : Finset (A × B)) (hq : Valid q) :
    ∃ r, Valid r ∧ #r = Fintype.card A ∧
      cost c N r ≤ cost c N q + penalty K (1 - #q / N) := by
  classical
  let F (r) := cost c N r + penalty K (1 - #r / N)
  obtain ⟨r,hr,hr'⟩ := (univ.filter Valid).exists_min_image F ⟨q, by simpa⟩
  simp only [mem_filter, mem_univ, true_and] at hr hr'
  have hN : 0 < N := by positivity
  suffices he : #r = Fintype.card A by
    exact ⟨r,hr,he,by simpa [F, he, hN.ne'] using hr' q hq⟩
  by_contra hne
  have hlt : (#r : ℝ) < N := by exact_mod_cast (valid_card hr).lt_of_ne hne
  let t := 1 - #r / N
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hN).mpr hlt)
  let a := (r.image Prod.fst)ᶜ
  let b := (r.image Prod.snd)ᶜ
  have hbound : #(univ.image c) • (t^2 / K * N) ≤ (#(a ×ˢ b) : ℝ) := by
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    dsimp [a,b,t]
    rw [card_product, card_compl, card_compl, card_image_iff.mpr hr.1,
      card_image_iff.mpr hr.2, ← hab, Nat.cast_mul, Nat.cast_sub (valid_card hr)]
    field_simp
  have : Nonempty B := Fintype.card_pos_iff.mp (by rw [← hab]; exact Fintype.card_pos)
  obtain ⟨z,-,hz⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun p _ => mem_image_of_mem c (mem_univ p)) (univ_nonempty.image c) hbound
  let s := {p ∈ a ×ˢ b | c p = z}
  have ha (p) (hp : p ∈ r) (q) (hq : q ∈ s) :
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hq).1
    exact ⟨fun e => mem_compl.mp h₁ (mem_image.mpr ⟨p,hp,e⟩),
      fun e => mem_compl.mp h₂ (mem_image.mpr ⟨p,hp,e⟩)⟩
  have hd : Disjoint r s := disjoint_left.mpr fun p hp hq => (ha p hp p hq).1 rfl
  have hcol : ∀ p ∈ s, c p = z := fun _ hp => (mem_filter.mp hp).2
  have hv : Valid (r ∪ s) := by
    have hs := latin _ _ hcol
    have hd' : Disjoint (r : Set (A × B)) s := by simpa
    rw [Valid, coe_union, Set.injOn_union hd', Set.injOn_union hd']
    exact ⟨⟨hr.1,hs.1,fun p hp q hq => (ha p hp q hq).1⟩,
      ⟨hr.2,hs.2,fun p hp q hq => (ha p hp q hq).2⟩⟩
  have e : t - #s / N = 1 - #(r ∪ s) / N := by
    rw [card_union_of_disjoint hd, Nat.cast_add, add_div, ← sub_sub]
  have hgain := penalty_gain hK ht (d := #s / N) ((le_div_iff₀ hN).mpr hz)
    (sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr ((div_le_one hN).mpr (by exact_mod_cast valid_card hv))))
  have hcost := union c N hN r s hd
  rw [single_color c N s z hcol] at hcost
  rw [e] at hgain
  refine (hr' _ hv).not_gt ?_
  unfold F
  linarith

open FinLaw

private lemma realize [DecidableEq C] (c : A × B → C) {r : Finset (A × B)} (hr : Valid r)
    (he : #r = Fintype.card A) (hab : Fintype.card A = Fintype.card B) :
    ∃ e : A ≃ B, (unif A).entropy (fun i => c (i, e i)) = cost c N r := by
  classical
  have hall (i : A) : ∃ j, (i,j) ∈ r := by
    have h : r.image Prod.fst = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_iff.mpr hr.1, he, card_univ])
    simpa using h.ge (mem_univ i)
  choose f hf using hall
  have hinj : Injective f := fun i j h => congrArg Prod.fst (hr.2 (hf i) (hf j) h)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hab⟩), ?_⟩
  let g i := (i, f i)
  have hg : Injective g := fun i j h => congrArg Prod.fst h
  have eq : univ.image g = r := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => hf i)) (by rw [card_image_of_injective _ hg, he, card_univ])
  change (unif A).entropy (c ∘ g) = _
  rw [entropy, shannon, expect_map, expect_unif, Nat.card_eq_fintype_card, ← eq, cost,
    sum_image hg.injOn, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [info, map_apply, prob_unif, filter_image, card_image_of_injective _ hg]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Finite

def bound (K t : ℝ) := t + penalty K t

lemma continuous_bound (K : ℝ) : Continuous (bound K) := by
  unfold bound penalty
  fun_prop

@[simp] lemma bound_zero (K : ℝ) : bound K 0 = 0 := by simp [bound]

lemma bound_le {K t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    bound K t ≤ 4 + |log K| := by
  unfold bound penalty
  have : t * log K ≤ |log K| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht')
  linarith [Real.negMulLog_le_one_sub_self ht]

theorem match_sets {A B G : Type*} [Finite A] [Finite B] [Nonempty A] [AddGroup G]
    {f : A → G} {g : B → G} (hf : Injective f) (hg : Injective g)
    (hab : Nat.card A = Nat.card B) {K : ℝ} (hK : 0 < K)
    (hc : ((Set.range fun p : A × B => f p.1 - g p.2).ncard : ℝ) ≤ K * Nat.card A) :
    let t := 1 - ({p : A × B | f p.1 = g p.2}.ncard : ℝ) / Nat.card A
    t ∈ Set.Icc 0 1 ∧ ∃ e : A ≃ B, (FinLaw.unif A).entropy (fun i => f i - g (e i)) ≤ bound K t := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  simp only [Nat.card_eq_fintype_card] at hab hc ⊢
  let c (p : A × B) := f p.1 - g p.2
  have latin (z) (s) (h : ∀ p ∈ s, c p = z) : Valid s := by
    constructor <;> intro p hp q hq he <;> have eq := (h p hp).trans (h q hq).symm
    · exact Prod.ext he (hg (by simpa [c, he] using eq))
    · exact Prod.ext (hf (by simpa [c, he] using eq)) he
  let q : Finset (A × B) := {p | c p = 0}
  have hq : ∀ p ∈ q, c p = 0 := by simp [q]
  have hv := latin _ _ hq
  obtain ⟨r,hr,he,hl⟩ := complete c K hK hab latin (by
    rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]; exact hc) q hv
  obtain ⟨e,eq⟩ := realize c hr he hab
  have hs : {p : A × B | f p.1 = g p.2} = (q : Set (A × B)) := by ext; simp [q,c,sub_eq_zero]
  rw [hs, Set.ncard_coe_finset]
  refine ⟨⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_), sub_le_self _ (by positivity)⟩,
    e, eq.le.trans (hl.trans ?_)⟩
  · exact_mod_cast valid_card hv
  · rw [single_color _ _ _ _ hq]
    exact add_le_add (Real.negMulLog_le_one_sub_self (by positivity)) le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Matching
