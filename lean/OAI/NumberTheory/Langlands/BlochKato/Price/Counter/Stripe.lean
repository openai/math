module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Soft
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Diagonal comparison

Admissibility of a price on diagonals, by ruling out any violation of
dominance of one finite list by another (at any threshold). Uses at
least two legs.
-/

@[expose] public section

noncomputable section

/-!
## Soft dominance for integral diagonal matrix restriction
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
open Finset

variable {α β : Type}

/-- Count above each positive threshold. -/
def Thinner (f : α → ℝ) (g : β → ℝ) (s : Finset α) (t : Finset β) :=
  ∀ r, 0 < r → #{i ∈ s | r ≤ f i} ≤ #{j ∈ t | r ≤ g j}

namespace Thinner

variable {f : α → ℝ} {g : β → ℝ} {s : Finset α} {t : Finset β}

lemma match_row (h : Thinner f g s t) {i} (hi : i ∈ s) (p : 0 < f i) :
    ∃ j ∈ t, f i ≤ g j := by
  obtain ⟨j, hj⟩ := card_pos.mp (lt_of_lt_of_le
    (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_refl (f i)⟩⟩) (h _ p))
  exact ⟨j, mem_filter.mp hj⟩

lemma sum_powers (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (h : Thinner f g s t) {p : ℝ} (hp : 0 < p) :
    ∑ i ∈ s, f i ^ p ≤ ∑ j ∈ t, g j ^ p := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases z : ∀ i ∈ s, f i = 0
    · rw [sum_eq_zero (fun i hi => by rw [z i hi, Real.zero_rpow hp.ne'])]
      exact sum_nonneg fun _ _ => Real.rpow_nonneg (hg _) _
    push Not at z
    obtain ⟨u, hu, nu⟩ := z
    obtain ⟨i, hi, b⟩ := s.exists_max_image f ⟨u, hu⟩
    obtain ⟨j, hj, l⟩ := h.match_row hi (((hf u).lt_of_ne nu.symm).trans_le (b u hu))
    rw [← s.add_sum_erase _ hi, ← t.add_sum_erase _ hj]
    refine add_le_add (Real.rpow_le_rpow (hf i) l hp.le) (ih _ (erase_ssubset hi) ?_)
    intro r hr
    rw [filter_erase, filter_erase]
    by_cases k : r ≤ f i
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hi, k⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hj, k.trans l⟩)]
      exact Nat.sub_le_sub_right (h r hr) _
    have : {a ∈ s | r ≤ f a} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun a ha =>
        k ((mem_filter.mp ha).2.trans (b a (mem_filter.mp ha).1))
    simp [this]

lemma compare [Fintype α] [Fintype β] (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (h : Thinner f g univ univ) {w : ℝ} (hw : 0 ≤ w) : softs w f ≤ softs w g := by
  rcases hw.eq_or_lt with rfl|p
  · rw [softs_zero_le (softs_nonneg _ hg)]
    intro i
    rcases le_or_gt (f i) 0 with l|l
    · exact l.trans (softs_nonneg _ hg)
    obtain ⟨j, _, le⟩ := h.match_row (mem_univ i) l
    exact le.trans (le_softs_zero g j)
  rw [← Real.rpow_le_rpow_iff (softs_nonneg _ hf) (softs_nonneg _ hg) (inv_pos.mpr p),
    softs_rpow p.ne' hf, softs_rpow p.ne' hg]
  exact h.sum_powers hf hg (inv_pos.mpr p)

end Thinner

variable {k : Type} [NormedField k] [IsUltrametricDist k]

lemma norm_sum_lt {s : Finset α} {f : α → k} {r : ℝ}
    (pos : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simpa
  obtain ⟨i, hi, b⟩ := s.exists_max_image (fun i => ‖f i‖) ne
  exact lt_of_le_of_lt
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) b) (h i hi)

/-- Compare after grouping the legs into two nonempty parts. -/
lemma matrix_thinner [DecidableEq α] [Fintype α] [Fintype β] (f : α → k) (g : β → k)
    (A B : α → β → k) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (eq : ∀ i l, ∑ j, (A i j * B l j) * g j = if i = l then f i else 0) :
    Thinner (fun i => ‖f i‖) (fun j => ‖g j‖) univ univ := by
  intro r pos
  let s : Finset α := {i | r ≤ ‖f i‖}
  let t : Finset β := {j | r ≤ ‖g j‖}
  let b (x : s → k) (j) := ∑ l : s, B l j * x l
  let L : (s → k) →ₗ[k] (t → k) :=
    { toFun := fun x j => b x j
      map_add' := by intros; ext; simp [b, mul_add, sum_add_distrib]
      map_smul' := by intro a x; ext; simp [b, mul_sum, mul_left_comm] }
  suffices h : Function.Injective L by
    simpa only [Module.finrank_pi, Fintype.card_coe] using L.finrank_le_finrank_of_injective h
  apply (injective_iff_map_eq_zero L).mpr
  intro x hx
  ext u
  change x u = 0
  by_contra hu
  obtain ⟨i, _, max⟩ := univ.exists_max_image (fun l => ‖x l‖) ⟨u, mem_univ u⟩
  have hi := (mem_filter.mp i.property).2
  have p : 0 < ‖x i‖ := (norm_pos_iff.mpr hu).trans_le (max u (mem_univ u))
  have hb (j) : ‖b x j‖ ≤ ‖x i‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p.le
    intro l hl
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hB _ _)).trans (max l hl)
  have e : ∑ j, A i j * g j * b x j = f i * x i := by
    simp only [b, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ l : s, (if i = l then f i else 0) * x l := by
        apply sum_congr rfl
        intro l _
        simp only [← Subtype.val_inj, ← eq, sum_mul]
        exact sum_congr rfl (fun _ _ => by ac_rfl)
      _ = _ := by simp
  have lo := mul_le_mul_of_nonneg_right hi p.le
  rw [← norm_mul, ← e] at lo
  apply lo.not_gt
  apply norm_sum_lt (mul_pos pos p)
  intro j _
  rcases le_or_gt r ‖g j‖ with l|l
  · have z : b x j = 0 :=
      congrFun hx ⟨j, mem_filter.mpr ⟨mem_univ _, l⟩⟩
    rw [z, mul_zero, norm_zero]
    exact mul_pos pos p
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hA i j))
    (hb j) (norm_nonneg _) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right l p)

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Diagonal comparison on sheets
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}

open Sheet
namespace Cash

local notation "P" => (p : Set I)
local notation "C" => model k P

def stripe (p : Finset I) (i : ℕ) : Mark (p : Set I) :=
  (Mark.tag p i).subtypeDomain (· ∈ p)

lemma stripe_val (i) (j : P) : stripe p i j = i := by
  have h : (j:I) ∈ p := j.property
  simp [stripe, h]

variable {m n : ℕ}

omit [IsUltrametricDist k] in
lemma diag_expansion (p : Finset I) (x : Fin m → k) :
    diag p x = ∑ i : Fin m, x i • cell (stripe p i) := by
  simp only [diag, smul_cell, stripe]

lemma diag_tags (x : Fin m → k) :
    (C).bill (diag p x) = (C).bill (∑ i : Fin m, (C).tag p i (x i • (C).u)) := by
  have e : (C).t (diag p x) (C).u = ∑ i : Fin m, (C).tag p i (x i • (C).u) := by
    rw [diag_expansion, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pre.tag, Pre.label, model_mark, map_smul, map_smul, LinearMap.smul_apply]
    rfl
  rw [← e, (C).bill_t, (C).bill_u, mul_one]

lemma diag_bill (x : Fin m → k) :
    (C).bill (diag p x) = ∑ i, (C).bill (x i • (C).u) :=
  (diag_tags x).trans ((C).bill_sum_tag rfl _ _ Fin.val_injective.injOn _)

def seam (u : P) (i l : ℕ) : Mark P := (stripe p l).update u i

omit [IsUltrametricDist k] in
lemma diag_seam (x : Fin m → k) {u v : P} (hne : v ≠ u) (i l : Fin m) :
    diag p x (seam u i l) = if i = l then x i else 0 := by
  have eq (j : Fin m) : stripe p j = seam u i l ↔ j = i ∧ i = l := by
    constructor
    · intro h
      have hu := DFunLike.congr_fun h u
      have hv := DFunLike.congr_fun h v
      simp [seam, hne] at hu hv
      rw [stripe_val] at hu hv
      rw [stripe_val] at hv
      exact ⟨Fin.ext hu, Fin.ext (hu.symm.trans hv)⟩
    · rintro ⟨rfl, rfl⟩
      ext r
      by_cases hr : r = u <;> simp [seam, hr]
      rw [stripe_val]
  rw [diag_expansion, Finsupp.finsetSum_apply]
  by_cases h : i = l
  · subst i
    simp [cell_apply, eq]
  · simp [cell_apply, eq, h]

open Finset

lemma thinner_diag (x : Fin m → k) (y : Fin n → k) {u v : P} (hne : v ≠ u)
    (le : (C).bill (diag p x) ≤ (C).bill (diag p y)) :
    Thinner (fun i => ‖x i‖) (fun j => ‖y j‖) univ univ := by
  obtain ⟨a, h⟩ := Pre.Gives.full_op (Pre.bill_le_iff.mp le)
  have e : (base k P).op univ a (diag p y) = diag p x := h ()
  let L (r) (i : ℕ) (j : Fin n) := algebraMap (o k) k (Mat.run (a r) (cell j.val) i)
  have b r i j : ‖L r i j‖ ≤ 1 := (Mat.run (a r) (cell j.val) i).property
  refine matrix_thinner x y (fun i => L u i.val) (fun i j => ∏ r ∈ univ.erase u, L r i.val j)
    (fun i j => b ..) ?_ ?_
  · intro i j
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => b ..)
  intro i l
  rw [← diag_seam x hne, ← e, diag_expansion, map_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm _ (y j)]
  congr 1
  rw [matrix univ a, ite_eq_left (by simp [Off]), legs, ← mul_prod_erase _ _ (mem_univ u)]
  congr 1
  · simp [L, seam]
    rw [stripe_val]
  · apply prod_congr rfl
    intro r hr
    simp [L, seam, (mem_erase.mp hr).1]
    rw [stripe_val, stripe_val]

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
