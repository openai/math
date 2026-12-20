module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Sky
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Width

/-!
# Basic effective volume estimates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

variable (B : Edges ι Packet) (G : QGroup)

@[simp] lemma profile_apply (i j : ι) : B.profile G i j = (B i j).profile G := rfl

lemma profile_lsc : (B.profile G).Lsc := fun i j => Packet.lsc_profile _ (B i j)

@[simp] lemma profile_zero : (0 : Edges ι Packet).profile G = 0 := by
  apply ext; simp

@[simp] lemma profile_add (C : Edges ι Packet) :
    (B+C).profile G = B.profile G + C.profile G := by
  apply ext; simp

@[simp] lemma profile_erase (i : ι) :
    (B.erase i).profile G = (B.profile G).erase i := rfl

@[simp] lemma profile_submatrix (f : κ → ι) :
    (B.submatrix f).profile G = (B.profile G).submatrix f := rfl

@[simp] lemma profile_single (i j : ι) (p : Packet) :
    (single i j p).profile G = single i j (p.profile G) := by
  apply ext; intro a b
  simp only [profile_apply, single_apply]
  split_ifs <;> simp

lemma profile_block (C : Edges κ Packet) (g : ι → κ → Packet) :
    (B.block C g).profile G =
      (B.profile G).block (C.profile G) (fun i j => (g i j).profile G) := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma profile_block_zero (C : Edges κ Packet) :
    (B.block C 0).profile G = (B.profile G).block (C.profile G) 0 := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma profile_aug (p : ι → Packet) :
    (B.aug p).profile G = (B.profile G).aug (fun i => (p i).profile G) := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma rescale_apply (r : ι → ℝ) (i j : ι) :
    B.rescale r i j = (B i j).biscale (r i) (r j) := rfl

@[simp] lemma rescale_zero (r : ι → ℝ) : (0 : Edges ι Packet).rescale r = 0 := by
  apply ext; simp

@[simp] lemma rescale_add (C : Edges ι Packet) (r : ι → ℝ) :
    (B+C).rescale r = B.rescale r + C.rescale r := by
  apply ext; simp

@[simp] lemma rescale_zero' : B.rescale 0 = B := by apply ext; simp

@[simp] lemma rescale_rescale (r s : ι → ℝ) :
    (B.rescale r).rescale s = B.rescale (r+s) := by
  apply ext; simp [Packet.biscale_add_add]

@[simp] lemma rescale_aug (p : ι → Packet) (r : ι → ℝ) (s : ℝ) :
    (B.aug p).rescale (vaug r s) =
      (B.rescale r).aug (fun i => (p i).biscale (r i) s) := by
  apply ext; rintro (_|_) (_|_) <;> simp [Packet.star_biscale]

@[simp] lemma fee_rescale [Finite ι] (r : ι → ℝ) (i : ι) :
    (B.rescale r).fee i = Real.exp (r i) * B.fee i := by
  let := Fintype.ofFinite ι
  simp [fee_eq, Finset.mul_sum]

variable {G}

/-- Lower semicontinuity under relabeling or restriction. -/
lemma Lsc.submatrix {E : Edges ι (Profile G)} (h : E.Lsc) (f : κ → ι) :
    (E.submatrix f).Lsc := fun _ _ => h _ _

lemma Lsc.erase {E : Edges ι (Profile G)} (h : E.Lsc) (i : ι) :
    (E.erase i).Lsc := h.submatrix _

end Edges

namespace Sky

variable (S : Sky G a)

def p (q : Packet) := Real.sqrt ↑a * ‖q.q‖ + Real.sqrt S.C * q.δ

lemma p_nonneg (q : Packet) : 0 ≤ S.p q := by
  have := q.δ_nonneg
  unfold p; positivity

@[simp] lemma p_zero : S.p 0 = 0 := by simp [p]

@[simp] lemma p_star (q : Packet) : S.p (star q) = S.p q := by simp [p]

variable [S.Basic]
include S

lemma full : G.Full := Basic.full' (S := S)
lemma pos : 0 < a := Basic.pos' (S := S)
lemma C_nonneg : 0 ≤ S.C := Basic.C_nonneg' (S := S)

lemma energy_est (q : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy q t - a * ‖q.q‖ ^ 2 ∈ Set.Icc 0 (S.C * q.δ ^ 2) :=
  Basic.energy_est q ht

lemma energy_nonneg (q : Packet) {t : ℝ} (ht : 0 < t) : 0 ≤ S.energy q t :=
  (show 0 ≤ (a:ℝ) * ‖q.q‖ ^ 2 by positivity).trans (sub_nonneg.mp (S.energy_est q ht).1)

lemma energy_le (q : Packet) {t : ℝ} (ht : 0 < t) : S.energy q t ≤ S.p q ^ 2 := by
  have h := (S.energy_est q ht).2
  have := q.δ_nonneg
  unfold p
  rw [add_sq, mul_pow, mul_pow (Real.sqrt S.C), Real.sq_sqrt S.C_nonneg,
    Real.sq_sqrt (Nat.cast_nonneg a)]
  have h' : 0 ≤ 2 * (Real.sqrt (a:ℝ) * ‖q.q‖) * (Real.sqrt S.C * q.δ) := by positivity
  linarith

lemma price_zero {w : ℝ} (hw : 0 < w) : S.price w 0 = 0 := by
  have h := S.energy_est 0 hw
  simpa [energy] using h

lemma regular_zero : S.regular 0 := by
  simpa using Basic.regular_profile (S := S) 0

lemma regular_atOne (x : ι) {P} (h : S.regular P) (j : ι) :
    S.regular (atOne x P j) := by
  by_cases e : j = x <;> simp [e, h, S.regular_zero]

lemma lsc_of_regular {E : Edges ι (Profile G)} (h : E.All S.regular) :
    E.Lsc := fun i j => Basic.regular_lsc (h i j)

lemma profile_regular (B : Edges ι Packet) :
    (B.profile G).All S.regular := fun _ _ => Basic.regular_profile _

lemma vol_nonneg [Finite ι] (E : Edges ι (Profile G)) (k : ι → ℝ) :
    0 ≤ S.vol E k := Basic.nonneg E k

section

variable [Finite ι] {E : Edges ι (Profile G)}

lemma vol_budget (h : E.Lsc) (k : ι → ℝ) : S.vol E k ≤ budget k := by
  let := Fintype.ofFinite ι
  exact (Basic.bound h k).trans (le_budget k)

lemma vol_vanish (h : E.Lsc) {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.vol E k = 0 := by
  let := Fintype.ofFinite ι
  refine le_antisymm ((Basic.bound h k).trans ?_) (S.vol_nonneg E k)
  exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hk))

lemma widthFn_vol (h : E.Lsc) : WidthFn (S.vol E) where
  vanish := S.vol_vanish h
  secant k i _ hs :=
    ⟨(Basic.secant h k i hs).1, (Basic.secant h k i hs).2.trans
      (mul_le_mul_of_nonneg_left (S.vol_budget (h.erase i) _) hs)⟩

lemma continuous_vol (h : E.Lsc) : Continuous (S.vol E) := (S.widthFn_vol h).continuous

lemma continuous_raw (h : E.Lsc) : Continuous (S.raw E) :=
  (S.continuous_vol h).comp (continuous_id.sub continuous_const)

lemma raw_nonneg (F : Edges ι (Profile G)) (w : ι → ℝ) : 0 ≤ S.raw F w := S.vol_nonneg _ _

end

section

variable (B : Edges ι Packet)

lemma v_bound [Fintype ι] (k : ι → ℝ) : S.v B k ≤ ∏ i, max (k i) 0 :=
  Basic.bound (B.profile_lsc G) k

lemma v_zero [Fintype ι] (k : ι → ℝ) : S.v 0 k = ∏ i, max (k i) 0 := by
  unfold v; rw [Edges.profile_zero, Basic.zero]

lemma v_scale [Fintype ι] (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k := Basic.scale B k r

lemma widthFn_v [Finite ι] : WidthFn (S.v B) := S.widthFn_vol (B.profile_lsc G)

lemma v_sub_le [Fintype ι] {k l u : ι → ℝ} (hk : k ≤ u) (hl : l ≤ u) :
    |S.v B k - S.v B l| ≤ (∑ i, |k i - l i|) * budget u * Real.exp 1 :=
  (S.widthFn_v B).sub_le hk hl

variable [Finite ι] [Finite κ]

lemma v_nonneg (k : ι → ℝ) : 0 ≤ S.v B k := S.vol_nonneg _ _

lemma v_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.v B k = 0 :=
  (S.widthFn_v B).vanish hk

lemma v_budget (k : ι → ℝ) : S.v B k ≤ budget k := S.vol_budget (B.profile_lsc G) k

lemma v_mono : Monotone (S.v B) := (S.widthFn_v B).mono

lemma v_secant (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B (k + atOne i s) - S.v B k ∈
      Set.Icc 0 (s * S.v (B.erase i) (verase k i)) :=
  Basic.secant (B.profile_lsc G) k i hs

lemma v_secant_sub (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B k - S.v B (k - atOne i s) ∈ Set.Icc 0 (s * S.v (B.erase i) (verase k i)) := by
  have h := S.v_secant B (k - atOne i s) i hs
  rw [sub_add_cancel, sub_eq_add_neg k, ← atOne_neg, verase_add, verase_atOne,
    add_zero, atOne_neg, ← sub_eq_add_neg k] at h
  exact h

lemma v_convex (k : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.v B (k + atOne i s)) :=
  Basic.convex (B.profile_lsc G) k i

lemma v_reindex (f : κ ≃ ι) (k : ι → ℝ) :
    S.v (B.submatrix f) (k ∘ f) = S.v B k := Basic.reindex (B.profile_lsc G) f k

lemma v_block (C : Edges κ Packet) (k : ι → ℝ) (l : κ → ℝ) :
    S.v (B.block C 0) (Sum.elim k l) = S.v B k * S.v C l := by
  unfold v; rw [Edges.profile_block_zero, Basic.block (B.profile_lsc G) (C.profile_lsc G)]

lemma v_aug_zero (k : ι → ℝ) (t : ℝ) :
    S.v (B.aug 0) (vaug k t) = S.v B k * max t 0 := by
  change S.v (B.block 0 0) (Sum.elim k (fun _ : Unit => t)) = _
  rw [S.v_block, S.v_zero]
  simp

@[fun_prop] lemma continuous_v : Continuous (S.v B) := (S.widthFn_v B).continuous

lemma v_sub_tendsto {α : Type*} {L : Filter α} (F : α → Edges ι Packet)
    {k l : α → ι → ℝ} {u : ι → ℝ}
    (hk : Tendsto k L (𝓝 u)) (hl : Tendsto l L (𝓝 u)) :
    Tendsto (fun n => S.v (F n) (k n) - S.v (F n) (l n)) L (𝓝 0) :=
  WidthFn.sub_tendsto (fun n => S.widthFn_v (F n)) hk hl

@[simp] lemma v_erase_aug_inl (k : ι → ℝ) (x : ι) (p : ι → Packet) (t : ℝ) :
    S.v ((B.aug p).erase (.inl x)) (verase (vaug k t) (.inl x)) =
      S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t) := by
  rw [← S.v_reindex _ (eraseInl x Unit)]
  simp

@[simp] lemma v_erase_aug_inr (k : ι → ℝ) (p : ι → Packet) (t : ℝ) (u : Unit) :
    S.v ((B.aug p).erase (.inr u)) (verase (vaug k t) (.inr u)) = S.v B k :=
  (S.v_reindex _ (eraseProbe ι) _).symm

lemma v_aug_vanish (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : t ≤ 0) :
    S.v (B.aug p) (vaug k t) = 0 := S.v_vanish _ (i := .inr ()) ht

@[simp] lemma v_aug_zero_width (k : ι → ℝ) (p : ι → Packet) :
    S.v (B.aug p) (vaug k 0) = 0 := S.v_aug_vanish B k p le_rfl

lemma v_aug_secant (k : ι → ℝ) (p : ι → Packet) {s t : ℝ} (h : s ≤ t) :
    S.v (B.aug p) (vaug k t) - S.v (B.aug p) (vaug k s) ∈
      Set.Icc 0 ((t-s) * S.v B k) := by
  simpa only [vaug_add_atOne_inr, add_sub_cancel, v_erase_aug_inr] using
    S.v_secant (B.aug p) (vaug k s) (.inr ()) (sub_nonneg.mpr h)

lemma v_aug_le (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.v (B.aug p) (vaug k t) ≤ t * S.v B k := by
  simpa using (S.v_aug_secant B k p ht).2

lemma v_aug_convex (k : ι → ℝ) (p : ι → Packet) :
    ConvexOn ℝ Set.univ (fun t => S.v (B.aug p) (vaug k t)) := by
  simpa using S.v_convex (B.aug p) (vaug k 0) (.inr ())

lemma v_as_aug (k : ι → ℝ) (x : ι) :
    S.v B k = S.v ((B.erase x).aug fun j => B j x) (vaug (verase k x) (k x)) := by
  rw [← S.v_reindex _ (eraseEquiv x), Edges.submatrix_eraseEquiv, comp_eraseEquiv]

variable (k : ι → ℝ) (p : ι → Packet)

@[simp] lemma probeLoss_zero : S.probeLoss B k p 0 = 0 := by simp [probeLoss]

lemma probeLoss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.probeLoss B k p t :=
  sub_nonneg.mpr (S.v_aug_le B k p ht)

lemma probeLoss_mono : Monotone (S.probeLoss B k p) := by
  intro s t h
  unfold probeLoss
  linarith [(S.v_aug_secant B k p h).2]

lemma probeLoss_empty {t : ℝ} (ht : 0 ≤ t) : S.probeLoss B k 0 t = 0 := by
  rw [probeLoss, S.v_aug_zero, max_eq_left ht, mul_comm, sub_self]

lemma probeLoss_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) (t : ℝ) :
    S.probeLoss B k p t = 0 := by
  have h : vaug k t (.inl i) ≤ 0 := hk
  rw [probeLoss, S.v_vanish B hk, S.v_vanish _ h, mul_zero, sub_self]

end

/-! ### Paying for edge additions by energy -/

variable [S.Layered]

lemma add_single_bound [Finite ι] (B : Edges ι Packet) (x y : ι) (p : Packet) (k : ι → ℝ) :
    S.v B k - S.v (B + Edges.single x y p) k ≤
      2 * S.p p * budget k * Real.exp 1 := by
  have hp := S.p_nonneg p
  have hb := budget_nonneg k
  have h0 : 0 ≤ 2 * S.p p * budget k * Real.exp 1 := by positivity
  by_cases hxy : x = y
  · simpa [hxy] using h0
  by_cases hk : ∀ i, 0 < k i
  case neg =>
    push Not at hk
    obtain ⟨i,hi⟩ := hk
    rw [S.v_vanish _ hi, S.v_vanish _ hi, sub_self]
    exact h0
  let A := B + Edges.single x y p
  have hdel (C : Edges ι Packet) (i : ι) :
      S.v (C.erase i) (verase k i) ≤ budget k * Real.exp 1 :=
    (S.v_budget _ _).trans (budget_verase_le (hk i).le)
  have hcont : Continuous (fun t : ℝ => 2 * t * budget k * Real.exp 1) := by fun_prop
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi (S.p p))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : S.p p < t)
  have ht := hp.trans_lt htp
  let z := S.energy p t / t
  have hz : 0 ≤ z := div_nonneg (S.energy_nonneg p ht) ht.le
  have hz' : z ≤ t := by
    apply (div_le_iff₀ ht).mpr
    rw [← sq]
    exact (S.energy_le p ht).trans (pow_le_pow_left₀ hp htp.le 2)
  have mid : S.v B (k - atOne x z) ≤ S.v A (k + atOne y t) := by
    apply (div_le_div_iff_of_pos_right (hk y)).mp
    refine (Layered.width B k hxy (hk y) p ht).trans ?_
    exact div_le_div_of_nonneg_left (S.v_nonneg _ _) (hk y) (le_add_of_nonneg_right ht.le)
  have left := (S.v_secant_sub B k x hz).2.trans
    (mul_le_mul hz' (hdel B x) (S.v_nonneg _ _) ht.le)
  have right := (S.v_secant A k y ht.le).2.trans
    (mul_le_mul_of_nonneg_left (hdel A y) ht.le)
  change S.v B k - S.v A k ≤ 2 * t * budget k * Real.exp 1
  linarith only [left, right, mid]

lemma add_bound [Fintype ι] (B A : Edges ι Packet) (k : ι → ℝ) :
    S.v B k - S.v (B+A) k ≤
      (∑ i, ∑ j, S.p (A i j)) * budget k * Real.exp 1 := by
  let f (ij : ι × ι) := Edges.single ij.1 ij.2 (A ij.1 ij.2)
  let p (ij : ι × ι) := S.p (A ij.1 ij.2)
  have step (s : Finset (ι × ι)) :
      S.v B k - S.v (B + ∑ ij ∈ s, f ij) k ≤
      (2 * ∑ ij ∈ s, p ij) * budget k * Real.exp 1 := by
    induction s using Finset.induction with
    | empty => simp
    | @insert ij s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, add_comm (f ij), ← add_assoc,
        add_comm (p ij), mul_add, add_mul, add_mul]
      rw [← sub_add_sub_cancel (S.v B k) (S.v (B + ∑ ij ∈ s, f ij) k)]
      exact add_le_add ih (S.add_single_bound _ _ _ _ _)
  let g := Fintype.equivFin ι
  let s := Finset.univ.filter (fun ij : ι × ι => g ij.1 < g ij.2)
  have edges : (∑ ij ∈ s, f ij) = A := by
    refine A.sum_single s fun i j hij => ?_
    simp [s]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (g.injective.ne hij)⟩
  have pswap (i j : ι) : p (j,i) = p (i,j) := by
    change S.p (A j i) = S.p (A i j)
    rw [← A.flip, S.p_star]
  have peq : 2 * (∑ ij ∈ s, p ij) = ∑ ij, p ij := by
    dsimp only [s]
    rw [Finset.sum_filter, two_mul]
    nth_rw 2 [← Equiv.sum_comp (Equiv.prodComm ι ι)
      (fun ij => if g ij.1 < g ij.2 then p ij else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ -
    change (if g i < g j then p (i,j) else 0) +
      (if g j < g i then p (j,i) else 0) = p (i,j)
    rcases lt_trichotomy (g i) (g j) with h|h|h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero]
    · obtain rfl := g.injective h
      simp [p]
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add, pswap]
  have z := step s
  rw [edges, peq, Fintype.sum_prod_type] at z
  exact z

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
