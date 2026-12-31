module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostRules.Cost
import OAI.NumberTheory.Langlands.Row.Fork

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite submodular charges on split speeds

Split-ray charges and their tensor-product inequality for P1 separation.

Start with the standard Lovász extension argument on a finite set (both
empty and full set have cost zero). In a frame on a row, we give each
mask a charge for projection onto the corresponding coordinates.
Take the Lovász charge of block speeds. Mask charges have diminishing
returns by the cost rules; in tensor products they agree on cylinders
(accounting for normalization). Thus a tensor product of speed vectors
gets Lovász charge bounded by the sum of the two, see `charge_mul`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Finset MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- Low-speed prefix. -/
def low (v : ι → ℝ) (t : ℝ) : Finset ι := univ.filter (fun i => v i < t)

@[simp] lemma mem_low {v : ι → ℝ} {t} {i} : i ∈ low v t ↔ v i < t := by simp [low]

/-- Lovász charge, using low-speed sets. -/
def fee (w : Finset ι → ℝ) (v : ι → ℝ) :=
  ∫ t : ℝ, w (low v t)

structure FeeRules (w : Finset ι → ℝ) : Prop where
  empty : w ∅ = 0
  full : w univ = 0
  returns [DecidableEq ι] {s t : Finset ι} {i : ι} :
    t ⊆ s → i ∉ s → w (insert i s) + w t ≤ w (insert i t) + w s

namespace FeeRules
variable {w : Finset ι → ℝ}

private lemma greedy (h : FeeRules w) (v : ι → ℝ) (s : Finset ι) :
    ∃ b : ι → ℝ, (∀ t ⊆ s, ∑ i ∈ t, b i ≤ w t) ∧
      ∀ t ⊆ s, (∀ i ∈ t, ∀ j ∈ s, v j ≤ v i → j ∈ t) → ∑ i ∈ t, b i = w t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp [h.empty], by simp [h.empty]⟩
    obtain ⟨i, hi, hm⟩ := s.exists_max_image v hs
    obtain ⟨b, hb, e⟩ := ih _ (erase_ssubset hi)
    let c := Function.update b i (w s - w (s.erase i))
    have eqb (t : Finset ι) (hit : i ∉ t) : ∑ j ∈ t, c j = ∑ j ∈ t, b j := by
      refine sum_congr rfl (fun _ hj => Function.update_of_ne ?_ _ _)
      rintro rfl
      contradiction
    refine ⟨c, ?_, ?_⟩
    · intro t ht
      by_cases hi' : i ∈ t
      · have he := erase_subset_erase i ht
        have hr := h.returns he (notMem_erase _ _)
        rw [insert_erase hi, insert_erase hi'] at hr
        rw [← add_sum_erase t c hi', eqb _ (notMem_erase _ _), show c i = _ from Function.update_self ..]
        linarith only [hb _ he, hr]
      · rw [eqb _ hi']
        exact hb _ (subset_erase.mpr ⟨ht, hi'⟩)
    · intro t ht hl
      by_cases hi' : i ∈ t
      · have hts := Subset.antisymm ht (fun j hj => hl i hi' j hj (hm j hj))
        rw [hts, ← add_sum_erase s c hi, eqb _ (notMem_erase _ _),
          e _ Subset.rfl (fun _ _ _ hj _ => hj), show c i = _ from Function.update_self .., sub_add_cancel]
      · rw [eqb _ hi']
        exact e _ (subset_erase.mpr ⟨ht, hi'⟩)
          (fun k hk j hj => hl k hk j (mem_of_mem_erase hj))

private lemma face (h : FeeRules w) (v : ι → ℝ) :
    ∃ b : ι → ℝ, ∑ i, b i = 0 ∧ (∀ s, ∑ i ∈ s, b i ≤ w s) ∧
      ∀ t, w (low v t) = ∑ i ∈ low v t, b i := by
  obtain ⟨b, hb, e⟩ := h.greedy v univ
  refine ⟨b, (e _ Subset.rfl (fun _ _ _ hj _ => hj)).trans h.full,
    fun s => hb _ (subset_univ s),
    fun t => (e _ (subset_univ _) ?_).symm⟩
  intro i hi j _ hji
  exact mem_low.mpr (hji.trans_lt (mem_low.mp hi))

private lemma layer {b : ι → ℝ} (hb : ∑ i, b i = 0) (v : ι → ℝ) :
    Integrable (fun t => ∑ i ∈ low v t, b i) volume ∧
      (∫ t, ∑ i ∈ low v t, b i) = -∑ i, v i * b i := by
  obtain ⟨M, hM⟩ := (Set.finite_range v).bddAbove
  let f (i : ι) := (Set.Ioc (v i) M).indicator (fun _ => b i)
  have hf (i : ι) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have e t : ∑ i ∈ low v t, b i = ∑ i, f i t := by
    by_cases ht : t ≤ M
    · simp [low, sum_filter, f, Set.indicator, ht]
    · have h : low v t = univ :=
        eq_univ_of_forall fun i => mem_low.mpr ((hM (Set.mem_range_self i)).trans_lt (not_le.mp ht))
      simp [h, hb, f, ht]
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => hf i), ?_⟩
  have val i : (∫ t, f i t) = M * b i - v i * b i := by
    unfold f
    rw [integral_indicator measurableSet_Ioc, setIntegral_const]
    rw [Real.volume_real_Ioc_of_le (hM (Set.mem_range_self i)), smul_eq_mul, sub_mul]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  simp_rw [val]
  rw [sum_sub_distrib, ← mul_sum, hb, mul_zero, zero_sub]

lemma integrable (h : FeeRules w) (v : ι → ℝ) :
    Integrable (fun t => w (low v t)) volume := by
  obtain ⟨b, hb, -, e⟩ := h.face v
  simp_rw [e]
  exact (layer hb v).1

lemma fee_add (h : FeeRules w) (u v : ι → ℝ) :
    fee w (u+v) ≤ fee w u + fee w v := by
  obtain ⟨b, hb, l, e⟩ := h.face (u+v)
  have lower (z : ι → ℝ) : -∑ i, z i * b i ≤ fee w z := by
    rw [← (layer hb z).2]
    exact integral_mono (layer hb z).1 (h.integrable z) (fun _ => l _)
  refine le_trans ?_ (add_le_add (lower u) (lower v))
  simp_rw [fee, e, (layer hb (u+v)).2, Pi.add_apply, add_mul, sum_add_distrib]
  exact le_of_eq (neg_add ..)

/-- Graph fee at speeds zero (left), one (right). -/
lemma fee_binary (h : FeeRules w) {s : Finset ι} {v : ι → ℝ}
    (h0 : ∀ i ∈ s, v i = 0) (h1 : ∀ i ∉ s, v i = 1) :
    fee w v = w s := by
  have l : low v 1 = s := by
    ext i
    by_cases hi : i ∈ s
    · simp [h0 i hi, hi]
    · simp [h1 i hi, hi]
  obtain ⟨b, hb, -, e⟩ := h.face v
  have a : ∑ i, (v i * b i - b i) = - ∑ i ∈ s, b i := by
    rw [← sum_subset (subset_univ s), ← sum_neg_distrib]
    · exact sum_congr rfl (fun i hi => by rw [h0 i hi, zero_mul, zero_sub])
    · intro i _ hi
      rw [h1 i hi, one_mul, sub_self]
  rw [sum_sub_distrib, hb, sub_zero, ← l, ← e] at a
  simp_rw [fee, show (fun t => w (low v t)) = _ from funext e, (layer hb v).2, a, neg_neg, l]

end FeeRules

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C}
variable {w : ∀ {A B : Row C}, A.Proj B → ℝ}

namespace CostRules

variable (h : CostRules w)

/-- Idempotent weight, in total units. -/
def wt (_h : CostRules w) (A : Row C) (e : Mor A.obj A.obj) : ℝ :=
  open scoped Classical in if hs : ∃ p : Slot A, p.e = e then w hs.choose.proj else 0



lemma wt_zero : h.wt A 0 = 0 := by
  unfold wt
  exact dite_eq_right (by rintro ⟨p, hp⟩; exact p.nonzero hp)

lemma wt_nonneg (e : Mor A.obj A.obj) : 0 ≤ h.wt A e := by
  unfold wt
  split
  · exact h.nonneg _
  · exact le_rfl

lemma wt_e (p : Slot A) : h.wt A p.e = w p.proj := by
  have hs : ∃ q : Slot A, q.e = p.e := ⟨p, rfl⟩
  rw [wt, dite_eq_left hs, ← Slot.change_proj hs.choose p hs.choose_spec, (h.submod _).post]

lemma wt_full : h.wt A (aid _) = 0 := by
  rw [← Slot.e_full A, wt_e]
  exact h.refl A

open Row.Proj Bin

private lemma fst {p q : Slot A} (a : p.Apart q) :
    a.sum.proj ≫ₚ .fst (p.like q) = p.proj := Bin.ext (bip.lift_fst ..)

private lemma snd {p q : Slot A} (a : p.Apart q) :
    a.sum.proj ≫ₚ .snd (p.like q) = q.proj := Bin.ext (bip.lift_snd ..)

lemma wt_subadd {p q : Slot A} (a : p.Apart q) :
    h.wt A (p.e + q.e) ≤ h.wt A p.e + h.wt A q.e := by
  rw [← a.e_sum, h.wt_e, h.wt_e, h.wt_e, ← fst a, ← snd a]
  exact h.subadd A _ _


lemma wt_three {p q r : Slot A} (a : p.Apart q) (b : p.Apart r) (c : q.Apart r) :
    h.wt A (p.e + (q.e + r.e)) + h.wt A p.e ≤ h.wt A (p.e + q.e) + h.wt A (p.e + r.e) := by
  have d : p.Apart c.sum := by
    constructor
    · rw [Slot.orthogonal_iff, c.e_sum, Mor.seq_add, Slot.orthogonal_iff.mp a.lr,
        Slot.orthogonal_iff.mp b.lr, add_zero]
    · rw [Slot.orthogonal_iff, c.e_sum, Mor.add_seq, Slot.orthogonal_iff.mp a.rl,
        Slot.orthogonal_iff.mp b.rl, add_zero]
  have e12 : d.sum.proj ≫ₚ take₁₂ (p.like q) (q.like r) = a.sum.proj := by
    apply ext_sum (h := p.like q)
    · erw [assoc, take₁₂, sum_fst, seq_refl, fst d, fst a]
    · erw [assoc, take₁₂, sum_snd, ← assoc, snd d, fst c, snd a]
  have e13 : d.sum.proj ≫ₚ take₁₃ (p.like q) (q.like r) = b.sum.proj := by
    apply ext_sum (h := p.like r)
    · erw [assoc, take₁₃, sum_fst, seq_refl, fst d, fst b]
    · erw [assoc, take₁₃, sum_snd, ← assoc, snd d, snd c, snd b]
  have z := (h.submod _).three (p.like q) (q.like r) d.sum.proj
  erw [fst d, e12, e13] at z
  rw [← c.e_sum, ← d.e_sum, ← a.e_sum, ← b.e_sum, wt_e, wt_e, wt_e, wt_e]
  exact z

/-- Prefix cost per source dimension. -/
def rate (F : Frame A ι) (s : Finset ι) := h.wt A (F.mask s) / A.dim

lemma rate_empty (F : Frame A ι) : h.rate F ∅ = 0 := by
  simp [rate, Frame.mask, h.wt_zero]

lemma rules (F : Frame A ι) : FeeRules (h.rate F) := by
  refine ⟨h.rate_empty F, ?_, ?_⟩
  · rw [rate, Frame.mask, F.total, h.wt_full, zero_div]
  intro _ s t i ht hi
  unfold rate
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right A.dim_pos]
  by_cases e : t = s
  · exact e ▸ le_rfl
  obtain ⟨q, hq⟩ := F.slot (sdiff_nonempty.mpr (fun h => e (Subset.antisymm ht h)))
  have hr : (F.piece i).e = F.mask {i} := by simp [Frame.mask]
  have c := F.apart (disjoint_singleton_left.mpr
    (show i ∉ s \ t from fun h => hi (sdiff_subset h))) hr hq
  have es : F.mask (insert i s) = (F.piece i).e + F.mask s := sum_insert hi
  have hit : i ∉ t := fun h => hi (ht h)
  have et : F.mask (insert i t) = (F.piece i).e + F.mask t := sum_insert hit
  have eq : F.mask s = F.mask t + q.e := by
    rw [hq, add_comm]
    exact (sum_sdiff ht).symm
  rw [es, et, eq]
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simpa [Frame.mask, h.wt_zero] using h.wt_subadd c
  obtain ⟨p, hp⟩ := F.slot hne
  rw [← hp, add_left_comm, add_comm (F.piece i).e p.e]
  exact h.wt_three
    (F.apart (disjoint_singleton_right.mpr hit) hp hr)
    (F.apart (disjoint_sdiff) hp hq) c

def charge (F : Frame A ι) := fee (h.rate F)

lemma charge_nonneg (F : Frame A ι) (v : ι → ℝ) : 0 ≤ h.charge F v :=
  integral_nonneg fun _ => div_nonneg (h.wt_nonneg _) A.dim_pos.le

variable {κ : Type*} [Fintype κ]

lemma wt_mul_full (p : Slot A) :
    h.wt (A * B) (p.mul (.full B)).e = B.dim * h.wt A p.e := by
  rw [wt_e, wt_e]
  change w (p.proj.mul (.refl B)) = _
  rw [h.mul, h.refl, mul_zero, add_zero]

lemma wt_full_mul (p : Slot B) :
    h.wt (A * B) ((Slot.full A).mul p).e = A.dim * h.wt B p.e := by
  rw [wt_e, wt_e]
  change w ((Row.Proj.refl A).mul p.proj) = _
  rw [h.mul, h.refl, mul_zero, zero_add]

lemma cylinder_left (F : Frame A ι) (G : Frame B κ) (s : Finset ι) :
    h.rate (F.mul G) (s ×ˢ univ) = h.rate F s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rate_empty]
  obtain ⟨p, hp⟩ := F.slot hs
  have e : (F.mul G).mask (s ×ˢ univ) = (p.mul (.full B)).e := by
    rw [Slot.e_mul, Slot.e_full, hp]
    exact (F.mask_product G _ _).trans (by rw [show G.mask univ = _ from G.total])
  rw [rate, rate, e, wt_mul_full, hp, Row.dim_mul, mul_comm A.dim, mul_div_mul_left _ _ B.dim_ne_zero]


lemma cylinder_right (F : Frame A ι) (G : Frame B κ) (s : Finset κ) :
    h.rate (F.mul G) (univ ×ˢ s) = h.rate G s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rate_empty]
  obtain ⟨p, hp⟩ := G.slot hs
  have e : (F.mul G).mask (univ ×ˢ s) = ((Slot.full A).mul p).e := by
    rw [Slot.e_mul, Slot.e_full, hp]
    exact (F.mask_product G _ _).trans (by rw [show F.mask univ = _ from F.total])
  rw [rate, rate, e, wt_full_mul, hp, Row.dim_mul, mul_div_mul_left _ _ A.dim_ne_zero]

/-- Subadditive Lovász charge on product split rays. -/
lemma charge_mul (F : Frame A ι) (G : Frame B κ) (u : ι → ℝ) (v : κ → ℝ) :
    h.charge (F.mul G) (fun k => u k.1 + v k.2) ≤ h.charge F u + h.charge G v := by
  refine ((h.rules (F.mul G)).fee_add (fun k => u k.1) (fun k => v k.2)).trans ?_
  have l t : low (fun k : ι × κ => u k.1) t = low u t ×ˢ univ := by ext; simp
  have r t : low (fun k : ι × κ => v k.2) t = univ ×ˢ low v t := by ext; simp
  simp_rw [charge, fee, l, r, cylinder_left, cylinder_right]
  exact le_rfl

end CostRules
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
