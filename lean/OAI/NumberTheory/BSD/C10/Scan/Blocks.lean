module

public import OAI.NumberTheory.BSD.C11.D.Display.Blocks
public import OAI.NumberTheory.BSD.C10.Scan.On
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Pressure on blocks

Grading the targets along a splitting decomposition does not decrease
pressure. If the targets are already split, pressure adds over blocks.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L ι : Type*} [RankLat L] [Fintype ι]
  {D : Degree L} {b : Blocks L ι} {x y : L}

namespace Penalty

lemma sum_commute_univ {A : Type*} (p : Penalty A) (f : ι → A → ℝ) :
    p.sum (fun a => ∑ i, f i a) = ∑ i, p.sum (f i) := by
  simp_rw [sum_eq_sum_idx, Finset.mul_sum]
  exact Finset.sum_comm

variable (p : Penalty L)

lemma cost_blocks (hp : ∀ y ∈ p, b.Split y) (hx : b.Split x) :
    p.cost x = ∑ i, p.cost (b.block i ⊓ x) := by
  unfold cost
  rw [← sum_commute_univ]
  refine p.sum_congr fun y hy => ?_
  rw [hx.gap_eq (hp y hy)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gap_eq, gap_eq, ← inf_assoc, inf_eq_left.mpr inf_le_left]

lemma cost_grade [LinearOrder ι] (b : Blocks L ι) (x) :
    (p.push b.grade).cost (b.grade x) ≤ p.cost x := by
  rw [push_cost, cost]
  exact p.sum_mono fun y _ => b.gap_grade x y

end Penalty

namespace Degree.SplitsBlocks

variable (h : D.SplitsBlocks b)
include h

lemma penalize {p : Penalty L} (hp : ∀ y ∈ p, b.Split y) :
    (D.penalize p).SplitsBlocks b := by
  refine ⟨h.reg, ?_⟩
  simp_rw [D.d_penalize D.reg_top, D.d_penalize (h.reg _), Finset.sum_sub_distrib]
  rw [h.top, p.cost_blocks hp b.split_top]
  simp

lemma pressureOn_grade [LinearOrder ι] (y t p) :
    D.pressureOn y t p ≤ D.pressureOn (b.grade y) t (p.push b.grade) := by
  refine D.pressureOn_le fun x hx hxy => le_trans ?_ <|
    D.le_pressureOn (h.reg_grade hx) (b.mono_grade hxy) _ _
  rw [b.len_grade]
  exact sub_le_sub (add_le_add (h.le_grade hx) le_rfl) (p.cost_grade b x)

omit h in
private lemma sum_callBetween_le {lo hi : ι → L} {t s : ℝ}
    (hr : ∀ i, D.reg (lo i)) (hle : ∀ i, lo i ≤ hi i)
    (hs : ∀ a : ι → L, (∀ i, D.reg (a i)) → (∀ i, lo i ≤ a i) → (∀ i, a i ≤ hi i) →
      ∑ i, (D.d (a i) - D.d (lo i) - t * (len (a i) - len (lo i))) ≤ s) :
    ∑ i, D.callBetween (lo i) (hi i) t ≤ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hδ : 0 < δ := by cash
  have h (i) : ∃ x, D.reg x ∧ lo i ≤ x ∧ x ≤ hi i ∧
      D.callBetween (lo i) (hi i) t ≤
        D.d x - D.d (lo i) - t * (len x - len (lo i)) + δ := by
    by_contra! hh
    have h' : D.callBetween (lo i) (hi i) t ≤ D.callBetween (lo i) (hi i) t - δ :=
      D.callBetween_le (hr i) (hle i) fun x hx ha hb =>
        le_sub_iff_add_le.mpr (hh x hx ha hb).le
    cash -zeta only [hδ, h']
  choose a hra ha hb hc using h
  refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact add_le_add (hs a hra ha hb) (by cash only [hn, hε])

lemma callBetween_eq_sum (rx : D.reg x) (hle : x ≤ y)
    (hx : b.Split x) (hy : b.Split y) (t) :
    D.callBetween x y t =
      ∑ i, D.callBetween (b.block i ⊓ x) (b.block i ⊓ y) t := by
  apply le_antisymm
  · let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    apply D.callBetween_le rx hle
    intro z hz hxz hzy
    have lo : x ≤ b.grade z := hx.grade.ge.trans (b.mono_grade hxz)
    have hi : b.grade z ≤ y := (b.mono_grade hzy).trans hy.grade.le
    refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
      D.le_callBetween (h.reg_piece hz i) (inf_le_inf_left _ lo) (inf_le_inf_left _ hi) _)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h.d_split rx hx,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← hx.len_eq,
      ← (b.split_grade z).len_eq, b.len_grade]
    exact sub_le_sub (sub_le_sub (h.le_sum_grade hz) le_rfl) le_rfl
  · apply sum_callBetween_le (fun i => D.reg_inf (h.reg i) rx)
      (fun _ => inf_le_inf_left _ hle)
    intro a ra ha hb
    have he (i) := (hb i).trans inf_le_left
    have lo : x ≤ ⨆ i, a i := by
      rw [← hx]
      exact iSup_mono ha
    have hi : (⨆ i, a i) ≤ y := iSup_le fun i => (hb i).trans inf_le_right
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h.d_split rx hx,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← hx.len_eq, ← b.len_iSup he, ← h.d_iSup ra he]
    exact D.le_callBetween (reg_iSup ra) lo hi t

lemma callOn_eq_sum (hy : b.Split y) (t) :
    D.callOn y t = ∑ i, D.callOn (b.block i ⊓ y) t := by
  simpa using h.callBetween_eq_sum D.reg_bot bot_le b.split_bot hy t

lemma call_eq_sum (t) : D.call t = ∑ i, D.callOn (b.block i) t := by
  simpa using h.callOn_eq_sum b.split_top t

variable {p : Penalty L}

lemma pressureBetween_eq_sum (rx : D.reg x) (hle : x ≤ y)
    (hx : b.Split x) (hy : b.Split y) (hp : ∀ z ∈ p, b.Split z) (t) :
    D.pressureBetween x y t p =
      ∑ i, D.pressureBetween (b.block i ⊓ x) (b.block i ⊓ y) t p :=
  (h.penalize hp).callBetween_eq_sum rx hle hx hy (-t)

lemma pressureOn_eq_sum (hy : b.Split y) (hp : ∀ z ∈ p, b.Split z) (t) :
    D.pressureOn y t p = ∑ i, D.pressureOn (b.block i ⊓ y) t p :=
  (h.penalize hp).callOn_eq_sum hy (-t)

lemma pressure_eq_sum (hp : ∀ z ∈ p, b.Split z) (t) :
    D.pressure t p = ∑ i, D.pressureOn (b.block i) t p :=
  (h.penalize hp).call_eq_sum (-t)

end Degree.SplitsBlocks
end OAI.NumberTheory.BSD
