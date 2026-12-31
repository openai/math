module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Tests
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Thin

/-! Jointly injective maps detect small vectors up to cost. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)
variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
variable (B : ∀ i, ACloud E (Y i)) (f : ∀ i, A.tame →ₗ[E.R] (B i).tame)

theorem joint_small (hf : A.rank ≠ ∞)
    (inj : ∀ x, (∀ i, f i x = 0) → x = 0)
    {r : ℝ≥0} (hr : 0 < r) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (s : Finset ι) (δ : ℝ≥0), 0 < δ ∧
      ∀ x : A.tame, (x:X) ∈ A.ball 1 →
        (∀ i ∈ s, (f i x:Y i) ∈ (B i).ball δ) →
        A.fee x r < c := by
  classical
  let K (z : Finset ι × {d : ℝ≥0 // 0 < d}) :=
    A.ball 1 ∩ {x | ∀ i : z.1, ∃ h : x ∈ A.tame,
      (f i ⟨x,h⟩:Y i) ∈ (B i).ball z.2}
  have kc z : E.Compact (K z) :=
    A.compact_criterion _ (A.compact _) _ fun i =>
      A.compact_linearTest _ _ ((B i).compact _) _
  have down (z z') (hs : z.1 ⊆ z'.1) (hd : z'.2 ≤ z.2) : K z' ⊆ K z := by
    rintro x ⟨hx,w⟩
    refine ⟨hx,fun i => ?_⟩
    obtain ⟨u,h⟩ := w ⟨i,hs i.property⟩
    exact ⟨u,(B i).mono hd h⟩
  have kd : Directed (· ⊇ ·) K := fun z z' =>
    ⟨(z.1 ∪ z'.1, min z.2 z'.2),down _ _ Finset.subset_union_left (min_le_left ..),
      down _ _ Finset.subset_union_right (min_le_right ..)⟩
  let : Nonempty {d : ℝ≥0 // 0 < d} := ⟨1,zero_lt_one⟩
  have kt : (⋂ z, K z) = {0} := by
    ext x
    constructor
    · intro w
      have hx := A.bounded (mem_iInter.mp w (Classical.arbitrary _)).1
      change x = 0
      refine congrArg Subtype.val (inj ⟨x,hx⟩ fun i => ?_)
      apply Subtype.ext
      change _ = (0 : Y i)
      rw [← mem_singleton_iff, ← (B i).sep]
      refine (B i).right fun t ht => ?_
      obtain ⟨_,h⟩ := (mem_iInter.mp w ({i},⟨t,ht⟩)).2 ⟨i,by simp⟩
      exact h
    · rintro rfl
      refine mem_iInter.mpr fun z => ⟨A.zero _, fun i => ⟨A.tame.zero_mem, ?_⟩⟩
      change (f i 0:Y i) ∈ (B i).ball _
      rw [map_zero]
      exact (B i).zero _
  obtain ⟨z,w⟩ := A.thin hf kd kc (fun _ => inter_subset_left) kt hr hc
  refine ⟨z.1,z.2,z.2.property,fun x hx h => ?_⟩
  have : (x:X) ∈ K z := ⟨hx,fun i => ⟨x.property,h i i.property⟩⟩
  exact (E.le_h this _).trans_lt w

theorem joint_decay (hf : A.rank ≠ ∞)
    (inj : ∀ x, (∀ i, f i x = 0) → x = 0)
    {r : ℝ≥0} (hr : 0 < r) (hs : r ≤ 1) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (s : Finset ι) (δ : ℝ≥0), 0 < δ ∧
      ∀ (n : ℕ) (x : A.tame), (x:X) ∈ A.ball 1 →
        (∀ i ∈ s, (f i x:Y i) ∈ (B i).ball (δ*r^n)) →
        A.fee x (r^n) ≤ n * c := by
  obtain ⟨s,d,hd,h⟩ := A.joint_small B f hf inj hr hc
  refine ⟨s,d,hd, fun n => ?_⟩
  induction n with
  | zero =>
    intro x hx _
    simp [A.fee_free hx]
  | succ n ih =>
    intro x hx hw
    have cheap : A.fee x r ≤ c :=
      (h x hx fun i hi =>
        (B i).mono (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs)) (hw i hi)).le
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ c]
    refine E.payBind cheap fun m hm => ?_
    let y := E.of m • x
    suffices A.fee y (r^(n+1)) ≤ n*c by
      simp only [mul_smul]
      exact this
    rw [← A.fee_scale y (inv_pos.mpr hr), pow_succ', inv_mul_cancel_left₀ hr.ne']
    refine ih _ ?_ ?_
    · simpa only [inv_mul_cancel₀ hr.ne'] using
        (A.act_mem_iff (inv_pos.mpr hr) y r).mpr hm
    · intro i hi
      rw [A.map_act (B i), show d*r^n = r⁻¹ * (d*r^(n+1)) by
        rw [pow_succ', mul_left_comm d, inv_mul_cancel_left₀ hr.ne'],
        (B i).act_mem_iff (inv_pos.mpr hr)]
      dsimp only [y]
      rw [(f i).map_smul]
      exact (B i).stable _ _ (hw i hi)

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
