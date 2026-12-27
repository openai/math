module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Prob
public import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol

open Finset
open scoped Classical

variable {α β O : Type} [LinearOrder O]

lemma iInf_rel {ι : Sort*} {y : ι → Setoid α} {x z : α} :
    (⨅ i, y i) x z ↔ ∀ i, (y i) x z := by
  change (sInf (Set.range y)) x z ↔ _
  simp [Setoid.sInf_iff]

def preRead (y : O → Setoid α) (o : O) : Setoid α :=
  ⨅ j, ⨅ _ : j < o, y j

lemma preRead_iff {y : O → Setoid α} {o : O} {x z : α} :
    (preRead y o) x z ↔ ∀ j < o, (y j) x z := by
  unfold preRead
  simp only [iInf_rel]

namespace Dist

variable [Fintype α] [Fintype β] (p : Dist α)

def cost (H : Setoid α) : ℝ :=
  p.avg fun x => -Real.log (p.pr fun z => H z x)

def fee (H y : Setoid α) : ℝ :=
  p.cost (H ⊓ y) - p.cost H

def debit (y : O → Setoid α) (o : O) : ℝ :=
  p.fee (preRead y o) (y o)

include p in
lemma live : Nonempty α := by
  cases isEmpty_or_nonempty α
  · have := p.total; simp at this
  · assumption

lemma pr_class_pos (H : Setoid α) (x : α) : 0 < p.pr fun z => H z x :=
  p.pr_pos x (H.refl' x)

lemma avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos x).le

lemma cost_anti : Antitone p.cost :=
  fun _ _ h => p.avg_mono fun _ =>
    neg_le_neg (Real.log_le_log (p.pr_class_pos ..) (p.pr_mono fun _ e => h e))

lemma cost_top : p.cost ⊤ = 0 := by
  change p.avg (fun _ => -Real.log (p.pr fun _ => True)) = _
  simp [avg_const]

lemma cost_nonneg (H : Setoid α) : 0 ≤ p.cost H :=
  p.cost_top.ge.trans (p.cost_anti le_top)

lemma fee_nonneg (H y : Setoid α) : 0 ≤ p.fee H y :=
  sub_nonneg.mpr (p.cost_anti inf_le_left)

lemma cost_bot : p.cost ⊥ = entropy p.mass := by
  change p.avg (fun x => -Real.log (p.pr (· = x))) = _
  simp [avg, entropy]

def uniform (α : Type) [Fintype α] [Nonempty α] : Dist α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  pos _ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by simp

lemma uniform_cost (α : Type) [Fintype α] [Nonempty α] :
    (uniform α).cost ⊥ = Real.log (Fintype.card α) := by
  rw [cost_bot]
  change (uniform α).avg (fun _ => -Real.log (Fintype.card α : ℝ)⁻¹) = _
  rw [avg_const, Real.log_inv, neg_neg]

lemma sum_debit [Fintype O] (y : O → Setoid α) :
    ∑ o, p.debit y o = p.cost (⨅ o, y o) := by
  suffices ∀ s : Finset O, (∀ j ∈ s, ∀ i < j, i ∈ s) →
      ∑ o ∈ s, p.debit y o = p.cost (⨅ o ∈ s, y o) by
    simpa using this univ (by simp)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp [cost_top]
  | insert a s h ih =>
    intro hs
    have e (i : O) : i < a ↔ i ∈ s :=
      ⟨fun hi => (mem_insert.mp (hs _ (mem_insert_self ..) i hi)).resolve_left hi.ne,
       h _⟩
    rw [sum_insert (by simpa using (e a).not.mp (lt_irrefl a)),
      ih (fun j hj i hi => (e i).mp (hi.trans (h _ hj))),
      Finset.iInf_insert, inf_comm, debit, fee, preRead]
    simp_rw [e]
    exact sub_add_cancel ..

lemma avg_map (f : α → β) (q : Dist β)
    (h : ∀ b, p.pr (fun x => f x = b) = q.mass b)
    (g : β → ℝ) : p.avg (fun x => g (f x)) = q.avg g := by
  unfold avg
  simp_rw [← h, pr, event, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [ite_mul]

lemma pi_cost {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Type} [∀ i, Fintype (X i)] (P : ∀ i, Dist (X i)) :
    (pi P).cost ⊥ = ∑ i, (P i).cost ⊥ := by
  let score i x := -Real.log ((P i).mass x)
  have log (x) : -Real.log ((pi P).mass x) = ∑ i, score i (x i) := by
    change -Real.log (∏ _, _) = _
    rw [Real.log_prod (by exact fun _ _ => (pos _ _).ne'), ← sum_neg_distrib]
  simp_rw [cost_bot]
  change (pi P).avg (fun x => -Real.log _) = _
  simp_rw [log, avg_sum]
  refine sum_congr rfl fun i _ =>
    avg_map (pi P) (fun x => x i) (P i)
      (fun b => (pr_apply P i (· = b)).trans (pr_single ..)) (score i)

private lemma ratio (q : Dist β) (H : Setoid α) (f : α → β) :
    p.avg (fun x => q.mass (f x) *
      (p.pr (fun z => H z x) / p.pr (fun z => (H ⊓ Setoid.ker f) z x))) ≤ 1 := by
  let d x := p.pr (fun z => (H ⊓ Setoid.ker f) z x)
  let P z b x := H z x ∧ f x = b
  have key z b :
      (∑ x, if P z b x then p.mass x / d x else 0) ≤ 1 := by
    let c := p.pr (P z b)
    have e : c / c ≤ 1 := by
      by_cases h : c = 0
      · simp [h]
      · exact (div_self h).le
    refine le_trans (le_of_eq ?_) e
    change _ = (∑ _, _) / c
    rw [Finset.sum_div]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : P z b x
    · have de : d x = c := by
        refine p.pr_congr fun y => ?_
        change (H y x ∧ f y = f x) ↔ H z y ∧ f y = b
        rw [h.2]
        exact and_congr
          ⟨fun a => H.trans' h.1 (H.symm' a),
            fun a => H.trans' (H.symm' a) h.1⟩ Iff.rfl
      rw [_root_.ite_eq_left h, _root_.ite_eq_left h, de]
    · rw [_root_.ite_eq_right h, _root_.ite_eq_right h, zero_div]
  calc
    _ = p.avg (fun z => q.avg fun b => ∑ x, if P z b x then p.mass x / d x else 0) := by
      change p.avg (fun x => _ * ((∑ _, _) / d x)) = _
      unfold avg
      simp_rw [Finset.sum_div, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : H z x
      · simp [P, h, mul_ite]
        ring
      · simp [P, h]
    _ ≤ p.avg (fun _ => 1) := p.avg_mono fun z => (q.avg_mono (key z)).trans_eq (q.avg_const 1)
    _ = _ := p.avg_const _

lemma fee_le_avg (q : Dist β) (f : α → β) (H : Setoid α) :
    p.fee H (Setoid.ker f) ≤ p.avg (fun x => -Real.log (q.mass (f x))) := by
  apply sub_nonpos.mp
  rw [fee, cost, cost, ← avg_sub, ← avg_sub]
  have h := sub_nonpos.mpr ((p.ratio q H f).trans_eq (p.avg_const 1).symm)
  rw [← avg_sub] at h
  refine le_trans (p.avg_mono fun x => ?_) h
  rw [neg_sub_neg, sub_neg_eq_add, add_comm, ← Real.log_div, ← Real.log_mul]
  · exact Real.log_le_sub_one_of_pos (mul_pos (q.pos _) (div_pos (p.pr_class_pos ..)
      (p.pr_class_pos ..)))
  · exact (q.pos _).ne'
  · exact (div_pos (p.pr_class_pos ..) (p.pr_class_pos ..)).ne'
  · exact (p.pr_class_pos ..).ne'
  · exact (p.pr_class_pos ..).ne'

/-- Capacity bound conditional on the prior history H (so the same
encoding can be reused for distinct histories). -/
lemma fee_le_log {H y : Setoid α} (f : α → β) (hf : H ⊓ Setoid.ker f ≤ y) :
    p.fee H y ≤ Real.log (Fintype.card β) := by
  have : Nonempty β := p.live.map f
  calc
    _ ≤ p.fee H (Setoid.ker f) :=
      sub_le_sub (p.cost_anti (le_inf inf_le_left hf)) le_rfl
    _ ≤ _ := by simpa only [uniform, Real.log_inv, neg_neg, avg_const] using
      p.fee_le_avg (uniform β) f H

end Dist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
