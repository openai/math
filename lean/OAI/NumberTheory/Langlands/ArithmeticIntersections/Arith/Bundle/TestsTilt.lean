module

public import OAI.NumberTheory.Langlands.Optimized
public import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

/-!
# Testing finite tilt suprema on a subset

Passing to the closure does not change the testing property:
even with parameters in the closure, the original subset suffices
as test points. In particular it is dense also for degree recovery.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped NNReal

variable {R : Arith} (A : R.Bundle)

/-- Local form of optimization, on a single bundle. -/
@[expose] public def TestsTilt (s : Set A.Cut) : Prop :=
  ∀ {J : CutTilt A.Cut}, J.Uses (· ∈ s) → ∀ {x r : ℝ} {p : A.Cut},
    ↑r < A.payoff J x p → ∃ q ∈ s, ↑r < A.payoff J x q

private theorem approx_bonus (s : Set A.Cut) (J : CutTilt A.Cut) (x : ℝ)
    (h : J.Uses (· ∈ closure s)) (ε : ℝ) (he : 0 < ε) :
    ∃ I : CutTilt A.Cut, I.Uses (· ∈ s) ∧
      ∀ p, |A.bonus J x p - A.bonus I x p| ≤ ε := by
  induction J generalizing ε with
  | nil =>
    exact ⟨[], (fun a ha => by cases ha), fun _ => by rw [sub_self, abs_zero]; exact he.le⟩
  | cons head J ih =>
    obtain ⟨w, q⟩ := head
    obtain ⟨I, hI, hε⟩ := ih (fun a ha => h a (.tail _ ha)) _ (half_pos he)
    have hw : 0 < (w : ℝ) + 1 := by positivity
    obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp (h _ (.head _)) _
      (div_pos (half_pos he) hw)

    refine ⟨(w,p)::I, ?_, fun t => ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact hI a ha
    have ht : |rk (q ⊓ t) - rk (p ⊓ t)| ≤ dist q p := by
      calc
        _ ≤ dist (q ⊓ t) (p ⊓ t) := by rw [dist_eq_rdist]; exact abs_rk_sub_le_rdist ..
        _ ≤ dist (q ⊔ t) (p ⊔ t) + dist (q ⊓ t) (p ⊓ t) :=
          le_add_of_nonneg_left dist_nonneg
        _ ≤ _ := by simpa only [dist_self, add_zero] using dist_sup_add_dist_inf q t p t
    have hlt : (w : ℝ) * dist q p ≤ ε/2 := by
      have hd' : dist q p * (↑w + 1) < ε/2 := (lt_div_iff₀ hw).mp hd
      linarith only [hd', dist_nonneg (x := q) (y := p)]
    rw [bonus_cons, bonus_cons, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg w.coe_nonneg]
    exact (add_le_add ((mul_le_mul_of_nonneg_left ht w.coe_nonneg).trans hlt)
      (hε t)).trans (add_halves ε).le

private theorem payoff_shift {I J : CutTilt A.Cut} {x r r' : ℝ} {p : A.Cut}
    (h : (r : EReal) < A.payoff J x p) (he : A.bonus J x p - A.bonus I x p ≤ r - r') :
    (r' : EReal) < A.payoff I x p := by
  have eq (K) : A.payoff K x p = A.d p + A.bonus K x p := by
    rw [payoff, bonus, EReal.coe_sub, add_sub_assoc]
    rfl
  rw [eq] at h ⊢
  have ht := EReal.add_lt_add_right_coe h (A.bonus I x p - A.bonus J x p)
  rw [add_assoc, ← EReal.coe_add, ← EReal.coe_add, add_sub_cancel] at ht
  exact lt_of_le_of_lt (EReal.coe_le_coe (by linarith only [he])) ht

variable {A} {s : Set A.Cut}

public theorem TestsTilt.tests_closure (h : A.TestsTilt s) {J : CutTilt A.Cut}
    (hJ : J.Uses (· ∈ closure s)) {x r : ℝ} {p}
    (hp : ↑r < A.payoff J x p) : ∃ q ∈ s, ↑r < A.payoff J x q := by
  obtain ⟨t, ht, hp⟩ := EReal.exists_between_coe_real hp
  rw [EReal.coe_lt_coe_iff] at ht
  obtain ⟨I, hI, hi⟩ := A.approx_bonus s J x hJ _ (half_pos (sub_pos.mpr ht))
  have hi' (q) := abs_le.mp (hi q)
  obtain ⟨q, hq, hq'⟩ := h hI (r := (r+t)/2) (A.payoff_shift hp (by linarith [hi' p]))
  exact ⟨q, hq, A.payoff_shift hq' (by linarith [hi' q])⟩

public theorem TestsTilt.closure (h : A.TestsTilt s) : A.TestsTilt (closure s) := by
  intro J hJ x r p hp
  obtain ⟨q, hq, hq'⟩ := h.tests_closure hJ hp
  exact ⟨q, subset_closure hq, hq'⟩

public theorem TestsTilt.recovery [R.Coherent] (h : A.TestsTilt s)
    {p : A.Cut} (hp : p ∈ _root_.closure s) {r : ℝ} (hr : ↑r < A.d p) :
    p ∈ _root_.closure {q ∈ s | (r : EReal) < A.d q} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨c, hc⟩ := Coherent.bounded A
  obtain ⟨n, hn⟩ := exists_nat_gt ((c-r)/ε)
  let x : ℝ≥0 := n
  have hx : c-r < x * ε := by simpa [x] using (div_lt_iff₀ he).mp hn
  have hl : ↑(r + x * rk p : ℝ) < A.payoff [(2*x,p)] x p := by
    rw [payoff_penalty, dist_self, sub_zero, EReal.coe_add]
    exact EReal.add_lt_add_right_coe hr _
  obtain ⟨q, hq, hq'⟩ := h.tests_closure (by
    intro a ha; obtain rfl := List.mem_singleton.mp ha; exact hp) hl
  rw [payoff_penalty] at hq'
  have hq'' := EReal.sub_lt_of_lt_add hq'
  rw [← EReal.coe_sub] at hq''
  refine ⟨q, ⟨hq, lt_of_le_of_lt (EReal.coe_le_coe ?_) hq''⟩, ?_⟩
  · linarith only [mul_nonneg x.coe_nonneg (dist_nonneg (x := p) (y := q))]
  · by_contra! hd
    have h₁ := EReal.coe_lt_coe_iff.mp (hq''.trans_le (hc q))
    linarith only [hx, h₁, mul_le_mul_of_nonneg_left hd x.coe_nonneg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
