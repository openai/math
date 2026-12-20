module

public import OAI.NumberTheory.BSD.C14.Compare.Signal
public import OAI.NumberTheory.BSD.C14.Cost.Link
import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.ShaFiniteness.Flags.Spread
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Bounding a flag cost by samples

Purse cost is a layer integral of a 1-Lipschitz charge. Subtract
it from flag length for a monotone layer integrand, estimated by
Riemann sum. This lets us bound cost just from tests at mesh levels
(no monotonicity of the test lifts needed).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Compare

open ShaFiniteness HeckeWeil.AR MeasureTheory
open Finset (range)

section

variable {σ : Type*} {B : Bank σ} {p : Purse B} {x : B.X} {d : ℝ} {n : ℕ}

private lemma positive_spread {X : Type*} [Flags X] {x : X} {b : ℝ} {q : Obj X → ℝ}
    (hb : 0 ≤ b) (hx : InCap 0 b x) (h : q ⊥ = 0) :
    spread q x = ∫ t in (0:ℝ)..b, q (cut x t) := by
  rw [spread, intervalIntegral.integral_of_le hb, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  rcases le_or_gt t 0 with ht|ht
  · simp [layer, ht, hx.cut_top ht, ht.not_gt]
  rcases le_or_gt t b with hu|hu
  · simp [layer, ht.not_ge, ht, hu]
  · simp [layer, ht.not_ge, hx.cut_bot hu, h, hu.not_ge]

lemma mesh_cost (hp : p.Sound) (hd : 0 ≤ d) (hx : InCap 0 (tick d n) x) :
    p.cost x ≤ len x + d -
      ∑ i ∈ range n, d * (len (cut x (tick d i)) - p.weigh (cut x (tick d i))) := by
  have bot := hp.weigh_neutral B.neutral.bot_mem
  have top := hp.weigh_neutral B.neutral.top_mem
  let g (U : B.L) := len U - p.weigh U
  have mono : Monotone g := by
    intro U V h
    have h' := (le_abs_self _).trans (hp.weigh_lip V U)
    rw [dist_eq_d1, d1_eq, gap_of_le h, add_zero, gap_eq, inf_eq_right.mpr h] at h'
    dsimp [g]
    linarith only [h']
  let r := fun t => g (cut x t)
  have hr : Antitone r := mono.comp_antitone (antitone_cut x)
  have hr₀ : r (tick d 0) = 1 := by
    simp only [r, g, tick_zero, hx.cut_top le_rfl, top, sub_zero]
    exact B.total_eq
  have hr₁ : 0 ≤ r (tick d n) :=
    (show g ⊥ = 0 by simp [g, bot]).ge.trans (mono bot_le)
  have hl : Antitone (fun t => len (cut x t)) :=
    fun _ _ h => len_mono (antitone_cut x h)
  have hcost : p.cost x = len x - ∫ t in (0:ℝ)..tick d n, r t := by
    rw [Purse.cost, ← spread_len,
        positive_spread (tick_nn hd n) hx bot,
        positive_spread (tick_nn hd n) hx len_bot,
        ← intervalIntegral.integral_sub hl.intervalIntegrable hr.intervalIntegrable]
    simp [r, g]
  change _ ≤ _ - ∑ i ∈ range n, d * r (tick d i)
  cash only [hcost, hd, hr₀, hr₁, sum_right_le hd hr n, sum_delta n d (fun i => r (tick d i))]

/-- Scalar endgame after producing test lifts of length l and expenditure c. -/
lemma mesh_finish (hp : p.Sound) (hd : 0 ≤ d) (hx : InCap 0 (tick d n) x)
    {T m ρ θ mean L fee err : ℝ} (hT : 0 < T) (hm : 0 < m) (hρ : 0 < ρ)
    (hxlen : len x = mean + m * θ) (l c : ℕ → ℝ)
    (hl : ∑ i ∈ range n, l i = ρ * mean + L)
    (hc : ∑ i ∈ range n, c i ≤ fee + err * (ρ * m))
    (h : ∀ i ∈ range n, T * l i - 2 * c i ≤ T * (ρ * d) *
      (len (cut x (tick d i)) - p.weigh (cut x (tick d i)))) :
    p.cost x / m ≤ 2 / T * (fee / (ρ * m) + err) + θ - L / (ρ * m) + d / m := by
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hl] at hsum
  have g := mesh_cost hp hd hx
  rw [← Finset.mul_sum, hxlen] at g
  field_simp
  linear_combination hsum + 2 * hc + T * ρ * g

end

open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor]

/-- Test lifts certificate: cost bounded by fee plus allowed error rate,
and recovered total length. For the comparison, C is the tape at width d,
x the target. -/
def Tests (v : A.Place) (T d : ℝ) (C : A.Bundle) (x : F C.DCut)
    (length bound : ℝ) : Prop :=
  ∃ (n : ℕ) (Y : ℕ → C.DCut),
    InCap 0 (tick d n) x ∧
    (∀ i ∈ range n, C.DGood (Y i)) ∧
    ∑ i ∈ range n, len (Y i) = length ∧
    ∑ i ∈ range n, (C.fee (Y i) +
      gap (v.dspec T C (Y i)) (v.dspec T C (cut x (tick d i)))) ≤ bound

variable [A.TorsionComplete] {v : A.Place} {T : ℝ} {C : A.Bundle}
  {w : Word A} {K : Frames w} {p : Purse K.B}
  {N : Sites A}

private lemma credit_weigh (hp : K.Lifted v T p) (e : K.Frame C N)
    {Y : C.DCut} (hy : C.DGood Y) (D : C.DCut) :
    T * len Y - 2 * (C.fee Y + gap (v.dspec T C Y) (v.dspec T C D)) ≤
      T * C.rank * (len (e.send D) - p.weigh (e.send D)) := by
  rw [hp.weigh_send, e.len_send, liftPrice, mul_sub,
      ← mul_assoc, mul_inv_cancel_right₀ e.pos.ne']
  have hd := mul_liftCost_le v hp.pos e.pos (v.dspec T C D) hy
  rw [dist_eq_d1 (v.dspec T C Y), d1_eq, gap_eq, gap_eq, inf_comm _ (v.dspec T C Y),
      v.len_dspec, v.len_dspec, max_eq_left hp.pos.le] at hd
  rw [gap_eq, v.len_dspec, max_eq_left hp.pos.le]
  linarith only [hd]

lemma Tests.pay {d m ρ θ mean L fee err : ℝ} {x : F C.DCut}
    (tests : Tests v T d C x (ρ * mean + L) (fee + err * (ρ * m)))
    (hp : K.Lifted v T p) (e : K.Frame C N)
    (hd : 0 ≤ d) (hm : 0 < m) (hρ : 0 < ρ) (hc : C.rank = ρ * d)
    (hx : len (e.lift x) = mean + m * θ) :
    p.cost (e.lift x) / m ≤ 2 / T * (fee / (ρ * m) + err) + θ - L / (ρ * m) + d / m := by
  obtain ⟨n, Y, cap, good, length, budget⟩ := tests
  refine mesh_finish hp.sound hd (n:=n) ?_ hp.pos hm hρ hx _ _ length budget ?_
  · exact ⟨(e.lift_anchor _).ge.trans (e.lift_mono cap.1),
      (e.lift_mono cap.2).trans_eq (e.lift_anchor _)⟩
  · intro i hi
    rw [e.cut_lift, ← hc]
    exact credit_weigh hp e (good i hi) _

end OAI.NumberTheory.BSD.C14.Compare
