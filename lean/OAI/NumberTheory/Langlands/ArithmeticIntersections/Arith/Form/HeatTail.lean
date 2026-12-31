module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.QuotientDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Vanishing-codimension tails
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open Filter Topology
open scoped Ac

variable {R : Arith} {X : R.G}

private lemma tail (f : Mor X X) (U : ℕ → Sb X) (hm : Monotone U)
    (hs : ∀ n, U (n+1) = f.pull (U n)) :
    Tendsto (fun n => f.range ⊔ U n) atTop (𝓝 ⊤) := by
  let L := len R.G
  let r n := L.sb (U n)
  have hr : Tendsto r atTop (𝓝 (⨆ n, r n)) :=
    tendsto_atTop_ciSup (fun _ _ h => L.sb_mono (hm h))
      ⟨L X, by rintro _ ⟨n,rfl⟩; exact L.sb_le _⟩
  have hd := (hr.comp (tendsto_add_atTop_nat 1)).sub hr
  rw [sub_self] at hd
  refine tendsto_iff_dist_tendsto_zero.mpr (hd.congr (fun n => ?_))
  dsimp only [Function.comp_apply,r]
  rw [hs,L.sb_pull,Sb.dist_eq,Length.sbDist,sup_top_eq,inf_top_eq,Length.sb_top]
  change _ = L X - L.sb _
  rw [sup_comm]
  have h : L.sb f.ker + L.sb f.range = L X := L.ker_add_rk f
  linarith [L.modular (U n) f.range]

variable [R.Coherent]

private lemma endgame (A : Form X) (U : ℕ → Sb X)
    (h : Tendsto U atTop (𝓝 ⊤)) (hr : ∀ n, A.Rational (U n))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, -ε ≤ A.outDeg (U n) := by
  have t : A.d ⊤ < ↑(A.deg + ε) := by rw [d_top]; exact_mod_cast lt_add_of_pos_right _ he
  filter_upwards [h.eventually (Coherent.usc A.rep ⊤ _ t)] with n hn
  change A.d (U n) < ↑(A.deg + ε) at hn
  rw [← EReal.coe_toReal (A.d_ne_top _) (d_ne_bot.mpr (hr n)), EReal.coe_lt_coe_iff] at hn
  unfold outDeg; linarith

private lemma window (A : Form X) (U : ℕ → Sb X) (hr : ∀ n, A.Rational (U n))
    (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, A.outDeg (U n) - A.outDeg (U (n+1)) ≤ ε := by
  let r n := A.outDeg (U (N+n))
  have hb : BddBelow (Set.range r) := by
    obtain ⟨b,hb⟩ := Coherent.bounded A.rep
    refine ⟨A.deg - b, ?_⟩
    rintro _ ⟨n,rfl⟩
    apply sub_le_sub le_rfl
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal (A.d_ne_top _) (d_ne_bot.mpr (hr _))]
    exact hb _
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt (f := r) (lt_add_of_pos_right _ he)
  refine ⟨N+n, Nat.le_add_right .., ?_⟩
  rw [Nat.add_assoc]
  change r n - r (n+1) ≤ _
  linarith [ciInf_le hb (n+1)]

/-- If f carries one enlargement A of L into another B, then on passing
to quotient by kernel of high f-power the degree gain of A can asymptotically
cost no more than B on the parent. -/
lemma tail_bound {L A B : Form X} (ha : L ≤ A) (hb : L ≤ B) {f : Mor X X}
    (hf : A.Integral B f) (U : ℕ → Sb X) (hm : Monotone U)
    (hs : ∀ n, U (n+1) = f.pull (U n)) (hr : ∀ n, L.Rational (U n))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, A.outDeg (U n) - L.outDeg (U n) ≤ B.deg - L.deg + ε := by
  have step n := hf.outDeg_pull ((rational_iff_of_le hb _).mp (hr n))
  obtain ⟨N,h⟩ := eventually_atTop.1
    (endgame B _ (tail f U hm hs) (fun n => (step n).1) (ε/2) (half_pos he))
  obtain ⟨n,hn,w⟩ := window L U hr (ε/2) (half_pos he) N
  filter_upwards [eventually_ge_atTop (n+1)] with m hm'
  refine (outDeg_diff_anti ha (hr _) (hr _) (hm hm')).trans ?_
  have j := (step n).2
  rw [← hs] at j
  linarith [h n hn, outDeg_diff_le hb (hr n)]
