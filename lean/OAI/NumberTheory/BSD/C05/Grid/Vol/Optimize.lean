module

public import OAI.NumberTheory.BSD.C05.Grid.Vol.API
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Light
import OAI.NumberTheory.BSD.C05.Grid.Vol.Workspace
import OAI.NumberTheory.BSD.C05.Grid.Vol.Numeric
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# Volume optimization

States are feasible workspace diagrams with a successful probe (meaning,
one satisfying the *upper* bound on every panel). Objective

    probe score + reading(T^4) - 1.

This inherits a mixing inequality from both summands, even when
one daughter has mass zero. The finite optimization in Numeric,
together with availability of seeds and the mixing inequality,
gives the stability for Ready.trial; score upper bound gives the
strict reading gap.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness

section Score

variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg}

private def payoff (q : Probe) (P : GD M k panelDot) : ℝ :=
  q.score P.d P.m

private lemma payoff_eq (q : Probe) {P : GD M k panelDot} (h : 0 < P.m) :
    payoff q P = (q.test.vol P.d q.width / P.m - q.fee) * q.rate := by
  rw [payoff, Probe.score, sub_div,mul_div_cancel_left₀ _ h.ne']

private lemma payoff_mul (q : Probe) (P : GD M k panelDot) :
    payoff q P * P.m =
      (q.test.vol P.d q.width / P.m - q.fee) * q.rate * P.m := by
  rcases P.m_nn.eq_or_lt with h|h
  · rw [← h, mul_zero, mul_zero]
  · rw [payoff_eq _ h]

private lemma payoff_le {X Y Z : GD M k panelDot} {c} (h : GD.Mix c X Y Z) (q : Probe) :
    payoff q X ≤ c * payoff q Y + (1-c) * payoff q Z := by
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.test q.test q.width) q.rate_nonneg) X.m_nn
  apply h.ineq
  rw [payoff_mul,payoff_mul,payoff_mul]
  -- multiply right fee-adjusted values by masses c*X.m, (1-c)*X.m
  conv_rhs =>
    lhs; rhs; rw [h.left]
  conv_rhs =>
    rhs; rhs; rw [h.right]
  linear_combination hm

variable [C.Full] [Light] [CanSplit]
variable {W : Type} [Finite W] (q : Probe) {X : GD M k (dot (Deck W))}

private lemma earnings (h : 0 < X.m) (u : Spot (Ax W)) :
    payoff q (X.panel .base) = payoff q (X.panel u) := by
  rw [payoff_eq _ ((X.panel_pos_iff .base).mpr h),
    payoff_eq _ ((X.panel_pos_iff u).mpr h), X.panel_test .base u]

omit [Light] in
private lemma freq (u : Spot (Ax W)) (V) :
    q.freq (X.panel u).d (X.panel u).m V = (X.line u).rel V := by
  let z : Spot Probe.Line := ⟨_,q.isPoint,0⟩
  change ((X.panel u).atSpot Probe.split_joinPair z).rel V = _
  rw [GD.line,GD.at_rel,GD.at_rel]

end Score

variable {C : Stage} [C.Tensor]
variable {b : Type} [Fintype b]

private structure State (M : MarkAlg) (k : C.KLin Kalg) (Y : Pad b C) where
  W : Type
  [fin : Finite W]
  X : GD M k.toScalars (dot (Deck W))
  feasible : X.Feasible Y
  q : Probe
  ok : q.OK M k.toScalars

attribute [local instance] State.fin

variable {M : MarkAlg} {k : C.KLin Kalg} {Y : Pad b C}

private def size (s : State M k Y) : ℕ := Nat.card s.W

variable [C.Full] [CanSplit]

private def read (s : State M k Y) : ℚ → ℝ := s.X.reading

private def score (x : ℚ) (s : State M k Y) : ℝ :=
  payoff s.q (s.X.panel .base) + s.X.reading x - 1

variable [Light]

private lemma bad {s : State M k Y} (h : ¬ 0 < s.X.m) {x : ℚ} (hx : 0 < x) :
    score x s ≤ 0 := by
  let P := s.X.panel .base
  have hp : P.m = 0 :=
    (not_lt.mp ((s.X.panel_pos_iff .base).not.mpr h)).antisymm P.m_nn
  have : payoff s.q P = 0 := by simp [payoff, Probe.score,hp]
  exact sub_nonpos.mpr (by rw [this,zero_add]; exact s.X.reading_le hx)

private lemma score_diff {s : State M k Y} (h : 0 < s.X.m) (x : ℚ) :
    score x s ≤ s.X.reading x - s.X.reading 1 := by
  have hm := s.ok _ _ (s.X.panel .base).good ((s.X.panel_pos_iff _).mpr h)
  rw [freq, ← s.X.reading_one .base] at hm
  cash only [hm] unfold [score,payoff]

private lemma score_le {x : ℚ} (hx : 0 < x) (s : State M k Y) :
    score x s ≤ 1 := by
  by_cases h : 0 < s.X.m
  · exact (score_diff h x).trans ((sub_le_self _ (s.X.reading_nn one_pos)).trans (s.X.reading_le hx))
  exact (bad h hx).trans zero_le_one

private lemma high {T : ℚ} (ht : 0 < T) {ε : ℝ} (n : ℕ)
    (h : HasSeed M k.toScalars Y T ε n) :
    ∃ s : State M k Y, n ≤ size s ∧ ε ≤ score (T^4) s := by
  obtain ⟨D,p,hp,q,hD,hf,hq,h⟩ := h
  have hg : D.Good k.toScalars 1 (dot (Deck (Fin n))) := hD
  let X : GD M k.toScalars (dot (Deck (Fin n))) := ⟨_,_,hg.lo⟩
  let s : State M k Y := ⟨Fin n,X,⟨D,hg,rfl⟩,q,hq⟩
  refine ⟨s, (Nat.card_fin n).ge, ?_⟩
  let u : Spot (Ax (Fin n)) := ⟨p,hp,0⟩
  have hm : (X.panel u).m = 1 :=
    show 1 * (probe (Fin n)).factor p = 1 by rw [hf, one_mul]
  have hs : 1 - q.freq (X.panel u).d (X.panel u).m ((T:ℝ)^2 • 1) + ε < payoff q (X.panel u) := by
    rw [payoff, hm]
    exact h
  rw [freq, ← X.reading_fourth u ht] at hs
  change ε ≤ payoff q (X.panel .base) + X.reading (T^4) - 1
  rw [earnings q (show 0 < X.m from one_pos) u]
  cash -zeta only [hs]

private lemma ready (hok : Y.OK)
    {x : ℚ} (hx : 0 < x)
    {S : Finset ℚ} {η : ℝ} {cost : ℕ}
    (hs : ∀ y ∈ S, 0 < y) {s : State M k Y}
    (st : Stable size (score x) read cost S η s)
    (hm : 0 < s.X.m) :
    Ready s.X Y cost S η where
  pos := hm
  feasible := s.feasible
  ok := hok
  samples := hs
  stable {T A} _ _ {e} _ hc {L R c} hl hr hmix := by
    have budget : size s ≤ Nat.card T + cost :=
      (Nat.card_congr e.card.some).symm.le.trans
        ((Nat.card_sum ..).le.trans (Nat.add_le_add_left hc _))
    let t : State M k Y := ⟨T,L,hl,s.q,s.ok⟩
    let u : State M k Y := ⟨T,R,hr,s.q,s.ok⟩
    refine st t u c hmix.nn hmix.le budget budget ?_
      (fun y hy => hmix.reading (hs y hy))
    obtain ⟨z,hz⟩ := hmix.panel
    have hp := payoff_le hz s.q
    rw [← earnings _ hm z] at hp
    unfold score
    dsimp only [t,u]
    cash only [hp,hmix.reading hx]

variable [C.TensorFlat] [C.TensorVol]

private lemma main_aux (rich : M.Rich) (hok : Y.OK) (h : Seeds M k.toScalars Y) :
    Nonempty (Terminal M k.toScalars Y) := by
  obtain ⟨T,ht,ε,hε,h⟩ := h
  have ht0 := one_pos.trans_le ht
  have hx := pow_pos ht0 4
  refine terminal (one_le_pow₀ ht (n := 4)) (half_pos hε) ?_
  intro S hs η hη
  obtain ⟨s,hw,hsco,st⟩ := exists_stable size (score (T^4)) read (max (Nat.card b) 1) S η hη
    (fun s y hy => ⟨s.X.reading_nn (hs y hy),s.X.reading_le (hs y hy)⟩)
    hε (score_le hx)
    (fun n => high (k := k) ht0 n (h n))
    (max (Nat.card b) 2)
  have hm : 0 < s.X.m := by
    by_contra hn
    exact (half_pos hε).not_ge (hsco.trans (bad hn hx))
  exact (ready hok hx hs st hm).trial rich hη.le le_rfl hw (hsco.trans (score_diff hm _))

end OAI.NumberTheory.BSD.C05.Vol

namespace OAI.NumberTheory.BSD.C05.Vol

public theorem canOptimize [CanSplit] [Light] : CanOptimize where
  optimize {M A} _ {b} _ _ rich hok hs := by
    cases nonempty_fintype b
    exact main_aux rich hok hs

end OAI.NumberTheory.BSD.C05.Vol
