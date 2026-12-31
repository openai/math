module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.PlantSize
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Fork
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Elementary

/-!
# Buying a binomial tree

For a plant (pair of operands), obtain tokens for the normalized
polynomials on dyadic intervals, at the tight tags. Use release pricing.
The pivot is the split into the two child pieces; pay each child piece by
the child token, emitted operand tokens and a scalar ratio token bought
via a thin stencil.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Plant
open Binomial MPoly
noncomputable section

variable {g : Speed} {ι R : Type} [CommRing R] {B : Bench g ι R}
    (p : Plant B) (b : Branch g.n)

lemma leaf (h : b.s = 0) :
    B.shop.Earn b.budget p.feeds (p.node b) := by
  have hproxy : B.Proxy p.feeds (b.poly p.l p.r) 1 (b.tight p.X) 0 0 := by
    rw [b.poly_leaf _ _ h]
    refine ⟨_, B.v.one 1 zero_le_one, ?_⟩
    intro k W _
    rw [Rat.cast_one,one_smul,← B.tag_plain _ _ 0 k]
    exact W.mono W.one (B.tag_nonneg (b.tight_nonneg p.nonneg) le_rfl 0)
  have hdeg : ((1:ℚ):ℝ)*0+1 ≤ ((1:ℚ):ℝ)*b.ask p.F := by
    simpa using (Nat.one_le_cast (α := ℝ) |>.mpr g.P_pos).trans (b.ask_high p.deg)
  have hz : b.bonus = 0 := by simp [Branch.bonus,h,b.leaf_m h]
  rw [node,hz]
  refine (Bench.issue_proxy (p.ready b) zero_lt_one le_rfl B.match_one hproxy hdeg).mono ?_
  simp [Branch.budget,h,b.leaf_m h]
  linarith only [g.H_one]

section

variable (h : b.s ≠ 0)

def ratioRow (B : Bench g ι R) (r : Bool) : Goal ι R :=
  B.row (b.ratio h r) (rawCost (b.ratio h r)) g.P 0

lemma ratio (r : Bool) :
    B.shop.Earn (8*g.H*(b.m+1)) p.feeds (ratioRow b h B r) := by
  have hm := Nat.cast_nonneg (α := ℝ) b.m
  have hw := mul_nonneg hm g.H_pos.le
  have hx : env B.read (rawCost (b.ratio h r)) ≤ pad (b.m*g.H) := by
    rw [raw_nat]
    apply env_arch _ _ hw
    exact (b.log_ratio_le h r).trans
      (mul_le_mul_of_nonneg_left (by linarith only [g.log_n]) hm)
  have ready : B.Ready (b.ratio h r) (rawCost (b.ratio h r)) g.P := by
    refine ⟨integral_natCast _,le_rfl,raw_nonneg _,hx.trans (pad_mono ?_),g.P_pos'.le⟩
    apply mul_le_mul_of_nonneg_right _ g.H_pos.le
    exact (Nat.cast_le (α := ℝ) |>.mpr (b.m_le.trans g.n_le)).trans
      (by linarith only [g.N_pos'])
  obtain ⟨k,hk⟩ := B.match_pulse
  refine (B.elementary ready hw hx g.pulse_pos g.pulse_one hk ?_ ?_ ?_).of_top
  · simpa only [map_natCast] using B.v.scalar (b.ratio h r) (isIntegral_natCast _)
      g.pulse g.pulse_pos
  · have h₁ : g.pulse * (b.m*g.H) * g.N ≤ b.m*g.H := by
      rw [mul_right_comm]
      exact mul_le_of_le_one_left hw ((le_div_iff₀ g.N_pos').mp g.pulse_le)
    linarith only [h₁, hw, B.frame.tol_bound, g.H_one]
  · rw [g.pulse_eq, div_mul_cancel₀ _ g.P_pos'.ne']

lemma piece (r : Bool) {P : Goal ι R}
    (pay : ∀ t W, P t W → p.feeds t W ∧
      p.node (b.kid h r) t W ∧ ratioRow b h B r t W)
    {a : ℚ} (hk : ∃ k, B.Match a k) :
    B.Proxy P (b.piece p.l p.r h r) a (b.tight p.X) (b.ask p.F - g.P) (b.bonus+1) := by
  obtain ⟨k,hk⟩ := hk
  have hc := (b.kid h r).integral_poly p.il p.ir
  have pc := Bench.proxy_in hc hk (P := P) (fun t W hp => (pay t W hp).2.1)
  have hr : Integral (b.ratio h r : Film) := integral_natCast _
  have pr := Bench.proxy_in hr hk (P := P) (fun t W hp => (pay t W hp).2.2)
  have hg : Integral (Branch.give p.l p.r r) := by
    cases r
    · exact p.ir
    · exact p.il
  have pg : B.Proxy P (Branch.give p.l p.r r) a p.X p.F 1 := by
    apply Bench.proxy_in hg hk
    intro t W hp
    cases r
    · exact (pay t W hp).1.2
    · exact (pay t W hp).1.1
  have pa := pc.mul (pg.pow hg hk.nonneg b.half) hc (hg.pow _) hk.nonneg
  have pb := pa.mul pr (hc.mul (hg.pow _)) hr hk.nonneg
  rw [mul_one,add_zero,b.kid_ask,b.kid_bonus,b.tight_kid] at pb
  exact pb

lemma fork {P : Goal ι R}
    (pay : ∀ r t W, P t W → p.feeds t W ∧
      p.node (b.kid h r) t W ∧ ratioRow b h B r t W) :
    B.shop.Earn (b.cuts+1+(b.m+1)) P (p.node b) := by
  obtain ⟨k,hk⟩ := B.match_pulse
  rw [node, ← b.pieces p.l p.r h]
  have mm := Nat.cast_nonneg (α := ℝ) b.m
  refine Bench.fork (by rw [b.pieces]; exact p.ready b) b.bonus_nonneg
    (b.integral_piece p.il p.ir h _) (b.integral_piece p.il p.ir h _)
    g.pulse_pos g.pulse_one hk (b.cuts_pos h)
    (fun i => p.piece b h false (pay false) (b.match_share B i).1)
    (fun i => p.piece b h true (pay true) (b.match_share B i).2)
    (p.tiny b h) (sub_nonneg.mpr (b.ask_high p.deg)) (b.ask_room p.F)
    b.bonus_room (le_add_of_nonneg_left mm) ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ g.pulse_pos'.le
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

lemma internal
    (ih : ∀ r, B.shop.Earn (b.kid h r).budget p.feeds (p.node (b.kid h r))) :
    B.shop.Earn b.budget p.feeds (p.node b) := by
  have hc (r) := ((ih r).combine (p.ratio b h r)).remember
  apply Shop.Earn.mono
  · apply ((hc false).combine (hc true)).trans
    apply p.fork b h
    intro r t W hp
    cases r
    · exact hp.1
    · exact hp.2
  · rw [← b.kids_budget h,Branch.cuts, Nat.cast_mul,Nat.cast_ofNat]
    have mm := Nat.cast_nonneg (α := ℝ) b.m
    linarith only [le_mul_of_one_le_left mm g.H_one, mm, g.H_one]

end

public theorem tree : B.shop.Earn b.budget p.feeds (p.node b) := by
  induction n : b.s generalizing b with
  | zero => exact p.leaf b n
  | succ m ih =>
    have h : b.s ≠ 0 := by omega
    apply p.internal b h
    intro r
    exact ih _ (by have := b.kid_s h r; omega)

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Plant
