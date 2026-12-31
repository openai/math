module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Estuary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.ShoalPair

/-!
# Local bridge through the auxiliary cone
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}

open FundamentalCurve.Toric
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


/-- Upper test after crossing, now in the lower vertical packet. -/
def tide (s : Span B) (a : Canal X) (c : Canal Z) :=
  ⨆ r : Raft θ, s.sp (X.tensor Z)
    ((a.row (r.ζ ^ s.r.val) r.d).tensor (c.row r.ζ r.h))

variable (q : Nat.Primes) (ρ : ℝ)

abbrev bay (B : Base) (q : Nat.Primes) (ρ : ℝ) :=
  sounding B q (ρ*Real.log q.val)

local notation "s" => bay B q ρ
variable {z : ℝ}
local notation "M" => HB.E (H w)
local notation "N" => HB.E (H z)
local notation "b" => lag H w
local notation "c" => lag H z
local notation "e" => 0.005 * w

namespace Ferry

variable {q ρ} {a : Canal X} {A : (bay B q ρ).cuts (X.tensor (H w).E)}
variable (h : Ferry (bay B q ρ) a (lag H w) A) (g : BrLaw (B:=B) H D) (wide : 1 ≤ w)
    (l : 0 ≤ ρ) (r : ρ < 0.0001)
include h g wide

lemma near (z : ℝ) :
    h.To ((s).one X M (H z).E (bank s a b θ))
      ((s).one M M (H z).E ((s).sp _ (D w w 1 e))) := by
  rw [bank,RankHom.map_iSup]
  apply Pour.To.join
  intro i
  rw [Raft.tile,Span.one_sp]

  have p : 0 ≤ w := by linarith
  refine (h.toTile _ i.nd (by linarith [i.nh,i.sum,θ_one])
    ((h.right.rat ..).tensor ((H z).E.rational_top))).weaken le_rfl ?_
  rw [←Span.one_sp]
  apply RankHom.monotone
  apply Span.mono
  refine g.rectangle _ _ _ (mul_nonneg (show 0 ≤ i.d+3*τ by linarith [i.nd,t_pos]) p)
    (mul_nonneg i.nh p) ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith [i.sum,show θ+3*τ < 0.005 by norm_num [θ,τ]]) p

include l r
variable (hz : z = q.val*w) (law : (lag H z).Law)
include hz law

lemma far :
    h.To ((s).two X M N (tide s a c))
      ((s).two M M N ((s).sp _ (D w z q.val e))) := by
  rw [tide,RankHom.map_iSup]
  apply Pour.To.join
  intro i
  rw [Span.two_sp]
  refine (h.toTile _ i.nd (by linarith [i.nh,i.sum,θ_one])
    ((M).rational_top.tensor (law.rat ..))).weaken le_rfl ?_
  rw [←Span.two_sp]
  apply RankHom.monotone
  change (s).sp ((M).tensor N) (((b).row (i.ζ ^ q.val) _).tensor
    ((H z).pkt _ (i.h * z))) ≤ _
  rw [show i.h * z = q.val * (i.h*w) by rw [hz]; ring]
  have p : 0 ≤ w := by linarith
  apply g.frob w z q i.ζ l (mul_nonneg (show 0 ≤ i.d+3*τ by linarith [i.nd,t_pos]) p)
    (mul_nonneg i.nh p)
  have bound : i.d+i.h+3*τ ≤ 0.004 := by
    linarith [i.sum,show θ+3*τ < 0.004 by norm_num [θ,τ]]
  linarith [mul_le_mul_of_nonneg_right bound p]


lemma bridge :
    gap ((s).one X M N (bank s a b θ) ⊓ (s).two X M N (tide s a c))
      ((s).sp _ (.tensor ⊤ (D w z q.val (0.03*w)))) ≤
      72*τ*((s).time*(X.rank*((M).tensor N).rank)) := by
  have ep : 0 ≤ 0.005 * w := by linarith
  apply h.test (h.near g wide z) (h.far g wide l r hz law)
    (h.frRest (g.rational _ _ _ (show 0 ≤ 0.03*w by linarith)))
  rw [Span.vu,Span.vh]
  exact g.bridge w w z q.val q _ (mul_nonneg l
    (Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le))) ep ep
    (by linarith) (by linarith)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry
