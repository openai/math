module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Underflow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Basin
import OAI.Combinatorics.Langlands.GapSup

/-! An admissible cargo hits the generic diagonal span and slot test. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac

variable {B : Base} [Venue B] {X Y Z : B.R.Bundle}
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


def ton : ℝ := 0.000999
def stamp : ℝ := 0.001001
def shape : ℝ := 0.0009999

def AtBank (a : Canal X) (b : Canal Y) (Δ : (X.tensor Y).Cut) (q : Nat.Primes) :=
  ∀ R, 0 ≤ R →
    let s := sounding B q R
    s.sp _ Δ ≤ bank s a b θ

structure Cargo (H : Axes B.R) (w : ℝ) (a : Canal X) (q : Nat.Primes) (t : Till X) (y : (H w).E.Cut) : Prop where
  small : rk t.demand ≤ stamp*X.rank
  clean : t.Clean
  rat : (H w).E.Rational y
  thick : w ≤ 10^41 * rk y
  hit : ∃ Δ, AtBank a (lag H w) Δ q ∧
    ton*(X.rank*rk y) ≤ rk (Δ ⊓ t.demand.tensor y)

variable {G : Type} [Finite G] {S : SectorRay B G} {p : Nat.Primes} {R c : ℝ}
variable {a : Canal X} {t : Till X} {Δ : (X.tensor (H w).E).Cut} {y : (H w).E.Cut}

local notation "b" => lag H w
local notation "M" => HB.E (H w)
local notation "T" => voyage R w
local notation "s" => sounding B p T

namespace Ballast

open Combinatorics.Langlands

variable (h : Ballast (H:=H) (w:=w) S p R c a t Δ) {r} (k : Route H w a r)
  (u : Admissible (H w) S p R c y)
include h u

lemma close :
    gap ((s).sp M y) ((s).sp M ((b).row 1 pocket)) ≤ slack*(T*rk y) :=
  calc
    _ ≤ slack*((s).time*rk y) := (close_gap ..).mp u.close
    _ = _ := by rw [sounding_time _ h.long.le]

include k

lemma lower (l : (a.row 1 shape).tensor ((b).row 1 pocket) ≤ Δ) :
    shape*(1-slack)*(T*(X.rank*rk y)) ≤
      rk ((s).sp (X.tensor M) Δ ⊓ (s).sp (X.tensor M) (.tensor ⊤ y)) := by
  have low := h.close u
  rw [gap,Span.size,sounding_time _ h.long.le] at low
  refine le_trans ?_ (rk_mono (inf_le_inf ((s).mono _ l) le_rfl))
  rw [Span.rect,Span.spR,inf_assoc,← map_inf,inf_comm,Span.measureR _ _ _ (k.left.rat ..),
    k.left.measure _ (by norm_num [shape]) (by norm_num [shape]),inf_comm]
  have n : 0 ≤ shape*X.rank := mul_nonneg (by norm_num [shape]) k.xpos.le
  linear_combination mul_le_mul_of_nonneg_left low n

lemma upper (up :
    spill (X.tensor M) p T Δ (.tensor ⊤ ((b).row 1 pocket)) (.tensor (a.row 1 buoy) ⊤)
      ≤ (72*τ+2*tip)*(T*(X.rank*w))) :
    gap ((s).sp (X.tensor M) Δ ⊓ (s).sp (X.tensor M) (.tensor ⊤ y))
        ((s).sp (X.tensor M) (.tensor (a.row 1 buoy) ⊤)) ≤
      X.rank*(slack*(T*rk y))+(72*τ+2*tip)*(T*(X.rank*w)) := by
  dsimp only [spill] at up
  refine (gap_triangle _ _ _).trans (add_le_add ((gap_inf₂ ..).trans ?_) up)
  rw [gap_self,zero_add,Span.spR,Span.spR,RankHom.gap_apply,Span.scale_R]
  exact mul_le_mul_of_nonneg_left (h.close u) k.xpos.le

lemma cargo (up :
    spill (X.tensor M) p T Δ (.tensor ⊤ ((b).row 1 pocket)) (.tensor (a.row 1 buoy) ⊤)
      ≤ (72*τ+2*tip)*(T*(X.rank*w)))
    (low : (a.row 1 shape).tensor ((b).row 1 pocket) ≤ Δ)
    (small : rk t.demand ≤ stamp*X.rank)
    {q} (target : AtBank a b Δ q) :
    Cargo H w a q t y := by
  have fat : w ≤ 10^41 * rk y := by
    have i : 1/10^41 * w ≤ rk y := u.rank
    linarith
  refine ⟨small,h.clean,h.rat u,fat,_,target,?_⟩
  have d : 0 < 1-bow := by norm_num [bow]
  apply le_of_mul_le_mul_left _ (mul_pos d h.long)
  have coef : ton*(1-bow)+(tip+(72*τ+2*tip))*10^41+tip+2*slack ≤
      (1-bow)*(shape*(1-slack)) := by norm_num [ton,bow,tip,τ,slack,shape]
  have nn := mul_nonneg h.long.le k.xpos.le
  linear_combination
    h.win u + mul_le_mul_of_nonneg_left (h.lower k u low) d.le + h.upper k u up +
    mul_le_mul_of_nonneg_left fat
      (mul_nonneg (show 0 ≤ tip+(72*τ+2*tip) by norm_num [tip,τ]) nn) +
    mul_le_mul_of_nonneg_right coef (mul_nonneg nn (rk_nonneg y))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ballast
