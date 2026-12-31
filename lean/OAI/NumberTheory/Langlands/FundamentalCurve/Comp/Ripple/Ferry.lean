module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.Sluice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Shoal

/-!
# Shortening through the auxiliary cone

`s` prime window, `X` vertical, `Y` replacing horizontal. Along each
packet pair P/∞ there is a weighted stripe. This supplies lifts of
shortened images, in both directions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}


def τ : ℝ := 1/10^120
lemma t_pos : 0 < τ := by norm_num [τ]
lemma t_small : τ < 0.01 := by norm_num [τ]
lemma tail_nn : 0 ≤ 1-τ := by linarith [t_small]
lemma tail_le : 1-τ ≤ 1 := by linarith [t_pos]

def aux := τ + τ^2
lemma t_aux : τ < aux := lt_add_of_pos_right _ (pow_pos t_pos _)

variable (s : Span B) (a : Canal X) (b : Canal Y) (A : s.cuts (X.tensor Y))

abbrev west (Y : B.R.Bundle) (P d) := s.L X Y (a.wet s P d)
abbrev east (X : B.R.Bundle) (P d) := s.R X Y (b.wet s P d)




/-- Shortening condition for a pair P,Q. -/
def Striped (P Q : Site) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
    ∃ m : Shutter (s.red (X.tensor Y).obj),
      m.Keeps A ∧ m.Keeps (west s a Y Q (1-τ)) ∧ m.Keeps (east s b X Q (1-τ)) ∧
      west s a Y P d ⊓ east s b X P τ ≤ m.lit ∧
      west s a Y P τ ⊓ east s b X P d ≤ m.lit ∧
      m.lit ≤ west s a Y P (d+3*τ) ⊓ east s b X P (d+3*τ)

structure Ferry : Prop where
  left : a.Good s
  right : b.Good s
  xpos : 0 < X.rank
  ypos : 0 < Y.rank
  pay : bank s a b aux ≤ A
  small : rk A ≤ (2*τ + 20*τ^2)*(s.time * (X.rank*Y.rank))
  stripe (ζ) : Striped s a b A (.ofDyad ζ) .infinity
  tail : Striped s a b A .infinity (.ofDyad 1)

namespace Ferry
open Shutter

variable {s a b A} (h : Ferry s a b A)
include h

lemma fullX {P} (dot : Dot P) :
    A ⊔ west s a Y P (1-τ) = ⊤ := by
  rw [sup_comm,eq_top_iff,←bank_L h.left h.right t_pos.le (by linarith [t_small]) t_aux dot]
  exact sup_le_sup le_rfl h.pay
lemma fullY {P} (dot : Dot P) :
    A ⊔ east s b X P (1-τ) = ⊤ := by
  rw [sup_comm,eq_top_iff,←bank_R h.left h.right t_pos.le (by linarith [t_small]) t_aux dot]
  exact sup_le_sup le_rfl h.pay

lemma lift {P Q} (p : Dot P) (q : Dot Q) (n : P ≠ Q)
    (r : Striped s a b A P Q) {d} (z : 0 ≤ d) (l : d ≤ 1) :
    let C := A ⊓ (west s a Y P (d+3*τ) ⊓ east s b X P (d+3*τ))
    west s a Y P d ≤ C ⊔ east s b X Q (1-τ) ∧
    east s b X P d ≤ C ⊔ west s a Y Q (1-τ) := by
  intro C
  obtain ⟨m,j,x,y,g,k,t⟩ := r d z l
  have less : m.castOn A ≤ C := le_inf j ((m.cast_lit A).trans t)
  have u : τ ≤ 1 := by linarith [t_small]
  constructor
  · have e := h.right.pair q p n.symm t_pos.le u
    rw [←top_inf_eq (west ..),←map_top (s.R X Y).toBoundedLatticeHom,←e,
      s.distributeR _ _ (h.left.rat ..)]
    refine sup_le (inf_le_left.trans le_sup_right) ?_
    rw [inf_comm]
    refine g.trans ?_
    rw [←m.cast_top,←h.fullY q,cast_sup]
    exact sup_le_sup less y
  · have e := h.left.pair q p n.symm t_pos.le u
    rw [←top_inf_eq (east ..),←map_top (s.L X Y).toBoundedLatticeHom,←e,
      s.distributeL _ _ (h.right.rat ..)]
    refine sup_le (inf_le_left.trans le_sup_right) (k.trans ?_)
    rw [←m.cast_top,←h.fullX q,cast_sup]
    exact sup_le_sup less x


local notation "KY" => east s b X Site.infinity (1-τ)
local notation "KX" => west s a Y Site.infinity (1-τ)
local notation "M" => s.time * (X.rank * Y.rank)

lemma common : ((1-4*τ)*τ)*M ≤ rk (A ⊓ (KX ⊓ KY)) := by
  have lo : 0 ≤ 1-4*τ := by linarith [t_small]
  have hi : 1-4*τ ≤ 1 := by linarith [t_pos]
  have v := (h.lift dot_inf (dot_root 1) (by simp [Site.ofDyad]) h.tail lo hi).1
  rw [show 1-4*τ+3*τ = 1-τ by ring] at v
  let K := east s b X (.ofDyad 1) (1-τ)
  have dx : gap (west s a Y .infinity (1-4*τ)) K ≤ rk (A ⊓ (KX ⊓ KY)) := by
    apply (gap_mono_left v K).trans
    rw [gap_eq,sup_assoc,sup_idem,←gap_eq,gap]
    exact sub_le_self _ (rk_nonneg _)
  apply le_trans _ dx
  rw [gap, west, Span.measureL _ _ _ (h.right.rat ..)]
  simp only [RankHom.rk_apply,s.scale_L,Canal.wet,s.size,h.left.measure _ lo hi,
    h.right.measure _ tail_nn tail_le]
  exact le_of_eq (by ring)


lemma sizeX : rk KX = (1-τ)*M := by
  rw [west,Canal.wet,RankHom.rk_apply,s.scale_L,s.size,h.left.measure _ tail_nn tail_le]; ring
lemma sizeY : rk KY = (1-τ)*M := by
  rw [east,Canal.wet,RankHom.rk_apply,s.scale_R,s.size,h.right.measure _ tail_nn tail_le]; ring

lemma defect :
    gap (A ⊓ KY) (A ⊓ KX) ≤ 24*τ^2*M ∧ gap (A ⊓ KX) (A ⊓ KY) ≤ 24*τ^2*M := by
  have top : rk (⊤ : s.cuts (X.tensor Y)) = M := by
    rw [s.topsize, show (X.tensor Y).rank = X.rank*Y.rank from B.R.rank_tensor ..]
  constructor
  · have q := rk_sup_add_rk_inf A KY
    rw [h.fullY dot_inf,top,h.sizeY] at q
    rw [gap,inf_inf_inf_comm,inf_idem,inf_comm KY]
    linear_combination h.common + q + h.small
  · have q := rk_sup_add_rk_inf A KX
    rw [h.fullX dot_inf,top,h.sizeX] at q
    rw [gap,inf_inf_inf_comm,inf_idem]
    linear_combination h.common + q + h.small

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry
