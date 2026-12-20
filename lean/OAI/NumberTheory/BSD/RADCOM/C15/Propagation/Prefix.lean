module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Mesh
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet OAI.NumberTheory.ShaFiniteness

namespace Coh
variable {W : Coh} {A B : W.C.Ob} {X : W.G.Back.Cut}

private lemma cost_eq (A : W.C.Ob) (X) :
    W.cost A X = W.qdeg A ((W.η.ob A).orth X) := rfl

private lemma Below.regular_iff (h : W.Below A B) :
    W.Regular A X ↔ W.Regular B X := by
  simp [Coh.regular_iff, bHost_iff, h.left, h.right, H, h.eta, h.reg_iff]

variable [W.Strict]

private lemma Below.cost_le (h : W.Below A B) (x : W.Regular A X) :
    W.cost A X ≤ W.cost B X := by
  rw [cost_eq, cost_eq, ← h.eta]
  exact h.qdeg_le x.reg

variable [BackAPI]

private lemma Place.cost_shift (v : W.Place) (t) (x : W.Regular A X) :
    W.cost (v.shift t A) X = W.cost A X + v.weight*t*len X := by
  rw [cost_eq, cost_eq, v.eta_shift, v.qdeg_shift _ x.reg, Ob.codim, x.len_orth]
  change _ + _ * (W.r A - _) = _
  rw [sub_sub_cancel]

private lemma Place.cost_qmod (v : W.Place) {h P} (hh : 0 ≤ h) (x : W.Regular A X)
    (p : W.Reg A P) :
    W.cost (v.qmod h A (v.spec h A P)) X = W.cost A X +
      W.bmass.gap (v.bar h A X) (v.bar h A ((W.η.ob A).perp P)) := by
  have l := (p.dom v).spec_le hh
  rw [cost_eq, cost_eq, v.eta_qmod hh x.bundle, v.qdeg_qmod hh x.reg l, bmass, Place.bar,
    Place.bar, Ob.orth_perp p.le, Charge.back_gap_perp _ _ l]

omit [W.Strict] in
private lemma Regular.bid_le [W.Metric] (x : W.Regular A X) (s : ℝ) :
    s*len X - W.cost A X ≤
      s*len ((W.η.ob A).perp (W.hi A s)) - W.cost A ((W.η.ob A).perp (W.hi A s)) := by
  have g := x.bundle.good
  have h := g.score_le (g.hi_opt s) x.reg
  rw [Deg.score, Deg.score, D_deg, x.len_orth] at h
  rw [(x.bundle.reg_hi s).cost_perp, Ob.len_perp (x.bundle.reg_hi s).le, cost]
  change _ ≤ s*(W.r A - _) - (W.d A - W.deg A ((W.D A).hi s))
  linear_combination h

end Coh

@[expose] public section
noncomputable section
namespace Mix.Market
variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} (S : Market M)
variable [W.Zonal]
variable (p : Post a)

/-- Mesh-modified bundle. -/
def hull (w : ℚ) := S.v.flagMod (S.aob p w) (S.grid p w)

/-- Cheap dual prefix at width w and price Rs. -/
def H (w : ℚ) (s : ℝ) :=
  (W.η.ob (S.hull p w)).perp (W.hi (S.hull p w) (S.R*s))

/-- The winning bid. -/
def prize (w : ℚ) (s : ℝ) :=
  S.R*s*len (S.H p w s) - W.cost (S.hull p w) (S.H p w s)

/-- Prefix used in two-scale comparison. -/
abbrev offer (w : ℚ) := S.H p w (β*w)

/-- First cheap price. -/
def first := 4*returnPrecision*S.b

abbrev seed := S.H S.r S.b S.first

variable [BackAPI] [Coh.FlagLattice] [PacketAPI]
variable [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer]
variable {w : ℚ} {s t h i : ℝ} {X : W.G.Back.Cut}
open Coh.FlagLattice

lemma below (hw : 0 < w) : W.Below (S.aob p w) (S.hull p w) := by
  have m := S.mesh p hw
  simpa [hull] using ((api W).bound m.rf S.v
    (mul_nonneg S.pos.le (by positivity)) m.cap.1 m.cap.2).lo

lemma bundle (hw : 0 < w) : W.Bundle (S.hull p w) := (S.below p hw).right

lemma eta_hull (hw : 0 < w) : W.η.ob (S.hull p w) = S.xob p w := (S.below p hw).eta.symm

private lemma regular_hull (hw : 0 < w) (s) : W.Regular (S.hull p w) (S.H p w s) :=
  ((S.bundle p hw).reg_hi _).regular_perp

lemma regular (hw : 0 < w) (s) : W.Regular (S.aob p w) (S.H p w s) :=
  (S.below p hw).regular_iff.mpr (S.regular_hull p hw s)

private lemma prize_nonneg (hw : 0 < w) (s) : 0 ≤ S.prize p w s := by
  simpa [prize,H] using (S.bundle p hw).regular_bot.bid_le (S.R*s)

private lemma hull_cost (hw : 0 < w) (s) :
    W.cost (S.hull p w) (S.H p w s) ≤ S.R*s*len (S.H p w s) :=
  sub_nonneg.mp (S.prize_nonneg p hw s)

lemma cost_le (hw : 0 < w) (s) :
    W.cost (S.aob p w) (S.H p w s) ≤ S.R*s*len (S.H p w s) :=
  ((S.below p hw).cost_le (S.regular p hw s)).trans (S.hull_cost p hw s)

lemma dead (hw : 0 < w) (hs : s ≤ 0) : S.H p w s = ⊥ := by
  have h : W.hi (S.hull p w) (S.R*s) = (W.η.ob (S.hull p w)).full := by
    apply le_antisymm ((S.bundle p hw).hi_le_full _)
    rw [S.eta_hull p hw]
    exact le_trans (le_trans (S.neutral p hw).semi.hi_eq.ge ((S.below p hw).hi 0))
      ((S.bundle p hw).good.antitone_hi
        (mul_nonpos_of_nonneg_of_nonpos S.pos.le hs))
  rw [H, h, Ob.perp_full]

lemma prize_zero (hw : 0 < w) : S.prize p w 0 = 0 := by
  simp [prize, S.dead p hw le_rfl]

lemma prize_diff (hw : 0 < w) (s t) :
    S.prize p w t - S.prize p w s ≤ S.R*(t-s)*len (S.H p w t) := by
  have h : _ ≤ S.prize p w s := (S.regular_hull p hw t).bid_le (S.R*s)
  rw [prize]
  linear_combination h

lemma prize_end (hw : 0 < w) :
    S.R * (w:ℝ)^2 / 2 ≤ S.prize p w w := by
  have h := S.bundle p hw
  have m := S.mesh p hw
  refine le_trans ?_ (h.regular_full.bid_le _)
  rw [h.cost_full, Ob.len_full, Coh.rk_H, ← (S.below p hw).r, S.rank p hw, hull,
    (api W).d m.rf, (S.neutral p hw).eq, S.weight]
  linear_combination m.price

private lemma binary_price (hw : 0 < w) (hh : 0 ≤ h) (i)
    (x : W.Regular (S.aob p w) X) :
    let B := S.v.flagMod (S.aob p w) (S.binary p w h i)
    W.RFlag (S.aob p w) (S.binary p w h i) ∧ W.Regular B X ∧
    W.cost B X = W.cost (S.aob p w) X + M.breach S.v S.c p w h i X := by
  have reg := S.reg_cup p hw i
  let U : Set.Iic (S.xob p w).full := ⟨_,reg.le⟩
  refine ⟨(api W).rDil ((api W).rInd U reg rfl) hh, ?_⟩
  have e : S.v.flagMod (S.aob p w) (S.binary p w h i) =
      S.v.qmod h (S.aob p w) (S.v.spec h (S.aob p w) (S.cup p w i)) :=
    (api W).posInd U reg rfl S.v hh
  rw [e]
  exact ⟨(S.v.below_qmod hh x.bundle _).regular_iff.mp x, S.v.cost_qmod hh x reg⟩

private lemma upper (hw : 0 < w) (x : W.Regular (S.aob p w) X) (hi : 0 ≤ i) :
    W.cost (S.hull p w) X ≤ W.cost (S.aob p w) X +
      M.breach S.v S.c p w (S.R*w) i X + S.R*i*len X := by
  obtain ⟨rf,reg,e⟩ := S.binary_price p hw (h := S.R*w) (mul_nonneg S.pos.le (by positivity)) i x
  have h := (api W).mono (S.mesh p hw).rf ((api W).rShift rf _) S.v (S.le_binary p hw hi)
  refine (h.cost_le ((S.below p hw).regular_iff.mp x)).trans ?_
  rw [(api W).scoreShift rf, S.v.cost_shift _ reg, e, S.weight, one_mul]

lemma launch : S.seed ≠ ⊥ := by
  have b : 0 < (S.b:ℝ) := by exact_mod_cast S.b_pos
  have len_pos : 0 < len S.X :=
    S.X.len_nonneg.lt_of_ne (Ne.symm (mt Cut.len_eq_zero.mp S.entry.ne_bot))
  have upper := S.upper S.r S.b_pos S.entry.toRegular (mul_pos returnPrecision_pos b).le
  have lower : _ ≤ S.prize S.r S.b S.first :=
    ((S.below S.r S.b_pos).regular_iff.mp S.entry.toRegular).bid_le _
  intro h
  rw [prize, ← seed, h, Cut.len_bot, Coh.cost_bot, first] at lower
  have g := mul_pos returnPrecision_pos (mul_pos (mul_pos S.pos b) len_pos)
  apply lt_irrefl (0:ℝ)
  linear_combination g + lower + upper + S.entry.cost + S.entry.gap

private lemma lower (hw : 0 < w) (hh : 0 < h) (ht : h ≤ S.R*w)
    (hi : h + S.R * (returnPrecision*w) ≤ S.R*i)
    (x : W.Regular (S.aob p w) X) :
    M.breach S.v S.c p w h i X ≤ W.cost (S.hull p w) X := by
  obtain ⟨rf,reg,e⟩ := S.binary_price p hw hh.le i x
  have hb := (api W).mono rf (S.mesh p hw).rf S.v (S.binary_le p hw hh ht hi)
  refine le_trans ?_ (hb.cost_le reg)
  rw [e]
  exact le_add_of_nonneg_left (x.cost_nonneg (S.neutral p hw))

lemma admissible (hw : 0 < w) (rank : β/2*w ≤ len (S.offer p w)) :
    M.Admissible S.v S.R S.c p w (S.offer p w) := by
  have hR := S.pos
  have h : 0 < (w:ℝ) := by positivity
  refine ⟨S.regular p hw _, hw, ?_, ?_, ?_⟩
  · refine le_trans ?_ rank
    rw [← aob, S.rank p hw, β]
    exact mul_le_mul_of_nonneg_right (by norm_num) h.le
  · refine (S.cost_le p hw _).trans ?_
    rw [offer, β]
    exact le_of_eq (by ring)
  · refine (S.lower p hw (by positivity) ?_ ?_ (S.regular p hw _)).trans
      ((S.hull_cost p hw _).trans ?_)
    · rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · have e : 1 / 10^13 + returnPrecision ≤ 1 / 10^8 := by
        unfold returnPrecision
        rw [show 300 = 100+100+100 from rfl, pow_add, pow_add]
        norm_num
      linear_combination S.R * (w:ℝ) * e
    · rw [offer, β]
      exact le_of_eq (by ring)

end Mix.Market
end
end
end OAI.NumberTheory.BSD.RADCOM
