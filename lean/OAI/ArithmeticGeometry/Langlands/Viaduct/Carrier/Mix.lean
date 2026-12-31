module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Trade
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Convex combinations of fit trades
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {g h : V.Cut → ℝ} {r s L M : ℝ}

lemma Jump.smul (hg : Jump g L) (hr : 0 ≤ r) : Jump (r • g) (r*L) where
  nn := mul_nonneg hr hg.nn
  bot := by simp [hg.bot]
  lip x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    rw [abs_of_nonneg hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.lip x y) hr

lemma Jump.add (hg : Jump g L) (hh : Jump h M) : Jump (g+h) (L+M) where
  nn := add_nonneg hg.nn hh.nn
  bot := by simp [hg.bot,hh.bot]
  lip x y := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hg.lip x y) (hh.lip x y))

variable [Coherent R]

lemma Jump.venue (hg : Jump g L)
    (hs : ∀ {x y}, Paid x → Paid y →
      net g x + net g y ≤ net g (x ⊔ y) + net g (x ⊓ y)) :
    Venue g := by
  refine ⟨hs,?_⟩
  let d (x : V.Cut) := ↑(g x) + V.d x
  have pay {x} : d x ≠ ⊥ ↔ Paid x := by
    simp [d,Bundle.d_ne_bot,Paid]
  have val {x} (hx : Paid x) : d x = ↑(net g x) := by
    rw [net, sub_eq_add_neg, EReal.coe_add, ← hx.eq]
  have lip : LipschitzWith ⟨L,hg.nn⟩ g :=
    LipschitzWith.of_dist_le_mul fun x y => (Real.dist_eq _ _).trans_le (hg.lip x y)
  let D : Degree V.Cut := {
    toFun := d
    bot := by simp [d,hg.bot,V.d_bot]
    top_ne_bot := pay.mpr (.top V)
    bounded := by
      obtain ⟨B,b⟩ := V.degree.bounded
      refine ⟨L * V.rank + B,fun x => ?_⟩
      rw [EReal.coe_add]
      exact add_le_add (EReal.coe_le_coe_iff.mpr (abs_le.mp (hg.abs x)).2) (b x)
    usc := (continuous_coe_real_ereal.comp lip.continuous).upperSemicontinuous.add'
      V.degree.upperSemicontinuous (fun _ => EReal.continuousAt_add
        (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)))
    supermod x y := by
      by_cases nx : d x = ⊥
      · rw [nx, EReal.bot_add]; exact bot_le
      by_cases ny : d y = ⊥
      · rw [ny, EReal.add_bot]; exact bot_le
      have hx := pay.mp nx
      have hy := pay.mp ny
      rw [val hx, val hy, val (hx.sup hy), val (hx.inf hy), ← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (hs hx hy)
  }
  intro t
  obtain ⟨x,h⟩ := D.exists_isOpt t
  have hx := pay.mp h.ne_bot
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_sub, ← val hx, ← val hy]
  exact (D.net_le_profit t y).trans_eq h.symm

lemma Venue.mix (hg : Venue g) (hh : Venue h)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1)
    (hj : Jump (r • g + s • h) L) : Venue (r • g + s • h) := by
  apply hj.venue
  intro x y hx hy
  have lin (z) : net (r • g + s • h) z = r * net g z + s * net h z := by
    simp only [net,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (· * fee z) hrs]
  simp only [lin]
  linarith only [mul_le_mul_of_nonneg_left (hg.super hx hy) hr,
    mul_le_mul_of_nonneg_left (hh.super hx hy) hs]

namespace Trade

lemma Fit.mix {g h : Trade V T} (hg : Fit g) (hh : Fit h)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    Fit (r • g + s • h) := by
  have l := (hg.xl.smul hr).add (hh.xl.smul hs)
  have t := (hg.xr.smul hr).add (hh.xr.smul hs)
  constructor <;> simp only [map_add,map_smul,smul_eq_mul]
  · exact l
  · exact t
  · exact hg.vl.mix hh.vl hr hs hrs l
  · exact hg.vr.mix hh.vr hr hs hrs t

end Trade

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
