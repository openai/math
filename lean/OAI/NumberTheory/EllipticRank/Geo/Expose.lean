module

public import OAI.NumberTheory.EllipticRank.Geo.Stake
public import OAI.NumberTheory.EllipticRank.Geo.Fibers
public import OAI.NumberTheory.EllipticRank.Geo.Clarity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise

def Node.loc (x : Node p) (w : ℝ) := knots w x.grid

theorem Node.loc_bound (x : Node p) (i) {w} (hw : 0 < w) : |x.loc w i| ≤ w/2 :=
  knot_bound hw _

namespace Step

variable (f : Step p)

/-- Initial-segment mask on palette digit. -/
def clip (s : Board p) (k : ℕ) : Mask p :=
  fun x => x.s = s ∧ f.a.read x.tape < k

def flag (s : Board p) (k : ℕ) (w : ℝ) (T : f.r.Pass → Point p.e.d → Prop) : Mask p :=
  fun x => f.clip s k x ∧ T (f.pass x.tape) (x.loc w)

/-- Mask covering the amplified input. -/
def head := f.clip f.s f.r.good

/-- Input palette mask. -/
def input := f.clip f.s f.r.C

/-- Output palette mask. -/
def output := f.clip f.t f.r.R

/-- Retained input (for activation test). -/
def testX (σ : Design p) := f.flag f.s f.r.C 1 (f.r.keepX σ)

/-- Retained output. -/
def testZ (σ : Design p) := f.flag f.t f.r.R f.r.h (fun _ => f.r.keepZ σ)

/-- Good-domain failures. -/
def lost (S : Suite p) := f.flag f.s f.r.C 1 (fun a x => ¬ f.r.Good S a x)

open Finset
open scoped BigOperators

private theorem fin_head {k n : ℕ} (le : k ≤ n) :
    freq (fun i : Fin n => i.val < k) = k/(n:ℝ) := by
  let E : Fin k ≃ {i : Fin n // i.val < k} :=
    ⟨fun i => ⟨Fin.castLE le i,i.isLt⟩,
     fun i => ⟨i.val.val,i.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [freq,Fintype.expect_eq_sum_div_card,sum_yn_card,
    ←Fintype.card_congr E,Fintype.card_fin,Fintype.card_fin]

variable {s : Board p} {k n : ℕ}

theorem flag_stake (c : Cylinder s f.a n (pool f.s f.i)) (le : k ≤ n)
    (w : ℝ) (T : f.r.Pass → Point p.e.d → Prop) :
    stake (f.flag s k w T) = stake (scene s) * (k/(n:ℝ)) *
      (𝔼 a, freq fun g : Grid s => T a (knots w g)) := by
  rw [stake_freq s (X := f.flag s k w T) (fun _ h => h.1.1), mul_assoc]
  congr 1
  let e := (f.chart c).prodCongr (Equiv.refl (Phase p × Grid s))
  let Q := fun v : (f.r.Pass × Fin n) × Phase p × Grid s =>
    v.1.2.val < k ∧ T v.1.1 (knots w v.2.2)
  rw [freq_equiv e (Q := Q) (by
    rintro ⟨l,t,g⟩
    change (_ ∧ f.a.read l.val < k) ∧ _ ↔
      (f.chart c l).2.val < k ∧ T (f.chart c l).1 (knots w g)
    rw [chart_read,chart_pass]
    exact and_congr (and_iff_right rfl) Iff.rfl)]
  have prod (v : f.r.Pass × Fin n) :
      freq (fun y => Q (v,y)) =
      yn (v.2.val < k) * freq (fun g : Grid s => T v.1 (knots w g)) := by
    rw [freq_prod]
    unfold Q
    dsimp only
    rw [Fintype.expect_const]
    simp only [freq,yn_and,←mul_expect]
  rw [freq_prod]
  simp only [prod]
  rw [← univ_product_univ,expect_product,←fin_head le]
  simp only [← expect_mul,←mul_expect]
  rfl

theorem clip_stake (c : Cylinder s f.a n (pool f.s f.i)) (le : k ≤ n) :
    stake (f.clip s k) = stake (scene s) * (k/(n:ℝ)) := by
  have eq : f.clip s k = f.flag s k 0 (fun _ _ => True) := by funext x; simp [flag]
  rw [eq]
  simpa using f.flag_stake c le 0 (fun _ _ => True)

theorem input_stake : stake f.input ≤ (p.A:ℝ)/p.rows := by
  rw [input,f.clip_stake f.source f.r.C_fit]
  rises

/-- Length on head nearly enough for full target. -/
theorem head_stake : stake (scene f.t) ≤ stake f.head + 1/(p.A:ℝ)^30 := by
  have c : Close (1/(p.A:ℝ)^35) (stake f.head) (stake (scene f.t)) := by
    rw [head,f.clip_stake f.source f.r.good_fit]
    have g := f.r.good_price.mul_left p.scale_pos.le
    rw [mul_comm _ f.r.src.price,←mul_assoc] at g
    exact ((((valuation f.s).mul_right (by rises)).trans g).trans
      (valuation f.t).symm).widen (by rises)
  apply sub_le_iff_le_add.mp
  have ge := c.down.lower
  have : 1/(p.A:ℝ)^35 * stake (scene f.t) ≤ 1/(p.A:ℝ)^30 := by rises
  cash only [ge,this]

end Step
end OAI.NumberTheory.EllipticRank.Geo
