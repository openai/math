module

public import OAI.NumberTheory.EllipticRank.Geo.Tiles
public import OAI.NumberTheory.EllipticRank.Geo.Swap
public import OAI.NumberTheory.EllipticRank.Geo.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Apex

namespace Stage
variable (p : Stage)

/-- y tile subdivisions. -/
def grits := ⌈(1:ℝ)/p.e.s^100⌉₊

@[scoped lcash_rule] theorem grits_rule :
    1/p.e.s^100 ≤ (p.grits:ℝ) ∧ (p.grits:ℝ) ≤ 2/p.e.s^100 := by
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by grows)).le.trans ?_⟩
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add le_rfl (by grows)

instance : NeZero p.grits := ⟨by grows⟩

end Stage

abbrev DustID (p : Stage) := Pad p.e.d p.grits

namespace Step

variable (f : Step p) (j : Layer p)

/-- Difference in levels. -/
def hop := f.r.t * f.s.level j

/-- Difference in state box widths. -/
def bite := f.r.u * f.s.total j

/-- y tile side length at layer. -/
def spark := f.s.total j * f.r.span

/-- y subtile side length. -/
def grain := f.spark j / p.grits

@[scoped lcash_rule lhs] theorem hop_eq : f.hop j = f.r.t * f.s.level j := rfl
@[scoped lcash_rule lhs] theorem bite_eq : f.bite j = f.r.u * f.s.total j := rfl
@[scoped lcash_rule lhs] theorem spark_eq : f.spark j = f.s.total j * f.r.span := rfl
@[scoped lcash_rule lhs] theorem grain_eq : f.grain j = f.spark j / p.grits := rfl

theorem level_hop : f.t.level j = f.s.level j + f.hop j := by
  have e : f.t.P = (1+f.r.t)*f.s.P := f.r.P_mul.symm
  rw [hop,Shape.level,e,Shape.level]
  ring

theorem total_h : f.t.total j = f.r.h * f.s.total j := by
  have e : f.t.B = f.r.h * f.s.B := f.r.B_mul.symm
  rw [Shape.total,e,Shape.total]
  ring

theorem total_bite : f.s.total j = f.t.total j + f.bite j := by
  rw [f.total_h,Rise.h,bite]
  ring

theorem hop_bit : f.hop j = j.Q * (p.q f.id.bit * p.x 1) := by
  change (p.q f.id.bit * p.x 1 / f.s.P) * (j.Q * f.s.P) = _
  rw [mul_left_comm,div_mul_cancel₀ _ f.s.P_pos.ne']

theorem bite_bit : f.bite j = j.W * ((p.q f.id.bit)⁻¹ * p.y 1) := by
  change ((p.q f.id.bit)⁻¹ * p.y 1 / f.s.B) * (j.W * f.s.B) = _
  rw [mul_left_comm,div_mul_cancel₀ _ f.s.B_pos.ne']

/-- Normalized y subtile center. -/
def ysignal (v : f.r.YID) (d : DustID p) (i) := f.r.cy v i + knot f.r.span (d i)

def sparkCenter (v : f.r.YID) (i) := f.hop j - f.s.total j * f.r.cy v i

/-- Back to ballast coordinates. -/
def aim (v : f.r.YID) (d : DustID p) (i) := f.hop j - f.s.total j * f.ysignal v d i

/-- One laser fuel brick. -/
def light (v : f.r.YID) (d : DustID p) : Brick p.e.d :=
  ⟨f.i.tag, f.i.stripe, ⟨f.aim j v d, fun _ => f.grain j⟩⟩

theorem aim_eq (v d i) : f.aim j v d i = f.sparkCenter j v i - knot (f.spark j) (d i) := by
  rw [aim,ysignal,sparkCenter,spark,knot_mul,mul_add,sub_add_eq_sub_sub]

theorem ysignal_bound (v d i) : |f.ysignal v d i| ≤ 1 := by
  have : (1-p.cut)*f.r.u/2 ≤ 1 := by grows
  cash only [this,f.r.cy_bound v i,knot_bound (w:=f.r.span) (by grows) (d i)] unfold [ysignal]

theorem spark_bound (v i) :
    |f.sparkCenter j v i - f.hop j| + f.spark j/2 ≤ (1-p.cut)*f.bite j/2 := by
  have nn : 0 ≤ f.s.total j := by grows
  rw [sparkCenter, sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg nn]
  cash only [mul_le_mul_of_nonneg_left (f.r.cy_bound v i) nn] unfold [spark,bite]

theorem aim_bound (v d i) :
    |f.aim j v d i - f.hop j| + f.grain j/2 ≤ (1-p.cut)*f.bite j/2 := by
  rw [aim_eq]
  cash only [f.spark_bound j v i,abs_knot_add (w:=f.spark j) (by grows) (d i)] unfold [grain]

theorem spark_cover (v) {x : Point p.e.d} (hx : ∀ i, |x i - f.sparkCenter j v i| ≤ f.spark j/2) :
    ∃ d, (f.light j v d).box.Mem x := by
  choose d hd using fun i => knot_cover (by grows) (NeZero.pos p.grits)
    ((abs_sub_comm _ _).trans_le (hx i))
  refine ⟨d,fun i => ?_⟩
  change |x i - f.aim j v d i| ≤ f.grain j / 2
  rw [aim_eq,abs_sub_comm,sub_right_comm]
  exact hd i

theorem light_good (v d) : GoodBrick p.e (f.light j v d) where
  step := by change |f.i.stripe f.i.tag| = 1; simp
  shift_bdd i := by
    change |f.i.stripe i| ≤ _
    unfold Hue.stripe
    split <;> grows
  far i := by
    change |f.aim j v d i| ≤ _
    grows [f.ysignal_bound v d i] unfold [aim]
  lo _ := by change _ ≤ f.grain j; grows
  hi _ := by change f.grain j ≤ _; grows

end Step
end OAI.NumberTheory.EllipticRank.Geo
