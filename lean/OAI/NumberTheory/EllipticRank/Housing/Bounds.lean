module

public import OAI.NumberTheory.EllipticRank.Housing.Basic
public import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Env.Valid

variable {e : Env} (v : e.Valid)
include v

theorem small :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi⟩

theorem scales :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 ∧
    1 / e.s ^ 1000 ≤ e.zmin ∧ e.zmin ≤ e.M ∧
    0 < e.eps ∧ e.eps * e.M ^ 10 ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi, v.z_lo, v.m_lo, v.eps_pos, v.eps_hi⟩

open Lean.Parser.Tactic

/-- Shorthand for magnitude profile of lcash with `only`, unfold
and scale hints for Housing. First explicit argument proves `e.Valid`.
-/
syntax &"housing" Lean.Parser.Tactic.optConfig term:max (" [" term,* "]")?
    (colGt " unfold" " [" ident,* "]")? : tactic
macro_rules
| `(tactic| housing $c:optConfig $vv $[[$ts,*]]? $[unfold [$ds,*]]?) =>
  let ts := ts.map (·.getElems) |>.getD #[]
  let ds := ds.map (·.getElems) |>.getD #[]
  `(tactic| mcash $c:optConfig only [scales $vv, $ts,*] unfold
      [Env.delta, Env.guard, Env.margin, Env.dust, $ds,*])

theorem M_pos : 0 < e.M := by housing v

theorem z_pos : 0 < e.zmin := by housing v

theorem d_pos : 0 < e.d := by cash [v.d_lo]

theorem d_real_pos : 0 < (e.d : ℝ) := by cash [v.d_lo]

theorem delta_pos : 0 < e.delta :=
  mul_pos v.eps_pos (pow_pos v.s_pos _)

theorem guard_pos : 0 < e.guard := pow_pos v.s_pos _
theorem margin_pos : 0 < e.margin := pow_pos v.s_pos _
theorem dust_pos : 0 < e.dust := pow_pos v.s_pos _

theorem guard_lt : e.guard < 1 := by housing v

end Env.Valid

variable {d : ℕ}

def Rect.Solid (R : Rect d) : Prop := ∀ i, 0 < R.w i
def Cell.Solid (x : Cell d) : Prop := x.box.Solid

def Cell.core (x : Cell d) (s : ℝ) : Cell d :=
  {x with box := x.box.core s}

@[simp] theorem Rect.core_zero (R : Rect d) : R.core 0 = R := by
  ext <;> simp [core]

@[simp] theorem Cell.core_zero (x : Cell d) : x.core 0 = x := by simp [core]

@[simp] theorem Cell.withH_tag (x : Cell d) (h : ℝ) (i : Tag) :
    (x.withH h).tag i = if i = 0 then h else x.tag i := rfl
@[simp] theorem Cell.withH_box (x : Cell d) (h : ℝ) : (x.withH h).box = x.box := rfl
@[simp] theorem Cell.withH_z (x : Cell d) (h : ℝ) : (x.withH h).z = x.z := rfl
@[simp] theorem Cell.withH_payload (x : Cell d) (h : ℝ) : (x.withH h).payload = x.payload := rfl

variable {s : ℝ}

theorem Rect.Solid.core {R : Rect d} (h : R.Solid) (hs : s < 1) :
    (R.core s).Solid :=
  fun i => mul_pos (sub_pos.mpr hs) (h i)

theorem Cell.Solid.core {x : Cell d} (h : x.Solid) (hs : s < 1) :
    (x.core s).Solid := Rect.Solid.core h hs

theorem Rect.Solid.vol_pos {R : Rect d} (h : R.Solid) : 0 < R.vol :=
  Finset.prod_pos fun i _ => h i

theorem Rect.core_vol (R : Rect d) (s : ℝ) :
    (R.core s).vol = (1-s)^d * R.vol := by
  simp [vol, core, Finset.prod_mul_distrib]

variable {e : Env} {x : Cell e.d} {b : Brick e.d}

theorem GoodCell.z_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.z :=
  v.z_pos.trans_le hx.z_lo

theorem GoodCell.solid (hx : GoodCell e x) (v : e.Valid) : x.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hx.lo i)

theorem GoodCell.vol_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.box.vol :=
  Rect.Solid.vol_pos (hx.solid v)

theorem GoodCell.payload_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.payload :=
  div_pos (hx.vol_pos v) (pow_pos (hx.z_pos v) _)

theorem GoodBrick.solid (hb : GoodBrick e b) (v : e.Valid) : b.box.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hb.lo i)

theorem GoodCell.withH (hx : GoodCell e x) (v : e.Valid) {h : ℝ} (hh : |h| ≤ 1) :
    GoodCell e (x.withH h) :=
  { hx with
    tag_bdd := fun i => by
      rw [Cell.withH_tag]
      split
      · cash [v.d_lo]
      · exact hx.tag_bdd i }

end OAI.NumberTheory.EllipticRank.Housing
