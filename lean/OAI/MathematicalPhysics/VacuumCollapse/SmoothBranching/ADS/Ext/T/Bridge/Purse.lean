module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Budget for torus feedback

The feedback loop is **finite**. First, run it with only the Solo waves, to a
high target precision. Then include Reserve; due to the disturbance incurred
at this insertion we will run the loop again; finally insert Tanner and run
it a third time.

Here we manage just the budgets (`advance`). Allow ourselves, rather
generously:

* width loss `10^80` (factor on width exponent) at each turn;
* precision loss at insertion, to slightly above the threshold for the
  step we're going on to;
* only half an energy unit of precision improvement per turn otherwise
  (until we reach our target).

Widths are in d (block zoom) units. Precision or energy exponents use a
common unit proportional to junction cost K in base F. We absorb both log
bases in this file and work in zoom units only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open J.Anchor

/-- Budget for a single campaign. -/
structure Purse where
  freq : ℝ
  pos : 0 < freq
  fee : ℝ
  target : ℝ

namespace Purse

variable [Request] [Design] [Block] (b : Purse)

/-- Room for growing the width exponent, including on insertions. -/
structure Good : Prop where
  bottom : (s 470 : ℝ) ≤ b.fee
  length : s 234 * b.fee ≤ b.target
  top : s 244 * b.target ≤ b.freq

/-- Energy unit. -/
def E : ℝ := b.freq * s 230

/-- High precision. -/
def top : ℝ := b.freq * s 231.96

theorem E_pos : 0 < b.E := by unfold E; price [b.pos]

theorem top_pos : 0 < b.top := by unfold top; price [b.pos]

/-- Width loss factor for one pass. -/
abbrev factor : ℝ := 10 ^ 80

/-- Admissible width for presenting a candidate. A campaign can aim
precisely for width exponent `b.target` at the end. -/
def Allowed (r : ℝ) : Prop := factor * b.fee ≤ r ∧ r ≤ b.target

variable [Forecast]

/-- Junction parameters. -/
def par : J.Params := ⟨firstMenu, b.freq, b.pos⟩

/-- Precision reached at least upon a fresh insertion at this step. -/
def floor (t : Step) : ℝ := Step.floor b.par t + 0.05 * b.E

variable [Forecast.Ready]

theorem v {q : ℚ} (hq : Menu.Valid q) : b.par.v q = s q :=
  congrArg Nat.cast (firstMenu_v hq)

theorem par_cost : b.par.fy b.par.cost = b.E := by
  unfold J.Params.cost
  rw [b.v (by decide +kernel)]
  rfl

theorem floor_ge (t : Step) : 1.8 * b.E ≤ b.floor t := by
  cases t <;>
    simp (disch := decide +kernel) only [floor, Step.floor, length,
      J.Params.fy, J.Params.cost, b.v, E] <;>
    unfold par <;>
    price [b.pos]

theorem floor_insert (t : Step) :
    b.floor t + 0.07 * b.E ≤ Step.insert b.par t := by
  cases t <;>
    simp (disch := decide +kernel) only [floor, Step.insert, Step.floor, length,
      J.Params.fy, J.Params.cost, b.v, E] <;>
    unfold par <;>
    price [b.pos]

theorem floor_top (t : Step) : b.floor t ≤ b.top := by
  cases t <;>
    simp (disch := decide +kernel) only [floor, Step.floor, length,
      J.Params.fy, J.Params.cost, b.v, E, top] <;>
    unfold par <;>
    price [b.pos]

theorem par_ceiling (h : b.Good) : factor * b.target ≤ ceiling b.par := by
  unfold ceiling
  rw [b.v (by decide +kernel)]
  change _ ≤ b.freq * _
  price [b.pos, h.top]

theorem par_min (h : b.Good) : b.fee ≤ b.par.fy ((b.par.v 243)⁻¹) := by
  rw [b.v (by decide +kernel)]
  change _ ≤ b.freq * _
  price [h.bottom, h.top, h.length]

theorem par_max : b.top ≤ b.par.fy (b.par.v 231.98) := by
  rw [b.v (by decide +kernel)]
  change _ ≤ b.freq * _
  unfold top; price [b.pos]

/-- Campaign moves. On a step without an insertion use (at least) a half
unit improvement if still coming up to target; on an insertion pass through
target precision first. -/
def Move (t : Step) (q : ℝ) (t' : Step) (q' : ℝ) : Prop :=
  (t' = t ∧ q' ≤ q + 0.5 * b.E) ∨
  (t.Next t' ∧ q = b.top ∧ q' = b.floor t')

structure Valid (t : Step) (r q : ℝ) : Prop where
  fee : b.Allowed r
  precision : q ∈ Set.Icc (b.floor t) b.top

structure Campaign (C : Step → ℝ → ℝ → Prop) : Prop where
  seed {r : ℝ} : b.Allowed r → C .solo r (b.floor .solo)
  pass {t t' : Step} {r r' q q' : ℝ} :
    b.Valid t r q → C t r q →
    b.Valid t' r' q' → factor * r ≤ r' → b.Move t q t' q' → C t' r' q'

/-- End a Tanner campaign at target width and high precision. -/
theorem advance {C : Step → ℝ → ℝ → Prop} (h : b.Good) (hc : b.Campaign C) :
    b.Valid .tanner b.target b.top ∧ C .tanner b.target b.top := by
  let n := s 232
  let maxLen := (((n + 1) + n) + 1) + n
  let r (i : ℕ) := factor ^ (i + 1) * b.fee
  have fp : 0 < b.fee := by price [h.bottom]
  have step (i) : factor * r i ≤ r (i + 1) := by
    unfold r; rw [pow_succ' _ (i + 1), mul_assoc]
  have ok (i) (hi : i ≤ maxLen + 1) : b.Allowed (r i) := by
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ fp.le
      calc
        factor = factor ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by price []) (by omega)
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ fp.le) h.length
      unfold maxLen n at hi
      price [hi]

  -- Run a step of the campaign to target precision. Repeat n times.
  let Done (t : Step) (i : ℕ) :=
    b.Valid t (r i) b.top ∧ C t (r i) b.top
  have play {t i} (hi : i + n ≤ maxLen) (hs : C t (r i) (b.floor t)) :
      Done t (i + n) := by
    let q (j : ℕ) := min b.top (b.floor t + (j : ℝ) * (0.5 * b.E))
    have fee (j) (hj : j ≤ n) : b.Valid t (r (i + j)) (q j) := by
      refine ⟨ok _ (by omega), le_min (b.floor_top _) ?_, min_le_left _ _⟩
      have := b.E_pos
      exact le_add_of_nonneg_right (by positivity)
    have through (j) (hj : j ≤ n) : C t (r (i + j)) (q j) := by
      induction j with
      | zero =>
        unfold q; rw [Nat.cast_zero, zero_mul, add_zero (b.floor _), min_eq_right (b.floor_top _)]
        exact hs
      | succ j ih =>
        have hk := Nat.le_of_succ_le hj
        refine hc.pass (fee _ hk) (ih hk) (fee _ hj) (step (i + j)) (.inl ⟨rfl, ?_⟩)
        unfold q; price [b.E_pos]
    have hit : q n = b.top := by
      apply min_eq_left
      have ha := b.floor_ge t
      unfold n top
      unfold E at ha ⊢
      price [ha, b.pos]
    unfold Done
    rw [← hit]; exact ⟨fee _ le_rfl, through _ le_rfl⟩

  have insert {t t' : Step} {i} (nxt : t.Next t') (hi : i + 1+n ≤ maxLen)
      (s : Done t i) : Done t' (i + 1+n) :=
    play hi (hc.pass s.1 s.2
      ⟨ok _ (by omega), le_rfl, b.floor_top _⟩
      (step i) (.inr ⟨nxt, rfl, rfl⟩))
  have solo : Done .solo n := by
    simpa only [Nat.zero_add] using play (by omega) (hc.seed (ok 0 (by omega)))
  have last : Done .tanner maxLen :=
    insert .tanner le_rfl (insert .reserve (by omega) solo)

  -- One last regular pass to aim for target width.
  have next := ok _ le_rfl
  have v : b.Valid .tanner b.target b.top :=
    ⟨⟨next.1.trans next.2, le_rfl⟩, last.1.precision⟩
  exact ⟨v, hc.pass last.1 last.2 v
    ((step _).trans next.2) (.inl ⟨rfl, by price [b.E_pos]⟩)⟩

end Purse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
