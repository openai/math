module
public import OAI.Geometry.PlaneColoring.Pipes.ArrayPlan.ArrayLayout
public import OAI.Geometry.PlaneColoring.Book.Gap
public import OAI.Geometry.PlaneColoring.Regal.Plan

/-! Embed any angle pair as fixed directions of a plan. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
open Fan Book Regal

public lemma lot_valid (w : Bool) (d : GapI) : Valid (lot w d) := by
  constructor <;> revert w d <;> decide

public lemma zero_fixed (w : Bool) (d : GapI) :
    (0 : D).fixed (lot w d) := by
  unfold D.fixed D.ok fixedPhase; revert w d; decide

public lemma axis_fixed (w : Bool) {d : GapI} (h : d.valid) :
    (axis w d).fixed (lot w d) := by
  unfold D.fixed D.ok fixedPhase; revert w d; decide

def phase (w : Bool) (u x : ℝ) (i : J) : ℝ :=
  if i = 0 then u else if w then
    if i = 1 then u + x/2 else if i = 2 then u + x else u + (x+1)/2
  else u + x

lemma pairs (w : Bool) (d : GapI) (i j : J) : i < j → j < h (lot w d) →
    (w = false ∧ i = 0 ∧ j = 1) ∨
      (w = true ∧ ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
                   (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
                   (i = 2 ∧ j = 3))) := by
  cases w <;> revert d i j <;> decide

lemma ordered {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) (w : Bool) (d : GapI) :
    Ordered (lot w d) (phase w u x) := by
  obtain ⟨hx, hx'⟩ := hx
  constructor
  · intro i j ij jh
    rcases pairs w d i j ij jh with ⟨rfl,rfl,rfl⟩ |
      ⟨rfl, (⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩)⟩ <;>
      simp [phase] <;> linarith
  · intro j _
    simp [phase]
    split_ifs <;> linarith

lemma offset (w : Bool) (u : ℝ) (b : Ang) {d : GapI} (hd : d = gapI (gap u b)) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      ((phase w u x (axis w d).j + (axis w d).k.toNat : ℝ) : Ang) = b := by
  have cases' (w' : Bool) (e : Gap) :
      let a := axis w' (gapI e)
      let z : ℤ := a.k.toNat
      (a.j = 0 ∧ e = 2*z) ∨
        (a.j = (if w' then 2 else 1) ∧ e = 2*z + 1) := by
    revert w' e; decide
  have c := cases' w (gap u b)
  rw [← hd] at c
  rcases c with ⟨j, h⟩ | ⟨j, h⟩
  · rw [gap_eq_even] at h
    refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [j, phase, coe_natCast, h]
  · rw [gap_eq_odd] at h
    obtain ⟨x, hx, e⟩ := h
    refine ⟨x, hx, ?_⟩
    have : phase w u x (axis w d).j = u+x := by rw [j]; cases w <;> rfl
    rw [this, add_right_comm, e]
    simp [coe_natCast]

public theorem exists_plan (wave : Bool) (x : ℂ) (ix : FiniteModel.Ix)
    {a b : Ang} {d : GapI} (h : d = gapI (gap a b)) :
    ∃ p : Plan, p.lot = lot wave d ∧ p.ix = ix ∧ p.base = x ∧
      (∀ i, (p.angle i 0 : Ang) = a) ∧ ∀ i, (p.angle i (axis wave d) : Ang) = b := by
  induction a using QuotientAddGroup.induction_on with | _ u =>
    obtain ⟨t, ht, hb⟩ := offset wave u b h
    let p : Plan := ⟨_, ix, x, phase wave u t, lot_valid wave d, ordered ht u wave d⟩
    refine ⟨p, rfl, rfl, rfl, fun i => ?_, fun i => ?_⟩
    · rw [p.angle_fix (zero_fixed wave d).2]
      change ((u + ↑(0 : Nat) : ℝ) : Ang) = _
      rw [Nat.cast_zero, add_zero]
    · rw [p.angle_fix (axis_fixed wave (by rw [h]; exact valid_gapI _)).2]
      exact hb

end OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
