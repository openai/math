module

public import OAI.NumberTheory.BSD.C03.Realize.Bill
public import OAI.NumberTheory.BSD.C03.Realize.Laws
public import OAI.NumberTheory.BSD.C03.Realize.Transversal
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

private theorem left_bound {L M P : Type*} [RankLat L] [RankLat M] [RankLat P] [Strict P]
    {r : Rect L M P} {d e f} (g : r.Grid d e f) (e_top : e.d ⊤ = 0) (X) :
    negBot (f.extd (r.left X)) ≤ ↑(total M) * negBot (d.extd X) := by
  by_cases h : d.reg X
  · rw [d.extd_eq h, f.extd_eq (g.reg_left h), g.d_left h, e_top, mul_zero, add_zero,
      negBot_coe, negBot_coe, mul_comm (d.d X), ← WithTop.coe_mul, mul_neg]
  by_cases hm : total M = 0
  · have : r.left X = ⊥ := (eq_of_len_eq bot_le (by simp [hm])).symm
    rw [this, hm, Degree.extd_bot, negBot_zero, WithTop.coe_zero, zero_mul]
  · rw [d.extd_not h, negBot_bot, WithTop.mul_top (by simpa)]
    exact le_top

variable {V : Type} {ν : V → ℝ} (R : Raw ν) [hR : R.Laws]

structure Rebid where
  D (x) (Z : R.Ref x) : Degree (R.Cut x)
  closed (x) : (D x 0).Closed
  nonpos (x X) : (D x 0).reg X → (D x 0).d X ≤ 0
  le (x X) : (R.deg x 0).reg X →
    (D x 0).reg X ∧ (R.deg x 0).d X ≤ (D x 0).d X
  prod {x y} (X Y) :
    (D (R.P.prod x y) 0).extd (R.prodCut X Y) = (D x 0).extd X + (D y 0).extd Y
  grid (x y) : ∃ r, Rect.box r = (@box _ _ R x y) ∧
    r.Grid (D x 0) (D y 0) (D (x ⊗ₚ y) 0)
  reg (x Z X) : (D x Z).reg X ↔ (D x 0).reg X
  lip (x Z) : ∃ L : ℝ, ∀ X Y, (D x 0).reg X → (D x 0).reg Y →
    |((D x Z).d X - (D x 0).d X) - ((D x Z).d Y - (D x 0).d Y)| ≤ L * dist X Y
  diff (x Z X) : (R.deg x 0).reg X →
    (D x Z).d X - (D x 0).d X = (R.deg x Z).d X - (R.deg x 0).d X

namespace Rebid

variable {R} (S : R.Rebid) {x y : R.P.Obj}

def k : R.Heights := fun x X => negBot ((S.D x 0).extd X)

theorem nonpos_extd (x X) : (S.D x 0).extd X ≤ 0 := by
  by_cases h : (S.D x 0).reg X
  · rw [Degree.extd_eq _ h, ← WithBot.coe_zero, WithBot.coe_le_coe]
    exact S.nonpos _ _ h
  · rw [Degree.extd_not _ h]
    exact bot_le

theorem le_extd (x X) : negTop (R.h x X) ≤ (S.D x 0).extd X := by
  rw [← R.extd_zero]
  by_cases h : (R.deg x 0).reg X
  · rw [Degree.extd_eq _ h, Degree.coe_le_extd]
    exact S.le _ _ h
  · rw [Degree.extd_not _ h]
    exact bot_le

theorem zero (x X) (h : R.h x X = 0) : (S.D x 0).extd X = 0 :=
  le_antisymm (S.nonpos_extd ..) (by simpa only [h, negTop_zero] using S.le_extd x X)

theorem top (x) : (S.D x 0).d ⊤ = 0 := by
  simpa using S.zero _ _ (hR.top x)

theorem iso (e : x ≅ₚ y) (X) :
    (S.D y 0).extd ((R.F.map e.hom).map X) = (S.D x 0).extd X := by
  apply ((S.D (R.P.prod x y) 0).pull
    (R.F.prodIso x y).symm).extd_iso_of_graph _ _ S.prod (R.F.mapIso e)
  · rw [Degree.extd_top, S.top]
    exact S.zero _ _ (hR.h_graph e.hom)
  · rw [Degree.extd_top, Degree.extd_top, S.top, S.top]

/-- The variation formula for the new degrees holds even at cuts that have
only now become regular. -/
theorem diff_eq (x Z X) (hx : (S.D x 0).reg X) :
    (S.D x Z).d X - (S.D x 0).d X = R.bonus x Z X := by
  obtain ⟨L, lip⟩ := S.lip x Z
  have aux : ∀ Y ∈ closure {Y | (R.deg x 0).reg Y},
      |(S.D x Z).d X - (S.D x 0).d X - R.bonus x Z Y| ≤ L * dist X Y := by
    apply Set.subset_def.mp
    refine closure_minimal ?_ (isClosed_le
      (continuous_const.sub ((R.con x).continuous_bonus Z)).abs
      (continuous_const.mul (continuous_const.dist continuous_id')))
    intro Y hy
    have h := lip X Y hx (S.le x Y hy).1
    rw [S.diff x Z Y hy, R.d_diff Z 0 hy] at h
    simp only [bonus, Console.bonus_zero, sub_zero] at h
    exact h
  simpa only [dist_self, mul_zero, abs_nonpos_iff, sub_eq_zero] using aux X (R.dense x 0 X)

theorem extd (x Z X) :
    (S.D x Z).extd X = (R.con x).bill (S.k x) Z X := by
  rw [Console.bill, k, negTop_negBot]
  by_cases h : (S.D x 0).reg X
  · rw [Degree.extd_eq _ ((S.reg x Z X).mpr h), Degree.extd_eq _ h, ← WithBot.coe_add,
      WithBot.coe_eq_coe, ← sub_eq_iff_eq_add']
    exact S.diff_eq x Z X h
  · rw [Degree.extd_not _ h, Degree.extd_not _ ((S.reg x Z X).not.mpr h), WithBot.bot_add]

theorem candidate : R.Candidate S.k where
  nonneg x X := negBot_nonneg.mpr (S.nonpos_extd x X)
  bot x := by rw [k, Degree.extd_bot, negBot_zero]
  top x := by rw [k, Degree.extd_top, S.top, WithBot.coe_zero, negBot_zero]
  lsc x := negBot_lsc (S.closed x).usc
  angle x := by
    rw [(R.con x).angle_iff]
    simp_rw [← S.extd]
    intro Z X Y
    exact (S.D x Z).supermod_extd X Y
  prod X Y := by rw [k, S.prod, negBot_add, k, k]
  le x X := negBot_le.mpr (S.le_extd x X)
  iso e X := by rw [k, S.iso, k]
  left x y X := by
    obtain ⟨r, box_eq, g⟩ := S.grid x y
    rw [left, ← box_eq, Rect.box_top_right]
    exact left_bound g (S.top y) X
  right x y Y := by
    obtain ⟨r, box_eq, g⟩ := S.grid x y
    rw [right, ← box_eq, Rect.box_top_left]
    exact left_bound g.swap (S.top x) Y

theorem eq_of_rigid (hr : R.Rigid) (x Z) : S.D x Z = R.deg x Z := by
  apply Degree.extd_ext
  intro X
  rw [R.extd, S.extd, funext (hr _ S.candidate x)]
  rfl

end Rebid
end OAI.NumberTheory.BSD.Realize.Raw
