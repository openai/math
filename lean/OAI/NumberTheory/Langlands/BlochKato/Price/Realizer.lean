module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairRank
public import OAI.NumberTheory.Langlands.BlochKato.Price.Thermal

/-! # Thermal profile realization API -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

section

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {R : Room k s} {i j : s}
  {C : Venue (o k)}
  {B : TFun C.ac.op (R.toPre.venue i)} {A : TFun C (R.toPre.venue j)}
  (m : PairMap R.toPre i j B A)

theorem PairMap.pays (l : VLinear A) (r : Rank C) {w : ℝ} (hw : 0 < w)
    (price : ∀ ⦃X Y⦄ (f : Mor X Y), R.h (m.val f) = (r.val f : ℝ) ^ w) :
    r.Pays w := by
  intro a
  have e : ‖(a : k)‖ = (r.val (C.scalar a) : ℝ) ^ w := by
    rw [← price, Venue.scalar, m.scale l, Room.h, R.ground, m.h_unit, mul_one]
    rfl
  rw [e, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hw.ne', Real.rpow_one]

end

/-- Realization, domination API (also used for arcs). -/
class VenueRealizer : Prop where
  occurs {k I : Type} [NormedField k] [IsUltrametricDist k]
      {s : Set I} {R : Room k s} {i j : s} {C : Venue (o k)}
      {B : TFun C.ac.op (R.toPre.venue i)} {A : TFun C (R.toPre.venue j)}
      (m : PairMap R.toPre i j B A) (l : VLinear A) (r : Rank C)
      {w : ℝ} (hw : 0 < w)
      (price : ∀ ⦃X Y⦄ (f : Mor X Y), R.h (m.val f) = (r.val f : ℝ) ^ w) :
    r.Occurs i.val j.val w (R.profile.cut {i.val, j.val})
  to_room {k I : Type} [NormedField k] [IsUltrametricDist k] [DecidableEq I]
      {C : Venue (o k)} (r : Rank C) {i j : I} (d : i ≠ j)
      {w : ℝ} (hw : 0 < w) (pay : r.Pays w) :
    ∃ R : Room k ({i, j} : Set I),
      R.width {i, j} = w ∧ R.profile = r.profile i j w

end OAI.NumberTheory.Langlands.BlochKato.Price
