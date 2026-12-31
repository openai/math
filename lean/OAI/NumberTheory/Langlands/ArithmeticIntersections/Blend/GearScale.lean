module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Three scaling actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

abbrev Factor := {x : ℝ // 0 < x}

namespace Lens

variable (k : Factor)

/-- Width unchanged, pure shift in log-frequency by `log k`,
window duration scaled by k. -/
@[implicit_reducible] def vertical : Lens where
  b := 1
  k := k
  d := Real.log k
  bpos := one_pos
  k_eq := by rw [one_mul, Real.exp_log k.property]
  width x := x
  time x := k * x
  band I := I.shift (Real.log k)
  width_eq _ := (one_mul _).symm
  time_eq _ := rfl
  band_eq _ := rfl

/-- Frequency unchanged; contract ages, widths and window durations together. -/
@[implicit_reducible] def contract : Lens where
  b := k
  k := k
  d := 0
  bpos := k.property
  k_eq := by rw [Real.exp_zero,mul_one]
  width x := k * x
  time x := k * x
  band I := I
  width_eq _ := rfl
  time_eq _ := rfl
  band_eq _ := by simp

/-- The same as `Lens.shrink (exp (-d))`, but explicitly targeting
log-frequency translation by d. -/
@[implicit_reducible] def travel (d : ℝ) : Lens where
  b := Real.exp (-d)
  k := 1
  d := d
  bpos := Real.exp_pos _
  k_eq := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  width x := Real.exp (-d) * x
  time x := x
  band I := I.shift d
  width_eq _ := rfl
  time_eq _ := (one_mul _).symm
  band_eq _ := rfl

end Lens

namespace Gear

section Travel

variable (P) (d : ℝ)

/-- Same arithmetic; use for travel leg of stationarization. -/
@[implicit_reducible] def travel : Gear P P where
  toAddMap := (Map.id R).toAddMap
  lens := .travel d
  red _ _ _ :=
    { app := fun _ => .refl _
      natural := fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm }
  mass := 1
  nonneg := zero_le_one

lemma travel_rigid : (travel P d).Rigid where
  deg _ := (mul_one _).trans (one_mul _).symm
  rank _ := (one_mul _).symm
  neutral _ h := h.of_iso (.refl _)

lemma travel_slides : (travel P d).Slides :=
  fun _ _ _ _ _ _ _ _ _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm

end Travel

end Gear

/-- Inputs for scaling: arithmetic scaling c, times scale reciprocally. -/
structure Scaled (z : Lens) (P : PrimePlaces R) {c : Factor} (Q : PrimePlaces (R.scale c)) :
    Prop where
  factor : ↑c * z.k = (1 : ℝ)
  place (p) : Q.place p = (P.place p).scale c

namespace Scaled

variable {z : Lens} {c : Factor} {Q : PrimePlaces (R.scale c)} (h : Scaled z P Q)
include h

lemma scales (p) : (P.place p).Scales (Q.place p) c := by
  rw [h.place]
  exact Place.scales_scale ..

lemma time (a) : ↑c * z.time a = a := by rw [z.time_eq, ← mul_assoc, h.factor, one_mul]

@[implicit_reducible] def gear : Gear P Q where
  toAddMap := (R.scaleMap c).toAddMap
  lens := z
  red p a b := (h.scales p).reshape.reduceAI (h.time a) (h.time b)
  mass := 1
  nonneg := zero_le_one

lemma rigid : h.gear.Rigid where
  deg X := by
    change (c : ℝ) * R.deg X * z.k = 1 * R.deg X
    rw [mul_right_comm, h.factor]
  rank _ := (one_mul _).symm
  neutral A hn := ((A.scale_neutral c).mpr hn).of_iso (.refl _)

lemma slides : h.gear.Slides :=
  fun p a b a' b' X _ _ _ => ((h.scales p).slide_square
    (h.time a) (h.time b) X (h.time a') (h.time b')).symm

/-- Tape after scaling. The particular bundle identification matters
for tracking the reference tape degrees. -/
@[implicit_reducible]
def tape (t : ETape P L) : ETape Q L where
  mult := t.mult * z.b
  T w := (t.T (z.width w)).scale c
  S B w := (t.S (z.box B) (z.width w)).scale c
  ev _ _ := t.ev _ _
  res _ _ _ := t.res _ _ _
  radT p _ _ := t.radT p _ _
  radS p _ _ _ := t.radS p _ _ _
  cross p B C w a b :=
    h.gear.loom.loc p a b
      (A := fun _ => t.S (z.box C) (z.width w))
      (B := fun _ => t.S (z.box B) (z.width w))
      (A' := (t.S (z.box C) (z.width w)).scale c)
      (B' := (t.S (z.box B) (z.width w)).scale c)
      (IsoA.refl _) (IsoA.refl _) (fun _ => t.cross p _ _ _ _ _)

def route (t : ETape P L) : h.gear.loom.Route (fun _ => t) (h.tape t) where
  mult := (one_mul _).symm
  slot _ _ := IsoA.refl _
  tape _ := IsoA.refl _
  ev := by intros; apply Gear.send_eq; exact AF.carries_map ..
  res := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radT := by intros; apply Gear.send_eq; exact AF.carries_map ..
  radS := by intros; apply Gear.send_eq; exact AF.carries_map ..
  cross := by intros; rfl

end Scaled

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
