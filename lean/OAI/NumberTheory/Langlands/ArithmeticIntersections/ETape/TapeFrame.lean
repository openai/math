module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.TwoPlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
import Mathlib.Tactic.Ring

/-!
## Offset frames on an emitter tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Offset Filter

/-- Source frame. -/
@[instance_reducible] def frameT (t : ETape P L) (w : ℝ) : Frame R where
  U a := t.T (w+a)
  step i a b := t.radT (prime i) (w+a) (w+b)
  V := t.T w
  leg i a := t.radT (prime i) w (w+a)

/-- Frame on a slot. -/
@[instance_reducible] def frameS (t : ETape P L) (B : Box L) (w : ℝ) : Frame R where
  U a := t.S B (w+a)
  step i a b := t.radS (prime i) B (w+a) (w+b)
  V := t.S B w
  leg i a := t.radS (prime i) B w (w+a)

namespace Laws

variable (h : t.Laws)
include h

theorem good (hp : P.Valid) (B w) : (t.frameS B w).Good (places P) where
  same := (eventually_ge_atTop 0).mono fun _ ha _ hb _ =>
    h.radS_trans _ _ (le_add_of_nonneg_right ha) (add_le_add_right hb _)
  swap := (eventually_ge_atTop 0).mono fun _ ha =>
    h.radS_comm _ _ _ (le_add_of_nonneg_right ha) (le_add_of_nonneg_right ha) (by ring)
  cp := Offset.cp hp
  step := (eventually_ge_atTop 0).mono fun _ ha _ =>
    h.sharp _ _ (add_le_add_right (le_add_of_nonneg_right ha) _)
  leg := (eventually_ge_atTop 0).mono fun _ ha _ =>
    h.sharp _ _ (le_add_of_nonneg_right ha)

theorem maps_ev (B) {w} (hw : 0 ≤ w) :
    (t.frameS B w).Maps (t.frameT w) (fun a => t.ev B (w+a)) (t.ev B w) :=
  (eventually_ge_atTop 0).mono fun _ ha _ =>
    (h.ev_radT _ _ hw (le_add_of_nonneg_right ha)).symm

theorem maps_rad (p B) {u w} (huw : u ≤ w) :
    (t.frameS B w).Maps (t.frameS B u) (fun a => t.radS p B (u+a) (w+a)) (t.radS p B u w) :=
  (eventually_ge_atTop 0).mono fun _ ha _ =>
    h.radS_comm _ _ _ huw (le_add_of_nonneg_right ha) (by ring)

theorem maps_res {B C} (w) (hle : C ≤ B) :
    (t.frameS C w).Maps (t.frameS B w) (fun a => t.res B C (w+a)) (t.res B C w) :=
  (eventually_ge_atTop 0).mono fun _ ha _ =>
    (h.res_radS _ hle (le_add_of_nonneg_right ha)).symm

end Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
