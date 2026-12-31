module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame.Descent
import Mathlib.Tactic.Linarith

/-!
# Front equations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace Front.Good

variable {f : Front s} (h : f.Good P r)
include h

theorem frameT_fits (hw : 0 ≤ w) : (s.frameT w).Fits where
  same := (eventually_ge_atTop 0).mono fun _ ha _ hb _ =>
    radT_trans h.box.shaft _ hw (le_add_of_nonneg_right ha) (add_le_add_right hb _)
  swap := (eventually_ge_atTop 0).mono fun _ ha =>
    radT_comm h.box.shaft _ _ hw (le_add_of_nonneg_right ha)
      (le_add_of_nonneg_right ha) (by ring)

theorem maps_radT (p) (hu : 0 ≤ u) (le : u ≤ w) :
    (s.frameT w).Maps (s.frameT u) (fun a => s.radT p (u+a) (w+a)) (s.radT p u w) :=
  (eventually_ge_atTop 0).mono fun _ ha _ =>
    radT_comm h.box.shaft _ _ hu le (le_add_of_nonneg_right ha) (by ring)

theorem maps_ev (B) (hw : 0 ≤ w) :
    (f.fr B w).Maps (s.frameT w) (fun a => s.inTail B (w+a)) (f.out.ev B w) :=
  (h.frame ..).descend (h.frameT_fits hw) ((large w B.mass).mono fun _ ha _ hb _ =>
    h.box.step_in _ ha (add_le_add_right hb _))

theorem maps_res (w) (le : C ≤ B) :
    (f.fr C w).Maps (f.fr B w) (fun a => s.up B C (w+a)) (f.out.res B C w) :=
  (h.frame ..).descend (h.frame ..).toFits ((large w B.mass).mono fun _ ha _ hb _ =>
    (h.box.up_step _ le ha (add_le_add_right hb _)).symm)

theorem maps_rad (p B) (le : u ≤ w) :
    (f.fr B w).Maps (f.fr B u) (fun a => s.step B p (u+a) (w+a)) (f.out.rad p B u w) :=
  (h.frame ..).descend (h.frame ..).toFits ((large u B.mass).mono fun _ ha _ hb _ =>
    h.box.step_sq _ _ ha (add_le_add_left le _) (add_le_add_right hb _) (by ring))

theorem res_self (B w) : f.out.res B B w = aid _ :=
  (h.frame ..).eq (h.maps_res w le_rfl) (Frame.maps_id _)
    ((large w B.mass).mono fun _ ha => h.box.up_id ha)

theorem res_res (w) (hc : C ≤ B) (hd : D ≤ C) :
    f.out.res C D w ≫ₐ f.out.res B C w = f.out.res B D w :=
  (h.frame ..).eq ((h.maps_res w hd).seq (h.maps_res w hc))
    (h.maps_res w (hd.trans hc)) ((large w B.mass).mono fun _ ha => h.box.up_tr hc hd ha)

theorem res_ev (le : C ≤ B) (hw : 0 ≤ w) :
    f.out.res B C w ≫ₐ f.out.ev B w = f.out.ev C w :=
  (h.frame ..).eq ((h.maps_res w le).seq (h.maps_ev B hw)) (h.maps_ev C hw)
    ((large w B.mass).mono fun _ ha => h.box.up_in le ha)

theorem rad_self (p B u) : f.out.rad p B u u = aid _ :=
  (h.frame ..).eq (h.maps_rad p B le_rfl) (Frame.maps_id _)
    ((large u B.mass).mono fun _ ha => h.box.step_id p ha)

theorem rad_trans (p B) (huv : u ≤ v) (hvw : v ≤ w) :
    f.out.rad p B v w ≫ₐ f.out.rad p B u v = f.out.rad p B u w :=
  (h.frame ..).eq ((h.maps_rad p B hvw).seq (h.maps_rad p B huv)) (h.maps_rad p B (huv.trans hvw))
    ((large u B.mass).mono fun _ ha =>
      h.box.step_tr p ha (add_le_add_left huv _) (add_le_add_left hvw _))

theorem rad_comm (p q B) {v'} (hv : u ≤ v) (hv' : u ≤ v') (e : v-u = w-v') :
    f.out.rad q B v w ≫ₐ f.out.rad p B u v = f.out.rad p B v' w ≫ₐ f.out.rad q B u v' :=
  (h.frame ..).eq ((h.maps_rad q B (by linarith)).seq (h.maps_rad p B hv))
    ((h.maps_rad p B (by linarith)).seq (h.maps_rad q B hv')) ((large u B.mass).mono fun _ ha =>
      h.box.step_sq p q ha (add_le_add_left hv _) (add_le_add_left hv' _) (by linarith))

theorem res_rad (p) (hc : C ≤ B) (le : u ≤ w) :
    f.out.res B C w ≫ₐ f.out.rad p B u w = f.out.rad p C u w ≫ₐ f.out.res B C u :=
  (h.frame ..).eq ((h.maps_res w hc).seq (h.maps_rad p B le))
    ((h.maps_rad p C le).seq (h.maps_res u hc)) ((large u B.mass).mono fun _ ha =>
      h.box.up_step p hc ha (add_le_add_left le _))

theorem ev_rad (p B) (hu : 0 ≤ u) (le : u ≤ w) :
    f.out.ev B w ≫ₐ s.radT p u w = f.out.rad p B u w ≫ₐ f.out.ev B u :=
  (h.frame ..).eq ((h.maps_ev B (hu.trans le)).seq (h.maps_radT p hu le))
    ((h.maps_rad p B le).seq (h.maps_ev B hu)) ((large u B.mass).mono fun _ ha =>
      (h.box.step_in p ha (add_le_add_left le _)).symm)

end Front.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
