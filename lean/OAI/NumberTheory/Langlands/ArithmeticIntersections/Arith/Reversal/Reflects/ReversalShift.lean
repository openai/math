module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTorMul
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# Shift comparison arrows under reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

variable {a b c d : ℝ}

theorem map_lineIso (had : a + d = 0) :
    (w.lineBundle d).map (r.bundle (v.lineBundle a)) (h.lineIso had).hom = r.unit.hom :=
  Bundle.Fits.map_lift_hom _

theorem map_lineIso_inv (had : a + d = 0) :
    (r.bundle (v.lineBundle a)).map (w.lineBundle d) (h.lineIso had).inv = r.unit.inv :=
  Bundle.Fits.map_lift_inv _

theorem lineIso_step (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b) :
    w.step c d ≫ₐ (h.lineIso had).hom =
      (h.lineIso hbc).hom ≫ₐ r.map (v.lineBundle a) (v.lineBundle b) (v.step a b) := by
  apply (w.lineBundle c).map_injective (r.bundle (v.lineBundle a))
  rw [Bundle.map_seq _ (w.lineBundle d), Bundle.map_seq _ (r.bundle (v.lineBundle b)),
    h.map_lineIso, h.map_lineIso, w.map_step (by linarith), map_map, v.map_step hab,
    Contra.map_aid]
  exact (Mor.aid_seq r.unit.hom).trans (Mor.seq_aid _).symm

theorem lineIso_bounce (had : a + d = 0) (hda : d + a = 0) :
    (h.symm.lineIso hda).hom ≫ₐ
      r.symm.map (r.bundle (v.lineBundle a)) (w.lineBundle d) (h.lineIso had).inv =
    (r.bounceBundle (v.lineBundle a)).hom := by
  apply (v.lineBundle a).map_injective (r.symm.bundle (r.bundle (v.lineBundle a)))
  rw [Bundle.map_seq _ (r.symm.bundle (w.lineBundle d)), map_map,
    h.symm.map_lineIso, map_lineIso_inv, map_bounceBundle_hom]
  exact r.ret.respects.unit

variable (A B : R.Bundle)

theorem map_shiftIso (had : a + d = 0) :
    ((r.bundle A).shift w d).map (r.bundle (A.shift v a)) (h.shiftIso A had).hom = aid _ :=
  Bundle.Fits.map_lift_hom _

theorem map_shiftIso_inv (had : a + d = 0) :
    (r.bundle (A.shift v a)).map ((r.bundle A).shift w d) (h.shiftIso A had).inv = aid _ :=
  Bundle.Fits.map_lift_inv _

theorem shiftIso_trans (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b) :
    w.trans c d (r.bundle A).obj ≫ₐ (h.shiftIso A had).hom =
      (h.shiftIso A hbc).hom ≫ₐ
        r.map (A.shift v a) (A.shift v b) (v.trans a b A.obj) := by
  apply ((r.bundle A).shift w c).map_injective (r.bundle (A.shift v a))
  rw [Bundle.map_seq _ ((r.bundle A).shift w d), Bundle.map_seq _ (r.bundle (A.shift v b)),
    map_map, map_shiftIso, map_shiftIso, w.map_trans (by linarith), v.map_trans hab,
    Contra.map_aid]
  rfl

theorem shiftIso_nat (had : a + d = 0) (f : Mor A.obj B.obj) :
    (w.shift d).map (r.map A B f) ≫ₐ (h.shiftIso A had).hom =
      (h.shiftIso B had).hom ≫ₐ
        r.map (A.shift v a) (B.shift v a) ((v.shift a).map f) := by
  apply ((r.bundle B).shift w d).map_injective (r.bundle (A.shift v a))
  rw [Bundle.map_seq _ ((r.bundle A).shift w d), Bundle.map_seq _ (r.bundle (B.shift v a)),
    map_map, map_shiftIso, map_shiftIso, w.map_shift_map, v.map_shift_map, map_map]
  exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm

theorem shiftIso_eq (had : a + d = 0) :
    (h.shiftIso A had).hom =
      (r.bundle A).obj ◁ₐ (h.lineIso had).hom ≫ₐ (r.mulBundle A (v.lineBundle a)).hom ≫ₐ
      r.map (A.shift v a) (A.tensor (v.lineBundle a)) (aid _) := by
  apply ((r.bundle A).shift w d).map_injective (r.bundle (A.shift v a))
  rw [map_shiftIso, Bundle.map_seq _ ((r.bundle A).tensor (r.bundle (v.lineBundle a))),
    Bundle.map_seq _ (r.bundle (A.tensor (v.lineBundle a))), map_mulBundle_hom, map_map]
  unfold Bundle.shift
  erw [Bundle.map_from_reframe, Bundle.map_from_reframe, Bundle.map_aid, Mor.seq_aid,
    Bundle.map_tensor, Bundle.map_aid, map_lineIso, Mor.seq_assoc]
  erw [r.mon.runit A.gen, IsoA.inv_hom]

theorem shiftIso_bounce (had : a + d = 0) (hda : d + a = 0) :
    (v.shift a).map (r.bounceBundle A).hom ≫ₐ (h.symm.shiftIso (r.bundle A) hda).hom ≫ₐ
      r.symm.map (r.bundle (A.shift v a)) ((r.bundle A).shift w d) (h.shiftIso A had).inv =
    (r.bounceBundle (A.shift v a)).hom := by
  apply (A.shift v a).map_injective (r.symm.bundle (r.bundle (A.shift v a)))
  rw [Bundle.map_seq _ ((r.symm.bundle (r.bundle A)).shift v a),
    Bundle.map_seq _ (r.symm.bundle ((r.bundle A).shift w d)), map_map,
    v.map_shift_map, map_bounceBundle_hom, map_bounceBundle_hom,
    map_shiftIso_inv, map_shiftIso, Contra.map_aid]
  exact (congrArg ((r.bounce A.gen).hom ≫ₐ ·) (Mor.aid_seq _)).trans (Mor.seq_aid _)

/-! ## Shifting torsion -/

def torShiftIso (had : a + d = 0) (X : R.C) [IsTorsion X] :
    IsoA (w.shift d (r.tor X)) (r.tor (v.shift a X)) :=
  ((IsoA.refl _).tensor (h.lineIso had)).trans (r.torMulRight X (v.lineBundle a))

variable (X : R.C) [IsTorsion X]

theorem torShiftIso_hom (had : a + d = 0) :
    (h.torShiftIso had X).hom =
      r.tor X ◁ₐ (h.lineIso had).hom ≫ₐ (r.torMulRight X (v.lineBundle a)).hom :=
  rfl

theorem torShiftIso_trans (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b) :
    w.trans c d (r.tor X) ≫ₐ (h.torShiftIso had X).hom =
      (h.torShiftIso hbc X).hom ≫ₐ r.tmap (v.trans a b X) := by
  have e := r.torMulRight_nat (v.lineBundle a) (v.lineBundle b) (aid X) (v.step a b)
  rw [tmap_aid] at e
  rw [torShiftIso_hom, torShiftIso_hom, Place.trans, ← Mor.seq_assoc, ← wl_seq,
    h.lineIso_step had hbc hab, wl_seq, Mor.seq_assoc, e, ← Mor.seq_assoc]
  rfl

theorem torShiftIso_nat {X Y : R.C} [IsTorsion X] [IsTorsion Y] (had : a + d = 0)
    (f : Mor X Y) :
    (w.shift d).map (r.tmap f) ≫ₐ (h.torShiftIso had X).hom =
      (h.torShiftIso had Y).hom ≫ₐ r.tmap ((v.shift a).map f) := by
  have e := r.torMulRight_nat (v.lineBundle a) (v.lineBundle a) f (aid _)
  rw [map_aid] at e
  rw [torShiftIso_hom, torShiftIso_hom, w.shift_map, ← Mor.seq_assoc, wr_seq_wl,
    ← wl_seq_wr, Mor.seq_assoc, e, ← Mor.seq_assoc]
  rfl

include h

theorem len_tor : w.len (r.tor X) = v.len X := by
  rw [Place.len, Place.len, deg_tor, h.weight]

theorem killed_tor : w.Killed d (r.tor X) ↔ v.Killed d X := by
  by_cases hd : 0 ≤ d
  · rw [w.killed_iff_trans hd (neg_add_cancel d), v.killed_iff_trans hd (zero_add d)]
    have e := h.torShiftIso_trans X (zero_add 0) (add_neg_cancel d) hd
    constructor
    · intro t
      apply r.tmap_injective
      apply (h.torShiftIso (add_neg_cancel d) X).hom_epic.cancel.mp
      rw [← e, t]; simp
    · intro t
      apply (h.torShiftIso (zero_add 0) X).hom_monic.cancel.mp
      rw [e, t]; simp
  exact iff_of_false (fun t => hd t.1) (fun t => hd t.1)

theorem local_tor : w.IsLocal (r.tor X) ↔ v.IsLocal X :=
  exists_congr (fun _ => h.killed_tor X)

variable {v' : R.Place} {w' : S.Place}

theorem coprime (h' : r.Reflects v' w') (c : v.Coprime v') : w.Coprime w' := by
  intro a b a' b'
  apply r.symm.isZero_tor.mp
  exact c.isZero ((h.symm.local_tor _).mpr ((w.isLocal_window ..).tensor_right _))
    ((h'.symm.local_tor _).mpr ((w'.isLocal_window ..).tensor_left _))

theorem coprime_iff (h' : r.Reflects v' w') : w.Coprime w' ↔ v.Coprime v' :=
  ⟨h.symm.coprime h'.symm, h.coprime h'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
