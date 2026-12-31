module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Reversal of windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

variable {a b c d : ℝ}

namespace Place

variable (v : R.Place)

@[instance_reducible] def windowPres (hab : a ≤ b) : TorPres (v.window a b) where
  A := v.lineBundle a
  B := v.lineBundle b
  i := v.step a b
  p := v.windowProj a b
  short := v.windowProj_short hab
  isTorsion := inferInstance

theorem comm_slide (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    (v.windowPres hab).Comm (v.windowPres hcd) (v.step a c) (v.step b d)
      (v.windowSlide a b c d) :=
  ⟨(v.step_seq_step hab hbd).trans (v.step_seq_step hac hcd).symm, v.windowProj_slide hac hbd⟩

@[instance_reducible] def reducePres (hab : a ≤ b) (A : R.Bundle) :
    TorPres (v.reduce a b A.obj) where
  A := A.shift v a
  B := A.shift v b
  i := v.trans a b A.obj
  p := v.proj a b A.obj
  short := v.proj_short hab A.obj
  isTorsion := inferInstance

theorem comm_reduce_left (hab : a ≤ b) (A : R.Bundle) :
    (v.reducePres hab A).Comm ((v.windowPres hab).left A)
      (aid _) (aid _) (aid _) :=
  ⟨(Mor.seq_aid _).trans (Mor.aid_seq _).symm,
   (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩

theorem comm_reduce_nat (hab : a ≤ b) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (v.reducePres hab A).Comm (v.reducePres hab B)
      ((v.shift a).map f) ((v.shift b).map f) ((v.reduce a b).map f) :=
  ⟨(v.trans_nat a b f).symm, (v.proj_nat a b f).symm⟩

end Place

namespace Reversal.Reflects

variable {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place} (h : r.Reflects v w)

variable (had : a + d = 0) (hbc : b + c = 0)
include h had hbc

def windowIso : IsoA (w.window c d) (r.tor (v.window a b)) :=
  if hab : a ≤ b then
    TorPres.iso (w.windowPres (show c ≤ d by linarith)) (r.pres (v.windowPres hab))
      (h.lineIso hbc) (h.lineIso had) (h.lineIso_step had hbc hab)
  else
    (w.window_isZero (by linarith)).iso
      (r.isZero_tor.mpr (v.window_isZero (le_of_not_ge hab)))

theorem windowIso_comm (hab : a ≤ b) :
    (w.windowPres (show c ≤ d by linarith)).Comm (r.pres (v.windowPres hab))
      (h.lineIso hbc).hom (h.lineIso had).hom (h.windowIso had hbc).hom := by
  rw [windowIso, dite_eq_left hab]
  exact TorPres.comm_iso ..

theorem windowIso_proj (hab : a ≤ b) :
    w.windowProj c d ≫ₐ (h.windowIso had hbc).hom =
      (h.lineIso had).hom ≫ₐ r.markOf (v.windowPres hab) :=
  (h.windowIso_comm had hbc hab).right

theorem windowIso_slide {a' b' c' d' : ℝ} (had' : a' + d' = 0) (hbc' : b' + c' = 0)
    (ha : a ≤ a') (hb : b ≤ b') :
    w.windowSlide c' d' c d ≫ₐ (h.windowIso had hbc).hom =
      (h.windowIso had' hbc').hom ≫ₐ r.tmap (v.windowSlide a b a' b') := by
  rcases le_total b a with k|k
  · have t := r.isZero_tor.mpr (v.window_isZero k)
    exact (t.eq_to _).trans (t.eq_to _).symm
  rcases le_total d' c' with k'|k'
  · have t := w.window_isZero k'
    exact (t.eq_from _).trans (t.eq_from _).symm
  have hab' : a' ≤ b' := by linarith
  exact ((w.comm_slide k' (show c ≤ d by linarith) (by linarith) (by linarith)).seq
    (h.windowIso_comm had hbc k)).eq
    ((h.windowIso_comm had' hbc' hab').seq (r.comm_pres (v.comm_slide k hab' ha hb)))
    (h.lineIso_step had had' ha)

theorem windowIso_bounce (hcb : c + b = 0) (hda : d + a = 0) :
    (h.symm.windowIso hcb hda).hom ≫ₐ r.symm.tmap (h.windowIso had hbc).inv =
      (r.torBounce (v.window a b)).hom := by
  rcases le_total b a with k|k
  · exact ((v.window_isZero k).eq_from _).trans ((v.window_isZero k).eq_from _).symm
  exact ((h.symm.windowIso_comm hcb hda (by linarith)).seq
    (r.symm.comm_pres (h.windowIso_comm had hbc k).inv)).eq
    (r.comm_torBounce (v.windowPres k)) (h.lineIso_bounce hbc hcb)

variable (A B : R.Bundle)

def reduceIso : IsoA (w.reduce c d (r.bundle A).obj) (r.tor (v.reduce a b A.obj)) :=
  ((IsoA.refl _).tensor (h.windowIso had hbc)).trans (r.torMul A (v.window a b))

theorem reduceIso_hom :
    (h.reduceIso had hbc A).hom =
      (r.bundle A).obj ◁ₐ (h.windowIso had hbc).hom ≫ₐ (r.torMul A (v.window a b)).hom :=
  rfl

theorem reduceIso_nat (f : Mor A.obj B.obj) :
    (w.reduce c d).map (r.map A B f) ≫ₐ (h.reduceIso had hbc A).hom =
      (h.reduceIso had hbc B).hom ≫ₐ r.tmap ((v.reduce a b).map f) := by
  have e := r.torMul_nat A B f (aid (v.window a b))
  rw [tmap_aid] at e
  rw [reduceIso_hom, reduceIso_hom, w.reduce_map, ← Mor.seq_assoc, wr_seq_wl,
    ← wl_seq_wr, Mor.seq_assoc, e, ← Mor.seq_assoc]
  rfl

theorem reduceIso_comm (hab : a ≤ b) :
    (w.reducePres (show c ≤ d by linarith) (r.bundle A)).Comm (r.pres (v.reducePres hab A))
      (h.shiftIso A hbc).hom (h.shiftIso A had).hom (h.reduceIso had hbc A).hom := by
  have t := ((h.windowIso_comm had hbc hab).tensor_left (r.bundle A) (r.bundle A)
    (aid _)).seq
    ((r.torMul_comm A (v.windowPres hab)).seq (r.comm_pres (v.comm_reduce_left hab A)))
  erw [tmap_aid, Mor.seq_aid] at t
  rw [shiftIso_eq, shiftIso_eq]
  exact ⟨t.left, t.right⟩

theorem reduceIso_proj (hab : a ≤ b) :
    w.proj c d (r.bundle A).obj ≫ₐ (h.reduceIso had hbc A).hom =
      (h.shiftIso A had).hom ≫ₐ r.markOf (v.reducePres hab A) :=
  (h.reduceIso_comm had hbc A hab).right

theorem reduceIso_slide {a' b' c' d' : ℝ} (had' : a' + d' = 0) (hbc' : b' + c' = 0)
    (ha : a ≤ a') (hb : b ≤ b') :
    w.slide c' d' c d (r.bundle A).obj ≫ₐ (h.reduceIso had hbc A).hom =
      (h.reduceIso had' hbc' A).hom ≫ₐ r.tmap (v.slide a b a' b' A.obj) := by
  have e := r.torMul_nat A A (aid _) (v.windowSlide a b a' b')
  rw [map_aid] at e
  rw [reduceIso_hom, reduceIso_hom, Place.slide, ← Mor.seq_assoc, ← wl_seq,
    h.windowIso_slide had hbc had' hbc' ha hb, wl_seq, Mor.seq_assoc, e, ← Mor.seq_assoc]
  rfl

theorem reduceIso_bounce (hcb : c + b = 0) (hda : d + a = 0) :
    (v.reduce a b).map (r.bounceBundle A).hom ≫ₐ
      (h.symm.reduceIso hcb hda (r.bundle A)).hom ≫ₐ r.symm.tmap (h.reduceIso had hbc A).inv =
    (r.torBounce (v.reduce a b A.obj)).hom := by
  rcases le_total b a with k|k
  · have t := v.reduce_isZero k A.obj
    exact (t.eq_from _).trans (t.eq_from _).symm
  exact ((v.comm_reduce_nat k A (r.symm.bundle (r.bundle A)) (r.bounceBundle A).hom).seq
    ((h.symm.reduceIso_comm hcb hda (r.bundle A) (by linarith)).seq
      (r.symm.comm_pres (h.reduceIso_comm had hbc A k).inv))).eq
    (r.comm_torBounce (v.reducePres k A)) (h.shiftIso_bounce A hbc hcb)

theorem reduceIso_tensor :
    (w.reduce c d).map (r.mulBundle A B).hom ≫ₐ (h.reduceIso had hbc (A.tensor B)).hom ≫ₐ
      r.tmap (tAssoc A.obj B.obj (v.window a b)).inv =
    (tAssoc _ _ _).hom ≫ₐ (r.bundle A).obj ◁ₐ (h.reduceIso had hbc B).hom ≫ₐ
      (r.torMul A (v.reduce a b B.obj)).hom := by
  rw [reduceIso_hom, reduceIso_hom, w.reduce_map, Mor.seq_assoc, ← Mor.seq_assoc,
    wr_seq_wl, ← wl_seq_wr, Mor.seq_assoc, r.torMul_assoc]
  have e := tAssoc_nat (aid (r.bundle A).obj) (aid (r.bundle B).obj) (h.windowIso had hbc).hom
  rw [tMap_aid] at e
  rw [← Mor.seq_assoc, e, wl_seq, Mor.seq_assoc, Mor.seq_assoc]
  rfl

end Reversal.Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
