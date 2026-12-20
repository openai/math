module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Chart

/-!
# Transporting plays through slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

namespace Chart

open Word

variable {X Y Z : C.Ob} {x : Chart X} {y : Chart Y} {z : Chart Z} {a : Cyl C}

/-- Isomorphic chart. -/
private lemma iso {s : C.Arr} (hs : s :ₒ X ⟶ Y) (si : s.Iso)
    {w} (r : path x.word y.word w)
    (e : w ⊚ x.inc = y.inc ⊚ s) (p : s ⊚ x.pr = y.pr ⊚ w)
    {f : X.End} (h : x.Plays f a) :
    y.Plays ((Slot.ofIso s hs si).op f) a := by
  have t := path_on r
  have k (g : X.End) : y.op ((Slot.ofIso s hs si).op g) = x.op g := by
    rw [op_eq, op_eq, ← cyl_path r]
    apply congrArg y.word.cyl
    apply Hom.ext
    apply r.iso.epi.cancel (by wt) (by wt)
    rw [Slot.arr_ofIso_op, lift_arr, lift_arr, Slot.arr_ofIso_op]
    simp only [comp_assoc]
    rwₒ [← p, ← comp_assoc s.inv, si.inv_comp, id_comp, r.iso.inv_comp, comp_id,
      ← comp_assoc, ← comp_assoc w, e]
  rw [Plays, k, h, Chart.e, ← k, map_one]
  rfl

private lemma same (he : X = Y)
    (l : x.word.ls = y.word.ls) (i : x.inc = y.inc) (p : x.pr = y.pr)
    {f : X.End} (h : x.Plays f a) :
    y.Plays ((Slot.ofEq he).op f) a := by
  subst Y
  rw [← ext y l i p, show (Slot.ofEq rfl).op f = f from Hom.ext (Slot.arr_ofEq_op ..)]
  exact h

lemma plays_right (d : x #⊥ y) {f} (h : x.Plays f a) :
    (x ⋈ₒ y).Plays ((Slot.right _ _).op f) a := by
  rw [Plays, join_op_right, h, join_e, mul_assoc]

lemma plays_assoc (k : y #⊥ z) (d : x #⊥ y ⋈ₒ z) {f}
    (h : (x ⋈ₒ y ⋈ₒ z).Plays f a) :
    (x ⋈ₒ (y ⋈ₒ z)).Plays ((Slot.ofEq (mul_assoc ..)).op f) a :=
  same _ (List.append_assoc ..) (mul_assoc ..) (mul_assoc ..) h

lemma plays_assoc' (d : x #⊥ y) (e : x ⋈ₒ y #⊥ z) {f}
    (h : (x ⋈ₒ (y ⋈ₒ z)).Plays f a) :
    (x ⋈ₒ y ⋈ₒ z).Plays ((Slot.ofEq (mul_assoc ..).symm).op f) a :=
  same _ (List.append_assoc ..).symm (mul_assoc ..).symm (mul_assoc ..).symm h

lemma plays_swap (d : x #⊥ y) {f} (h : (y ⋈ₒ x).Plays f a) :
    (x ⋈ₒ y).Plays ((Slot.swap Y X).op f) a :=
  iso _ _ (path_swap d.symm) (swap_nat_on y.i x.i) (swap_nat_on y.p x.p) h

lemma plays_left (d : x #⊥ y) {f} (h : y.Plays f a) :
    (x ⋈ₒ y).Plays ((Slot.left _ _).op f) a := by
  rw [Slot.left, Slot.comp_op]
  exact plays_swap d (plays_right d.symm h)

lemma plays_mid (d : x #⊥ y) (e : x ⋈ₒ y #⊥ z)
    {f} (h : (x ⋈ₒ z).Plays f a) :
    (x ⋈ₒ y ⋈ₒ z).Plays ((Slot.mid X Y Z).op f) a := by
  rw [Slot.mid, Slot.comp_op]
  have r : path (x ⋈ₒ z ⋈ₒ y).word (x ⋈ₒ y ⋈ₒ z).word
      (x.word.ob.id * z.word.ob.swap y.word.ob) := by
    change Route _ ((_ ++ _) ++ _) ((_ ++ _) ++ _) _
    rw [List.append_assoc, List.append_assoc]
    exact (path_id _).mul (path_swap (show z #⊥ y by wt))
  refine iso _ _ r ?_ ?_ (plays_right (by wt) h)
  · change _ ⊚ x.inc * z.inc * y.inc = x.inc * y.inc * z.inc ⊚ _
    rwₒ [mul_assoc, mul_assoc, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id,
      swap_nat_on z.i y.i]
  · change _ ⊚ x.pr * z.pr * y.pr = x.pr * y.pr * z.pr ⊚ _
    rwₒ [mul_assoc, mul_assoc, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id,
      swap_nat_on z.p y.p]

lemma plays_rev {y : Chart X} (d : x #⊥ y) (e : x ⋈ₒ y #⊥ z)
    {f} (h : (y ⋈ₒ x ⋈ₒ z).Plays f a) :
    (x ⋈ₒ y ⋈ₒ z).Plays ((Slot.revTest X Z).op f) a := by
  unfold Slot.revTest
  refine iso _ _ ((path_swap d.symm).mul (path_id z.word)) ?_ ?_ h
  · change _ ⊚ y.inc * x.inc * z.inc = x.inc * y.inc * z.inc ⊚ _
    rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on y.i x.i]
  · change _ ⊚ y.pr * x.pr * z.pr = x.pr * y.pr * z.pr ⊚ _
    rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, swap_nat_on y.p x.p]

lemma plays_amp {x' : Chart X} {y' : Chart Y} (d : x #⊥ y) (e : x' #⊥ y')
    (k : x ⋈ₒ y #⊥ x' ⋈ₒ y') {f} (h : (x ⋈ₒ x').Plays f a) :
    (x ⋈ₒ y ⋈ₒ (x' ⋈ₒ y')).Plays ((Slot.amp X Y).op f) a := by
  simp only [Slot.amp, Slot.comp_op]
  apply plays_assoc
  apply plays_right
  apply plays_mid
  exact h
  all_goals wt

lemma plays_ampTest {x' : Chart X} {y' : Chart Y} (d : x #⊥ y) (e : x' #⊥ y')
    (k : x ⋈ₒ y #⊥ x' ⋈ₒ y') (l : x ⋈ₒ y ⋈ₒ (x' ⋈ₒ y') #⊥ z)
    {f} (h : (x ⋈ₒ x').Plays f a) :
    (x ⋈ₒ y ⋈ₒ (x' ⋈ₒ y') ⋈ₒ z).Plays ((Slot.ampTest X Y Z).op f) a := by
  rw [Slot.ampTest, Slot.comp_op]; exact plays_right l (plays_amp d e k h)

section
variable {x y z : Chart X} {u v : Chart Y}

lemma plays_test₁ (d : x #⊥ y) (e : u #⊥ v) (k : z #⊥ u ⋈ₒ v)
    (l : x ⋈ₒ y #⊥ z ⋈ₒ (u ⋈ₒ v)) {f} (h : (x ⋈ₒ z ⋈ₒ u).Plays f a) :
    (x ⋈ₒ y ⋈ₒ (z ⋈ₒ (u ⋈ₒ v))).Plays ((Slot.test₁ X Y).op f) a := by
  simp only [Slot.test₁, Slot.comp_op]
  apply plays_mid
  apply plays_assoc
  apply plays_assoc
  apply plays_right
  exact h
  all_goals wt

lemma plays_test₂ (d : x #⊥ y) (e : u #⊥ v) (k : z #⊥ u ⋈ₒ v)
    (l : x ⋈ₒ y #⊥ z ⋈ₒ (u ⋈ₒ v)) {f} (h : (y ⋈ₒ z ⋈ₒ v).Plays f a) :
    (x ⋈ₒ y ⋈ₒ (z ⋈ₒ (u ⋈ₒ v))).Plays ((Slot.test₂ X Y).op f) a := by
  simp only [Slot.test₂, Slot.comp_op]
  apply plays_assoc'
  apply plays_left
  apply plays_assoc
  apply plays_assoc
  apply plays_mid
  exact h
  all_goals wt

end
end Chart
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
