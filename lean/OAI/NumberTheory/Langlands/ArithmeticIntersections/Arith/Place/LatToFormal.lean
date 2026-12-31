module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb

/-! From lattices to formal lattices, via local rendering of generic arrows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open BF BL

variable {R : Arith} (v : R.Place) [v.Central] {A B D : R.Bundle}

/-- Typed alias for the formal object in bounded homs. -/
abbrev formalBF (A : R.Bundle) := bd v.Tors (v.formal A)

/-- Typed alias for local map on a visible arrow. -/
def formalShow (A B : R.Bundle) (f : Mor A.gen B.gen) :
    Mor (v.formalBF A) (v.formalBF B) :=
  show Mor (v.bounded (v.atL A.inB)) (v.bounded (v.atL B.inB)) from
    v.bounded.map (v.showing A B f)

/-- Typed alias for local map on an integral arrow. -/
def formalBFMap (A B : R.Bundle) (u : Mor A.obj B.obj) :
    Mor (v.formalBF A) (v.formalBF B) :=
  (bd _).map (v.formalMap u)

theorem formalShow_map (A B : R.Bundle) (u : Mor A.obj B.obj) :
    v.formalShow A B (A.map B u) = v.formalBFMap A B u := by
  rw [formalShow,showing_map]; rfl

@[simp] theorem formalShow_aid (A : R.Bundle) :
    v.formalShow A A (aid _) = aid _ := by
  rw [formalShow, showing_aid, AF.map_aid]
  rfl

theorem formalShow_seq {f : Mor A.gen B.gen} {g : Mor B.gen D.gen}
    (hf : v.Visible A B f) (hg : v.Visible B D g) :
    v.formalShow A D (f ≫ₐ g) = v.formalShow A B f ≫ₐ v.formalShow B D g := by
  simp only [formalShow, showing_seq _ hf hg, AF.map_seq]

def formalIso {e : IsoA A.gen B.gen} (h : v.Visible A B e.hom)
    (k : v.Visible B A e.inv) : IsoA (v.formalBF A) (v.formalBF B) where
  hom := v.formalShow A B e.hom
  inv := v.formalShow B A e.inv
  hom_inv := by rw [← formalShow_seq _ h k]; simp
  inv_hom := by rw [← formalShow_seq _ k h]; simp

omit [v.Central] in
theorem budget_path (A B : R.Bundle) (f : Mor A.gen B.gen) (t : ℝ) :
    A.Budget B f (v.twist t) ↔ A.form.Integral (B.form.shift v t) f := by
  rw [Bundle.shift_form, Bundle.integral_form]
  rfl

theorem visible_of_integral_shift (A B : R.Bundle) {f : Mor A.gen B.gen} {t : ℝ}
    (h : A.form.Integral (B.form.shift v t) f) : v.Visible A B f :=
  v.visible_of_split ((budget_path ..).mpr h) (Twist.split_path _)

theorem bound_formalShow (A B : R.Bundle) {f : Mor A.gen B.gen} {t : ℝ}
    (h : A.form.Integral (B.form.shift v t) f) :
    Bound (v.formalShow A B f) t :=
  v.hasBound_showing ((budget_path ..).mpr h) (Twist.split_path _)

namespace Lat

variable {v}

theorem repOut (x : v.Lat A) : v.Visible x.form.rep A (aid _) := by
  obtain ⟨_,t,_,h⟩ := x.near
  refine v.visible_of_integral_shift _ _ (t := t) ?_
  rwa [Form.form_rep, ← Form.le_iff]

theorem repIn (x : v.Lat A) : v.Visible A x.form.rep (aid _) := by
  obtain ⟨_,t,_,h⟩ := x.near.symm
  refine v.visible_of_integral_shift _ _ (t := t) ?_
  rwa [Form.form_rep, ← Form.le_iff]

/-- Comparison with formal model of representative. -/
def repIso (x : v.Lat A) : IsoA (v.formalBF x.form.rep) (v.formalBF A) :=
  v.formalIso (e := IsoA.refl _) x.repOut x.repIn

def toFormal (x : v.Lat A) : BL (v.formal A) :=
  act x.repIso (base _)

variable {x y : v.Lat A}

theorem sends_toFormal {z : v.Lat B} {f : Mor A.gen B.gen} {t : ℝ}
    (h : x.form.Integral (z.form.shift v t) f) :
    v.Visible A B f ∧ Sends (v.formalShow A B f) x.toFormal (z.toFormal.move t) := by
  rw [← Form.form_rep x.form, ← Form.form_rep z.form] at h
  have k := v.visible_of_integral_shift _ _ h
  have hf : v.Visible A B f := by simpa using (x.repIn.seq k).seq z.repOut
  refine ⟨hf,?_⟩
  rw [toFormal,toFormal,← act_move,sends_act_dom,sends_act_cod,← bound_iff]
  change Bound ((v.formalShow _ _ _ ≫ₐ _) ≫ₐ v.formalShow _ _ _) t
  erw [← formalShow_seq _ x.repOut hf, ← formalShow_seq _ (x.repOut.seq hf) z.repIn,
    Mor.aid_seq, Mor.seq_aid]
  exact bound_formalShow _ _ _ h

theorem toFormal_le_move {t : ℝ} (h : x ≤ y.move t) :
    x.toFormal ≤ y.toFormal.move t := by
  have k : x.form.Integral (y.form.shift v t) (aid _) := (Form.le_iff ..).mp h
  simpa using (sends_toFormal k).2

theorem toFormal_mono (h : x ≤ y) : x.toFormal ≤ y.toFormal := by
  have h' : x ≤ y.move 0 := by rw [← form_le_form]; simpa
  simpa using toFormal_le_move h'

theorem toFormal_move (x : v.Lat A) (t : ℝ) :
    (x.move t).toFormal = x.toFormal.move t := by
  refine le_antisymm (toFormal_le_move le_rfl) ?_
  have h' : x ≤ (x.move t).move (-t) := by rw [← form_le_form]; simp
  simpa using BL.move_mono (toFormal_le_move h') (le_refl t)

theorem toFormal_zero :
    (0 : v.Lat A).toFormal = base _ := by
  rw [toFormal,act_eq]
  rw [← BL.move_zero (base (v.formal A)), ← bound_iff, BL.move_zero]
  refine ⟨bound_formalShow _ _ _ (by simp),?_⟩
  rw [← BL.move_zero (base (v.formal (0 : v.Lat A).form.rep)), ← bound_iff]
  exact bound_formalShow _ _ _ (by simp; exact ⟨_,A.map_aid⟩)

theorem toFormal_scalar (t : ℝ) : (v.scalarLat A t).toFormal = (base _).move t := by
  rw [scalarLat,toFormal_move,toFormal_zero]

end Lat

/-- Window subobjects, local to ambient. -/
@[instance_reducible] def formalWinSb (A : R.Bundle) (d : ℝ) :
    Sb (win d (v.formal A)) ≃o Sb (v.reduce (-d) 0 A.obj) :=
  v.forgetSb (X := win d (v.formal A))

/-- Compatibility with windows (and hence bijectivity on scalar intervals). -/
theorem toFormal_grow {d : ℝ} (hd : 0 ≤ d) (A : R.Bundle)
    (X : Sb (v.reduce (-d) 0 A.obj)) :
    (v.grow (-d) 0 A X).toFormal = ofSb ((v.formalWinSb A d).symm X) := by
  let x := v.grow (-d) 0 A X
  have hu : x.form ≤ A.form := by
    have h : x.form ≤ A.form.shift v 0 := v.grow_upper (-d) 0 A X
    simpa using h
  let B := x.form.rep
  obtain ⟨f,hf⟩ : B.Integral A (aid _) := by
    rwa [← Bundle.integral_form, ← Form.le_iff, Form.form_rep]
  have hr : ((v.reduce (-d) 0).map f).range = X := by
    apply eq_of_forall_ge_iff
    intro Y
    rw [← Mor.push_top, ← integral_grow_iff v _ _ B A f, hf, ← Form.le_iff, grow_top,
      form_scalarLat, Form.shift_zero, Form.form_rep, Lat.form_le_form]
    exact grow_le_grow ..
  have hr' : ((win d).map (v.formalMap f)).range = (v.formalWinSb A d).symm X := by
    apply (v.formalWinSb A d).injective
    rw [OrderIso.apply_symm_apply, ← hr]
    rfl
  have he : v.formalBFMap B A f = x.repIso.hom := by
    rw [← formalShow_map,hf]
    rfl
  have hl := Lat.toFormal_mono (v.grow_lower (-d) 0 A X)
  rw [min_eq_left (neg_nonpos.mpr hd), Lat.toFormal_scalar] at hl
  rw [← hr', ofSb_range hd]
  apply eq_of_forall_ge_iff
  intro Z
  rw [push_le]
  change x.toFormal ≤ Z ↔ Sends (v.formalBFMap B A f) _ _ ∧ _
  rw [he, ← act_le]
  exact ⟨fun h ↦ ⟨h,hl.trans h⟩, fun h ↦ h.1⟩

namespace Lat
variable {v}

omit [v.Central] in
theorem pair_tail (x y : v.Lat A) :
    ∃ d t : ℝ, 0 ≤ d ∧ ∃ X Y, x.move t = v.grow (-d) 0 A X ∧ y.move t = v.grow (-d) 0 A Y := by
  obtain ⟨a,b,⟨h₁,h₂⟩,k₁,k₂⟩ := x.exists_bounds y
  let d := max (b-a) 0
  have hd : 0 ≤ d := le_max_right ..
  have aux (z : v.Lat A) (h : v.scalarLat A a ≤ z) (k : z ≤ v.scalarLat A b) :
      ∃ X, z.move (-b) = v.grow (-d) 0 A X := by
    have hl : v.scalarLat A (min (-d) 0) ≤ z.move (-b) := by
      refine le_trans (scalar_mono (show min (-d) 0 ≤ a + -b from
        (min_le_left ..).trans (by simpa [d, sub_eq_add_neg,add_comm] using
          (neg_le_neg (le_max_left (b-a) 0))))) ?_
      rw [← form_le_form, form_scalarLat, ← Form.shift_shift]
      exact Form.shift_mono v (form_le_form.mpr h) le_rfl
    have hu : z.move (-b) ≤ v.scalarLat A 0 := by
      rw [← form_le_form]
      simpa using Form.shift_mono v (form_le_form.mpr k) (le_refl (-b))
    obtain ⟨X,hX⟩ := (v.growEquiv (-d) 0 A).surjective ⟨_,hl,hu⟩
    exact ⟨_,congrArg Subtype.val hX.symm⟩
  obtain ⟨X,hX⟩ := aux x h₁ k₁
  obtain ⟨Y,hY⟩ := aux y h₂ k₂
  exact ⟨d,-b,hd,X,Y,hX,hY⟩

theorem toFormal_le (x y : v.Lat A) : x.toFormal ≤ y.toFormal ↔ x ≤ y := by
  obtain ⟨d,t,hd,X,Y,hX,hY⟩ := x.pair_tail y
  have e : x.move t ≤ y.move t ↔ x ≤ y := Form.shift_le_shift ..
  rw [← BL.move_le_move (t := t), ← toFormal_move, ← toFormal_move, ← e, hX,hY,
    toFormal_grow _ hd, toFormal_grow _ hd, grow_le_grow]
  exact Layer.lift_le_lift _ |>.trans (OrderIso.le_iff_le _)

theorem surjective_toFormal : Function.Surjective (toFormal (v := v) (A := A)) := by
  intro L
  obtain ⟨t,ht⟩ := L.exists_le_move (base _)
  have h : L.move (-t) ≤ base _ := by simpa using BL.move_mono ht (le_refl (-t))
  obtain ⟨s,hs⟩ := (base _).exists_le_move (L.move (-t))
  let d := max s 0
  have k : (base _).move (-d) ≤ L.move (-t) := by
    simpa using BL.move_mono hs (neg_le_neg (le_max_left s 0))
  have g := (baseLayer _ d).lift_sb h (inf_le_right.trans k)
  refine ⟨(v.grow (-d) 0 A ((v.formalWinSb A d) ((baseLayer _ d).sb h))).move t, ?_⟩
  erw [toFormal_move,toFormal_grow _ (le_max_right ..), OrderIso.symm_apply_apply]
  change ofSb _ = _ at g
  rw [g]
  simp

end Lat

/-- Formal identification of bounded lattices. -/
def formalLat (A : R.Bundle) : v.Lat A ≃o BL (v.formal A) where
  toEquiv := Equiv.ofBijective Lat.toFormal ⟨fun x y h ↦
    le_antisymm ((x.toFormal_le y).mp h.le) ((y.toFormal_le x).mp h.ge), Lat.surjective_toFormal⟩
  map_rel_iff' := Lat.toFormal_le ..

theorem formalLat_apply (x : v.Lat A) : v.formalLat A x = x.toFormal := rfl

@[simp] theorem formalLat_zero (A : R.Bundle) : v.formalLat A 0 = base _ :=
  Lat.toFormal_zero

theorem formalLat_move (x : v.Lat A) (t : ℝ) :
    v.formalLat A (x.move t) = (v.formalLat A x).move t :=
  Lat.toFormal_move ..

theorem formalLat_grow {d : ℝ} (hd : 0 ≤ d) (A : R.Bundle)
    (X : Sb (v.reduce (-d) 0 A.obj)) :
    v.formalLat A (v.grow (-d) 0 A X) = ofSb ((v.formalWinSb A d).symm X) :=
  toFormal_grow _ hd ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
