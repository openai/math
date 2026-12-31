module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LLift
public import OAI.CategoryTheory.Langlands.FBZoom.Zoom
public import OAI.NumberTheory.Langlands.FB.TauUnit

/-! # Scaling local bounded arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

open CategoryTheory.Langlands
open scoped Ac

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  {v : Place R} {w : Place (R.scale c)} (h : v.Scales w d)
  {a b a' b' : ℝ}

-- Typed in the unscaled ambient category for both ends
@[instance_reducible] def tailId (ha : d * a = a') (X : R.C) :
    IsoA (C := R.C) (v.tail a X) (w.tail a' X) :=
  h.reduceIso (by rw [mul_neg, ha]) (mul_zero _) X

theorem cut_tailId (ha : d * a = a') (X : R.C) :
    v.cutTail a X ≫ₐ (h.tailId ha X).hom = w.cutTail a' X := by
  have i := ((h.reshape.carries_shiftUnit (X := X) (.refl _)).inv.seq
    (h.reshape.carries_proj (show d * -a = -a' by rw [mul_neg,ha])
      (mul_zero _) (.refl _))).comm
  exact i.trans (Mor.aid_seq _)

theorem tailId_drop (ha : d * a = a') (hb : d * b = b')
    (k : a ≤ b) (k' : a' ≤ b') (X : R.C) :
    (h.tailId hb X).hom ≫ₐ w.tailDrop k' X =
    v.tailDrop k X ≫ₐ (h.tailId ha X).hom := by
  apply (v.cutTail_epic b X).cancel.mp
  erw [← Mor.seq_assoc, ← Mor.seq_assoc _ (v.tailDrop k X),
    h.cut_tailId, v.cut_tailDrop, h.cut_tailId]
  exact w.cut_tailDrop k' X

theorem tailId_inv_drop (ha : d * a = a') (hb : d * b = b')
    (k : a ≤ b) (k' : a' ≤ b') (X : R.C) :
    (h.tailId hb X).inv ≫ₐ v.tailDrop k X =
      Mor.seq (C:=R.C) (w.tailDrop k' X) (h.tailId ha X).inv := by
  apply (h.tailId hb X).hom_isIso.cancel_left.mp
  erw [IsoA.hom_inv_seq, ← Mor.seq_assoc, h.tailId_drop ha hb k,
    Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

-- Conjugation, typed in R.C.
def carry (ha : d * a = a') (hb : d * b = b')
    {X Y : R.C} (f : Mor (v.tail a X) (v.tail b Y)) :
    Mor (C := R.C) (w.tail a' X) (w.tail b' Y) :=
  (h.tailId ha X).inv ≫ₐ f ≫ₐ (h.tailId hb Y).hom

set_option backward.isDefEq.respectTransparency.types false in
theorem carry_seq (ha : d * a = a') (hb : d * b = b') {e e' : ℝ} (he : d * e = e')
    {X Y Z : R.C} (f : Mor (v.tail a X) (v.tail b Y)) (g : Mor (v.tail b Y) (v.tail e Z)) :
    h.carry ha hb f ≫ₐ h.carry hb he g = h.carry ha he (f ≫ₐ g) := by
  simp [carry]

theorem carry_drop (ha : d * a = a') (hb : d * b = b')
    (k : a ≤ b) (k' : a' ≤ b') (X : R.C) :
    h.carry hb ha (v.tailDrop k X) = w.tailDrop k' X := by
  erw [carry, ← h.tailId_drop ha hb k k', IsoA.inv_hom_seq]

theorem div_eqn (d : {x : ℝ // 0 < x}) (a' : ℝ) : d * (a' / d) = a' :=
  mul_div_cancel₀ _ d.property.ne'

variable [v.Central] [w.Central]
variable {A B E : R.Bundle}

set_option backward.isDefEq.respectTransparency.types false in
omit [v.Central] [w.Central] in
theorem carry_exact (ha : d * a = a') (hb : d * b = b') {e e' : ℝ} (he : d * e = e')
    {X Y Z : R.C} {f : Mor (v.tail a X) (v.tail b Y)} {g : Mor (v.tail b Y) (v.tail e Z)}
    (hh : ExactA f g) : ExactA (h.carry ha hb f) (h.carry hb he g) := by
  exact hh.of_iso (h.tailId ha X) (h.tailId hb Y) (h.tailId he Z) (by simp [carry]) (by simp [carry])

omit [w.Central] in
theorem carry_natural (ha : d * a = a') (hb : d * b = b')
    (k : a ≤ b) (k' : a' ≤ b') (f : Mor (v.formal A) (v.formal B)) :
    Mor.seq (C:=R.C) (w.tailDrop k' A.obj) (h.carry ha ha (v.readTail a f)) =
      h.carry hb hb (v.readTail b f) ≫ₐ w.tailDrop k' B.obj := by
  have p : v.tailDrop k A.obj ≫ₐ v.readTail a f =
      v.readTail b f ≫ₐ v.tailDrop k B.obj := down_nat f k
  rw [← h.carry_drop ha hb k _ A.obj, ← h.carry_drop ha hb k _ B.obj,
    h.carry_seq, h.carry_seq, p]

def formalScale (f : Mor (v.formal A) (v.formal B)) :
    Mor (w.formal (A.scale c)) (w.formal (B.scale c)) :=
  FB.mkMor
    (fun t => h.carry (div_eqn d t) (div_eqn d t) (v.readTail (t/d) f))
    (fun k => h.carry_natural _ _
      (div_le_div_of_nonneg_right k d.property.le) k f)

theorem read_formalScale (ha : d * a = a') (f : Mor (v.formal A) (v.formal B)) :
    h.carry ha ha (v.readTail a f) = w.readTail a' (h.formalScale f) := by
  have : a = a' / d := mul_left_cancel₀ d.property.ne' (ha.trans (div_eqn d _).symm)
  subst a
  rfl

theorem formalScale_seq (f : Mor (v.formal A) (v.formal B))
    (g : Mor (v.formal B) (v.formal E)) :
    h.formalScale (f ≫ₐ g) = h.formalScale f ≫ₐ h.formalScale g :=
  FB.ext fun t => (h.carry_seq (div_eqn d t) (div_eqn d t) (div_eqn d t)
    (v.readTail _ f) (v.readTail _ g)).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem formalScale_aid (A : R.Bundle) :
    h.formalScale (aid (v.formal A)) = aid _ :=
  FB.ext fun t => by
    change h.carry (div_eqn d t) (div_eqn d t) (aid (v.tail _ A.obj)) = aid _
    simp [carry]

set_option backward.isDefEq.respectTransparency.types false in
theorem formalScale_add (f g : Mor (v.formal A) (v.formal B)) :
    h.formalScale (f + g) = h.formalScale f + h.formalScale g :=
  FB.ext fun t => by
    let e := div_eqn d t
    change h.carry e e (v.readTail _ f + v.readTail _ g) =
      h.carry e e (v.readTail _ f) + h.carry e e (v.readTail _ g)
    simp [carry, Mor.add_seq, Mor.seq_add]

theorem formalScale_formalMap (f : Mor A.obj B.obj) :
    h.formalScale (v.formalMap f) = w.formalMap (X := (A.scale c).obj) (Y := (B.scale c).obj) f :=
  FB.ext fun t => by
    let e := div_eqn d t
    change h.carry e e ((v.tail _).map f) = (w.tail t).map f
    rw [carry]
    have n : (h.tailId e _).hom ≫ₐ (w.tail t).map f =
        (v.tail _).map f ≫ₐ (h.tailId e _).hom := h.reduce_nat ..
    erw [← n,IsoA.inv_hom_seq]

theorem exact_formalScale_tau {t e : ℝ} (k : t ≤ e) (A : R.Bundle) :
    ExactA ((win e).map (h.formalScale (tau (t/d) (v.formal A))))
      (down (w.formal (A.scale c)) k) := by
  let p := div_eqn d e
  let q := div_eqn d t
  have l := div_le_div_of_nonneg_right k d.property.le
  change ExactA (h.carry p p (v.readTail _ (tau _ (v.formal A)))) (w.tailDrop k A.obj)
  rw [← h.carry_drop q p l]
  apply h.carry_exact
  exact exact_tau_down (v.formal A) l

open Filter

def zoom : FBZoom (fun A (_ : Unit) => v.formal A)
    (fun A => w.formal (A.scale c)) (pure ()) (fun _ t => t / d) where
  add _ _ _ := add_div ..
  nonneg _ _ ht := div_nonneg ht d.property.le
  lim _ _ f := h.formalScale (f ())
  congr _ _ _ _ e := congrArg h.formalScale e
  lim_aid := h.formalScale_aid
  lim_add _ _ _ _ := h.formalScale_add ..
  lim_seq _ _ _ _ _ := h.formalScale_seq ..
  lim_tau A _ ht := FB.tau_unit _ ht (fun k => h.exact_formalScale_tau k A)

theorem exists_lMap (f : v.Lhom A B) :
    ∃ g : w.Lhom (A.scale c) (B.scale c),
      h.zoom.Maps A B (fun _ => v.toBF f) (w.toBF g) := by
  obtain ⟨t,k⟩ := v.exists_hasBound f
  apply h.zoom.exists_maps (t := d * t)
  change BF.Bound _ ((d * t)/d)
  simpa only [mul_div_cancel_left₀ _ d.property.ne'] using k.toBF

/-- Scaling a bounded map locally. -/
def lMap (f : v.Lhom A B) : w.Lhom (A.scale c) (B.scale c) :=
  (h.exists_lMap f).choose

theorem lMap_maps (f : v.Lhom A B) :
    h.zoom.Maps A B (fun _ => v.toBF f) (w.toBF (h.lMap f)) :=
  (h.exists_lMap f).choose_spec

theorem lMap_aid (A : R.Bundle) : h.lMap (aid (v.atL A.inB)) = aid _ :=
  (h.lMap_maps (aid (v.atL A.inB))).unique (h.zoom.maps_aid A)

theorem lMap_seq (f : v.Lhom A B) (g : v.Lhom B E) :
    h.lMap (f ≫ₐ g) = h.lMap f ≫ₐ h.lMap g :=
  (h.lMap_maps (f ≫ₐ g)).unique ((h.lMap_maps f).seq (h.lMap_maps g))

theorem lMap_add (f g : v.Lhom A B) :
    h.lMap (f + g) = h.lMap f + h.lMap g :=
  (h.lMap_maps (f + g)).unique ((h.lMap_maps f).add (h.lMap_maps g))

@[instance_reducible] def onL : AF v.L w.L where
  obj X := w.atL ((show R.Bundle from X).scale c).inB
  map {X Y} f := h.lMap (A := X) (B := Y) f
  map_aid X := h.lMap_aid X
  map_seq {X Y Z} f g := h.lMap_seq (A := X) (B := Y) (E := Z) f g
  map_add {X Y} f g := h.lMap_add (A := X) (B := Y) f g

theorem lMap_formalToL (f : Mor (v.formal A) (v.formal B)) :
    h.lMap (v.formalToL f) = w.formalToL (h.formalScale f) :=
  (h.lMap_maps _).unique (h.zoom.maps_lim _ _ (fun _ => f))

theorem lMap_ambToL (f : Mor A.obj B.obj) :
    h.lMap (v.ambToL f) =
      w.ambToL (A := A.scale c) (B := B.scale c) f := by
  have e := h.lMap_formalToL (v.formalMap f)
  rw [h.formalScale_formalMap] at e
  exact e

theorem hasBound_lMap {f : v.Lhom A B} {t : ℝ} (hb : v.HasBound f t) :
    w.HasBound (h.lMap f) (d*t) := by
  apply (h.lMap_maps f).bound
  change BF.Bound _ ((d*t)/d)
  rw [mul_div_cancel_left₀ _ d.property.ne']
  exact hb

theorem lift_lMap {f : v.Lhom A B} (hb : v.HasBound f a) (ha : d*a = a')
    (k : w.HasBound (h.lMap f) a') :
    ∃ e : IsoA (w.formal (A.scale c)) (w.formal (A.scale c)),
      k.costLift = e.hom ≫ₐ h.formalScale hb.costLift := by
  have : a = a'/d := mul_left_cancel₀ d.property.ne' (ha.trans (div_eqn d _).symm)
  subst a
  obtain ⟨e,he⟩ := (h.lMap_maps f).lift_eq (t := a') (fun _ => hb.costLift) hb.toBF.bd_lift
  exact ⟨e,(k.costLift_eq _).mpr he⟩

theorem costImage_lMap {f : v.Lhom A B} (hb : v.HasBound f a) (ha : d*a = a')
    (k : w.HasBound (h.lMap f) a') (hs : d*b = b') :
    (h.tailId hs B.obj).hom.push (hb.costImage b) = k.costImage b' := by
  obtain ⟨e,he⟩ := h.lift_lMap hb ha k
  have eq : (h.carry hs hs (v.readTail b hb.costLift)).range =
      (w.readTail b' k.costLift).range := by
    rw [he, w.readTail_seq, (w.readTail_epic b' e).range_seq]
    exact congrArg Mor.range (h.read_formalScale hs hb.costLift)
  erw [carry, (h.tailId hs A.obj).inv_epic.range_seq,Mor.range_seq] at eq
  exact eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
