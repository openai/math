module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Slots (cylinder placements)

A slot from X to Y is a placement of X in Y as tensor factor, remembered
via its actions on cuts and endomorphisms. Slots compose.

* `s.cut U` (meets input with `X.full`), `s.op f` (ring hom on `X.End`).
* `t.comp s`
* `Slot.ofEq h`, `ofIso f hf hi`, `right X Y` (place X in X*Y, extra right),
  `left X Y` (place Y in X*Y)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet Ob Arr
attribute [scoped wt] Ob.Hom.src_arr Ob.Hom.tgt_arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]

structure Slot (X Y : C.Ob) where
  cut : C.Cut → C.Cut
  op : X.End →+* Y.End
  cut_restrict (U) : cut (U ⊓ X.full) = cut U
  spec :
    ∃ (S : C.Ob) (a : C.Arr), (a :ₒ X * S ⟶ Y) ∧ a.Iso ∧
      (∀ U, U ≤ X.full → cut U = a.map (U * S.full)) ∧
      (∀ f, (op f).arr ⊚ a = a ⊚ f.arr * S.id)

omit [C.Tensor] [C.Rectangle] in
theorem invIdentity (X : C.Ob) : X.id.inv = X.id :=
  X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)

namespace Slot
variable {X Y Z W : C.Ob}
variable {U : C.Cut}

theorem ext {s t : Slot X Y}
    (h : ∀ U, U ≤ X.full → s.cut U = t.cut U)
    (g : ∀ f, (s.op f).arr = (t.op f).arr) :
    s = t := by
  have : s.cut = t.cut := funext fun U => by
    rw [← s.cut_restrict, ← t.cut_restrict]
    exact h _ inf_le_right
  have : s.op = t.op := RingHom.ext fun f => Hom.ext (g f)
  cases s; cases t; congr

@[wt] theorem cut_le_full (s : Slot X Y) (U : C.Cut) : s.cut U ≤ Y.full := by
  obtain ⟨S, a, ha, -, e, -⟩ := s.spec
  rw [← s.cut_restrict, e _ inf_le_right]
  wt

def comp (s : Slot Y Z) (t : Slot X Y) : Slot X Z where
  cut U := s.cut (t.cut U)
  op := s.op.comp t.op
  cut_restrict _ := by rw [t.cut_restrict]
  spec := by
    obtain ⟨T, a, ha, hai, ha₁, ha₂⟩ := t.spec
    obtain ⟨S, b, hb, hbi, hb₁, hb₂⟩ := s.spec
    refine ⟨T * S, b ⊚ a * S.id, by wt, by wt, ?_, ?_⟩
    · intro U hU
      rwₒ [hb₁, ha₁, map_comp, full_mul, ← mul_assoc U, map_mul_id]
    · intro f
      rwₒ [RingHom.comp_apply, ← comp_assoc, hb₂, comp_assoc, ← comp_mul_id, ha₂,
        comp_mul_id, id_mul, ← mul_assoc, ← comp_assoc]

theorem comp_assoc (r : Slot Z W) (s : Slot Y Z) (t : Slot X Y) :
    (r.comp s).comp t = r.comp (s.comp t) := rfl

@[simp] theorem comp_cut (s : Slot Y Z) (t : Slot X Y) (U : C.Cut) :
    (s.comp t).cut U = s.cut (t.cut U) := rfl

@[simp] theorem comp_op (s : Slot Y Z) (t : Slot X Y) (f : X.End) :
    (s.comp t).op f = s.op (t.op f) := rfl

/-- Slot along an isomorphism. -/
def ofIso (a : C.Arr) (h : a :ₒ X ⟶ Y) (i : a.Iso) : Slot X Y where
  cut := a.map
  op := {
    toFun := fun f => ⟨a ⊚ f.arr ⊚ a.inv, by wt⟩
    map_one' := Hom.ext (show a ⊚ X.id ⊚ a.inv = Y.id by rwₒ [id_comp, i.comp_inv, h.tgt])
    map_zero' := Hom.ext (show a ⊚ X.zero X ⊚ a.inv = Y.zero Y by simp [h.tgt])
    map_mul' := fun f g => Hom.ext (show a ⊚ (f.arr ⊚ g.arr) ⊚ a.inv =
      (a ⊚ f.arr ⊚ a.inv) ⊚ a ⊚ g.arr ⊚ a.inv by
      simp only [Arr.comp_assoc]
      rwₒ [← Arr.comp_assoc a.inv, i.inv_comp, id_comp])
    map_add' := fun f g => Hom.ext (show a ⊚ (f.arr + g.arr) ⊚ a.inv =
      a ⊚ f.arr ⊚ a.inv + a ⊚ g.arr ⊚ a.inv by rwₒ [add_comp, comp_add])
  }
  cut_restrict _ := by rw [← h.src, map_inf_src]
  spec := by
    refine ⟨1, a, by wt, i, fun U _ => by rw [full_one, mul_one], ?_⟩
    intro f
    change (a ⊚ f.arr ⊚ a.inv) ⊚ a = _
    rwₒ [id_one, mul_one, Arr.comp_assoc, Arr.comp_assoc, i.inv_comp, comp_id]

@[simp] theorem ofIso_cut (a : C.Arr) (h : a :ₒ X ⟶ Y) (i : a.Iso) (U : C.Cut) :
    (ofIso a h i).cut U = a.map U := rfl

@[simp] theorem arr_ofIso_op (a : C.Arr) (h : a :ₒ X ⟶ Y) (i : a.Iso) (f : X.End) :
    ((ofIso a h i).op f).arr = a ⊚ f.arr ⊚ a.inv := rfl

theorem comp_ofIso (b : C.Arr) (hb : b :ₒ Y ⟶ Z) (bi : b.Iso)
    (a : C.Arr) (ha : a :ₒ X ⟶ Y) (ai : a.Iso) :
    (ofIso b hb bi).comp (ofIso a ha ai) = ofIso (b ⊚ a) (by wt) (by wt) := by
  apply ext
  · intro U _
    simp [map_comp]
  · intro f
    simp [inv_comp_eq bi ai (by wt), Arr.comp_assoc]

/-- Rehost. -/
def ofEq (h : X = Y) : Slot X Y := ofIso X.id (by wt) (by wt)

theorem ofEq_cut (h : X = Y) (hU : U ≤ X.full) :
    (ofEq h).cut U = U :=
  (map_id ..).trans (inf_eq_left.mpr hU)

@[simp] theorem arr_ofEq_op (h : X = Y) (f : X.End) :
    ((ofEq h).op f).arr = f.arr := by
  rwₒ [ofEq, arr_ofIso_op, invIdentity, comp_id, id_comp]

@[simp] theorem ofEq_refl_comp (s : Slot X Y) :
    (ofEq rfl).comp s = s := by
  apply ext
  · intro U _
    rwₒ [comp_cut, ofEq_cut]
  · simp

@[simp] theorem comp_ofEq_refl (s : Slot X Y) :
    s.comp (ofEq rfl) = s := by
  apply ext
  · intro U hU
    rwₒ [comp_cut, ofEq_cut]
  · intro f
    rw [comp_op, show (ofEq rfl).op f = f from Hom.ext (arr_ofEq_op ..)]

theorem ofEq_comp (h : Y = Z) {a : C.Arr} (ha : a :ₒ X ⟶ Y) (i : a.Iso) :
    (ofEq h).comp (ofIso a ha i) = ofIso a (by wt) i := by cases h; simp

theorem ofIso_comp_eq {a : C.Arr} (ha : a :ₒ Y ⟶ Z) (i : a.Iso) (h : X = Y) :
    (ofIso a ha i).comp (ofEq h) = ofIso a (by wt) i := by cases h; simp

/-- Append a factor. -/
def right (X Y : C.Ob) : Slot X (X * Y) where
  cut U := (U ⊓ X.full) * Y.full
  op := {
    toFun := fun f => ⟨f.arr * Y.id, by wt⟩
    map_one' := Hom.ext (id_mul ..).symm
    map_mul' := fun f g => Hom.ext (comp_mul_id (by wt) Y)
    map_zero' := Hom.ext (show (X.zero X) * Y.id = _ by simp)
    map_add' := fun _ _ => Hom.ext (add_mul_arr (by wt) _)
  }
  cut_restrict _ := by rw [inf_assoc, inf_idem]
  spec := by
    refine ⟨Y, (X * Y).id, by wt, by wt, ?_, ?_⟩
    · intro U hU
      rw [inf_eq_left.mpr hU, map_id, inf_eq_left.mpr (by wt)]
    · intro f
      change f.arr * Y.id ⊚ (X * Y).id = _
      rwₒ [id_comp, comp_id]

theorem right_cut (Y : C.Ob) (hU : U ≤ X.full) :
    (right X Y).cut U = U * Y.full := by
  change (_ ⊓ X.full) * _ = _
  rw [inf_eq_left.mpr hU]

@[simp] theorem arr_right_op (Y : C.Ob) (f : X.End) :
    ((right X Y).op f).arr = f.arr * Y.id := rfl

def swap (X Y : C.Ob) : Slot (X * Y) (Y * X) := ofIso (X.swap Y) (by wt) (by wt)

/-- Prepend a factor. -/
def left (X Y : C.Ob) : Slot Y (X * Y) :=
  (swap Y X).comp (right Y X)

theorem left_cut (X : C.Ob) (hU : U ≤ Y.full) :
    (left X Y).cut U = X.full * U := by
  rwₒ [left, comp_cut, right_cut, swap, ofIso_cut, map_swap_mul]

@[simp] theorem arr_left_op (X : C.Ob) (f : Y.End) :
    ((left X Y).op f).arr = X.id * f.arr := by
  rwₒ [left, comp_op, swap, arr_ofIso_op, arr_right_op, inv_swap, ← Arr.comp_assoc,
    swap_nat_on f.on (show X.id :ₒ X ⟶ X by wt), Arr.comp_assoc,
    swap_swap, comp_id]

/-- Insert a factor. -/
def mid (X Y Z : C.Ob) : Slot (X * Z) (X * Y * Z) :=
  (ofIso (X.id * Z.swap Y) (by wt) (by wt)).comp (right _ Y)

/-- Append the same spectator to both factors. -/
def amp (X S : C.Ob) : Slot (X * X) (X * S * (X * S)) :=
  (ofEq (mul_assoc ..)).comp ((right _ S).comp (mid X S X))

theorem commute_op (f : X.End) (g : Y.End) :
    Commute ((right X Y).op f) ((left X Y).op g) := by
  apply Hom.ext
  simp only [Hom.arr_mul, arr_right_op, arr_left_op]
  rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]

/-- Two appended factors. -/
theorem right_assoc (X Y Z : C.Ob) :
    (ofEq (mul_assoc X Y Z)).comp ((right (X * Y) Z).comp (right X Y)) =
      right X (Y * Z) := by
  apply ext
  · intro U hU
    rwₒ [comp_cut, ofEq_cut, comp_cut, right_cut, right_cut, right_cut, mul_assoc, full_mul]
  · simp [id_mul, mul_assoc]

theorem right_one (X : C.Ob) :
    right X 1 = ofEq (mul_one _).symm := by
  apply ext
  · intro U hU
    rwₒ [right_cut, ofEq_cut, full_one, mul_one]
  · simp [id_one]

/-- Naturality of appending along two isomorphisms. -/
theorem right_iso {a b : C.Arr} (ha : a :ₒ X ⟶ Y) (hb : b :ₒ Z ⟶ W)
    (ai : a.Iso) (bi : b.Iso) :
    (ofIso (a * b) (by wt) (by wt)).comp (right X Z) =
      (right Y W).comp (ofIso a ha ai) := by
  apply ext
  · intro U hU
    rwₒ [comp_cut, comp_cut, right_cut, ofIso_cut, right_cut, map_mul_cut,
      map_full, bi.epi.im, hb.tgt, ofIso_cut]
  · intro f
    simp only [comp_op, arr_ofIso_op, arr_right_op, ai.inv_mul bi]
    rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, bi.comp_inv, hb.tgt]

variable (s : Slot X Y)

@[simp] theorem cut_bot : s.cut ⊥ = ⊥ := by
  obtain ⟨_, _, -, -, e, -⟩ := s.spec
  rwₒ [e, Cut.bot_mul_cut, map_bot]

@[simp] theorem cut_full : s.cut X.full = Y.full := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  rwₒ [e, ← full_mul, map_full, ai.epi.im, ha.tgt]

@[simp] theorem cut_sup (U V : C.Cut) : s.cut (U ⊔ V) = s.cut U ⊔ s.cut V := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  rwₒ [← s.cut_restrict U, ← s.cut_restrict V, ← s.cut_restrict (U ⊔ V),
    ← map_id, map_sup, map_id, map_id, e, e, e, Cut.sup_mul_cut, map_sup]

theorem cut_mono : Monotone s.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_map (f : X.End) (U : C.Cut) :
    s.cut (f.arr.map U) = (s.op f).arr.map (s.cut U) := by
  obtain ⟨S, a, ha, ai, e, p⟩ := s.spec
  rwₒ [e, ← s.cut_restrict U, e, ← map_comp, p, map_comp, map_mul_id,
    ← congrArg Ob.full f.on.src, map_inf_src]

theorem cut_im (f : X.End) : s.cut f.arr.im = (s.op f).arr.im := by
  rw [im, im, cut_map, f.on.src, cut_full, Hom.src_arr]

variable [C.FlatRects]

@[simp] theorem cut_inf (U V : C.Cut) : s.cut (U ⊓ V) = s.cut U ⊓ s.cut V := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  rwₒ [← s.cut_restrict U, ← s.cut_restrict V, ← s.cut_restrict (U ⊓ V),
    e, e, e, ← ai.mono.map_inf, ← Cut.inf_mul_cut (X := X) (Y := S)]
  rw [inf_inf_inf_comm, inf_idem]

theorem cut_comap (f : X.End) (U : C.Cut) :
    s.cut (f.arr.comap U) = (s.op f).arr.comap (s.cut U) := by
  obtain ⟨S, a, ha, ai, e, p⟩ := s.spec
  apply (ai.epi.comap_inj (by wt) (by wt)).mp
  rwₒ [e, ai.mono.comap_map, ← comap_comp, p, comap_comp,
    ← s.cut_restrict U, e, ai.mono.comap_map, comap_mul_id,
    ← congrArg Ob.full f.on.tgt, comap_inf_tgt]

theorem cut_ker (f : X.End) : s.cut f.arr.ker = (s.op f).arr.ker := by
  rw [ker, ker, cut_comap, cut_bot]

end Slot
end OAI.NumberTheory.BSD.RADCOM.Split
