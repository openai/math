module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Raw
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Shift
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-! Diagonal cone matching across the renewal spectator -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube Sheet

namespace Route
variable [EvalTheory] (r : Route)

abbrev J := r.o.J.obj 0

private lemma rf (a) :
    r.q.rf a = (r.s.q.rf a).right r.J := by
  obtain ⟨v,ej,eq⟩ := r.model.eq
  rw [eq, J, ← ej]
  exact r.D.rf_star r.Ps _ v

private lemma axes (a i B u t x) :
    r.q.axes a i B u t x = r.s.q.axes a i B u t x * (r.D.η.ob r.J).full := by
  obtain ⟨v,ej,eq⟩ := r.model.eq
  rw [eq, J, ← ej]
  rfl

private lemma box (a B u C) :
    boxCut (r.q.rf a) B u C =
      boxCut (r.s.q.rf a) B u C * (r.D.η.ob r.J).full := by
  rw [r.rf]
  change (r.D.η.arr ((r.s.q.rf a).res B C u * r.J.id)).ker = _
  rwₒ [Map.arr_mul, Map.arr_id, Arr.ker_mul_id]

/-- Diagonal value of the relay map. -/
abbrev twist (a c : ℚ) (B : Box) (u : ℝ) :=
  (r.D.η.ob ((r.parent a c).R.S B u)).id *
    (r.D.η.ob r.J).swap (r.D.η.ob (r.hor c))

private abbrev back (a c : ℚ) (B : Box) (u : ℝ) :=
  (r.D.η.ob ((r.parent a c).R.S B u)).id *
    (r.D.η.ob (r.hor c)).swap (r.D.η.ob r.J)

variable {a c : ℚ} {B : Box} {u : ℝ}

private lemma head :
    (r.src a c).R.S B u = (r.parent a c).R.S B u * r.J := by
  change (r.q.rf _).S B u = _
  rw [r.rf]; rfl

open Ob Arr

private lemma comp :
    r.back a c B u ⊚ r.twist a c B u = (r.D.η.ob ((r.src a c).obj B u)).id := by
  rwₒ [back, twist, ← id_mul_comp, swap_swap, ← id_mul, Loom.obj, r.head,
    mul_assoc, r.D.η.ob_mulT, r.D.η.ob_mulT]
  rfl

private lemma cross_back {X Z}
    (hx : X ≤ (r.D.η.ob ((r.parent a c).R.S B u)).full)
    (hz : Z ≤ (r.D.η.ob (r.parent a c).Z).full) :
    shiftCut r.J (r.back a c B u) (X * Z) = X * (r.D.η.ob r.J).full * Z := by
  change Z ≤ (r.D.η.ob (r.hor c)).full at hz
  rw [shiftCut, back, mul_assoc, map_id_mul hx, map_swap_mul hz le_rfl, mul_assoc]
  rw [src_swap]
  exact Cut.mul_le_full hz le_rfl

variable [LoomTheory] [MarkerAPI]

private lemma shift (ha : 0 < a) (hc : 0 < c) :
    Shift (r.parent a c) (r.src a c) B u r.J (shape r.p a c) (r.back a c B u) where
  on := by
    rw [back, Loom.obj, Loom.obj, r.head, mul_assoc, mul_assoc, r.D.η.ob_mulT, r.D.η.ob_mulT,
      r.D.η.ob_mulT, r.D.η.ob_mulT]
    constructor
    · rw [src_mul, src_id, src_swap]; rfl
    · rw [tgt_mul, tgt_id, tgt_swap]; rfl
  iso := (iso_id _).mul (iso_swap ..)
  box {C} _ := (r.cross_back ((r.parent_tight ha hc).box B u C) le_rfl).trans
    (congrArg (· * _) (r.box _ _ _ _).symm)
  y hi t x := (r.cross_back ((r.parent_tight ha hc).y hi B u t x) le_rfl).trans
    (congrArg (· * _) (r.axes _ _ _ _ _ _).symm)
  z {k} hk t x := (r.cross_back le_rfl ((r.parent_tight ha hc).z hk t x)).trans (by
    change _ = (r.D.η.ob ((r.src a c).R.S B u)).full * _
    rw [r.head, r.D.η.ob_mulT, full_mul]
    rfl)

lemma cone_twist (ha : 0 < a) (hc : 0 < c) {X}
    (hx : X ≤ (r.D.η.ob ((r.src a c).obj B B.mass)).full)
    {e L τ} (h : (r.twist a c B B.mass).map X =
      cone r.p (r.parent a c) B e L τ * (r.D.η.ob r.J).full) :
    X = cone r.p (r.src a c) B e L τ := by
  have lift := congrArg (r.back a c B B.mass).map h
  rw [← map_comp, r.comp, map_id, inf_of_le_left hx] at lift
  exact lift.trans ((r.shift ha hc).cone
    (((r.parent_tight ha hc).law τ).generic B B.mass)
    (t := .const (Y _) e L) (Finset.Subset.refl _))

end Route

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
