module

public import OAI.NumberTheory.BSD.C14.DCut

/-!
# Gap stretching by a box factor

If one side of a dual tensor box is a specialized cut and fixed, boxing
scales lengths in the other cut and respects both lattice operations.
A variant with the cross (join of cylinders) instead of box also respects
both lattice operations, but scales *colengths*.

This helper unifies via directed-gap scaling, without requiring preservation
of top or bottom (hence not using `OAI.NumberTheory.ShaFiniteness.Embed`). It also records the formal
consequences for an arrow boxed with a spectator factor: the natural
containment “map of box ≤ box of map” is equality if the kernel boxes
correctly.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

structure BoxStretch {L M : Type*} [ValLat L] [ValLat M]
    (c : ℝ) (f : L → M) : Prop where
  gap_eq (x y) : gap (f x) (f y) = c * gap x y

namespace BoxStretch

section
variable {L M : Type*} [ValLat L] [ValLat M] {c : ℝ} {f : L → M}

theorem of_inf_len
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hl : ∀ x, len (f x) = c * len x) :
    BoxStretch c f :=
  ⟨fun x y => by rw [gap, gap, ← hi, hl, hl, mul_sub]⟩

variable (h : BoxStretch c f)
include h

theorem len_sub (x y : L) :
    len (f x) - len (f y) = c * (len x - len y) := by
  rw [← gap_sub_rev, ← gap_sub_rev x y, h.gap_eq, h.gap_eq, mul_sub]

theorem d1_eq (x y : L) :
    d1 (f x) (f y) = c * d1 x y := by
  rw [d1, d1, h.gap_eq, h.gap_eq, mul_add]

variable [Strict M]

theorem mono : Monotone f := by
  intro x y le
  rw [← gap_eq_zero, h.gap_eq, gap_of_le le, mul_zero]

theorem le_iff [Strict L] (hc : 0 < c) {x y : L} :
    f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h.gap_eq, mul_eq_zero, or_iff_right hc.ne', gap_eq_zero]

theorem inf (x y : L) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_len_eq (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  have he := h.len_sub x (x ⊓ y)
  rw [← HeckeWeil.AR.gap_eq, ← h.gap_eq, gap] at he
  exact sub_right_inj.mp he

theorem sup (x y : L) : f (x ⊔ y) = f x ⊔ f y := by
  refine (eq_of_len_eq (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_).symm
  have he := h.len_sub (x ⊔ y) y
  rw [← gap_eq_sup, ← h.gap_eq, gap_eq_sup] at he
  exact sub_left_inj.mp he.symm

/-- If the box stretches inside the cylinder, then the cross stretches
by the difference. -/
theorem sup_const {b : ℝ} (v : M)
    (hb : BoxStretch b (fun x => f x ⊓ v)) :
    BoxStretch (c-b) (fun x => f x ⊔ v) := by
  constructor
  intro x y
  rw [gap_eq_sup, sup_sup_sup_comm, sup_idem, ← h.sup, sub_mul, gap_eq_sup,
    ← h.len_sub, ← hb.len_sub]
  linarith only [len_val (f (x ⊔ y)) v, len_val (f y) v]

end

open ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {C D : Stage} [D.Strict] {X Y : C.Obj} {X' Y' : D.Obj}
    {c : ℝ} {sx : X.DCut → X'.DCut} {sy : Y.DCut → Y'.DCut}
    (hx : BoxStretch c sx) (hy : BoxStretch c sy)
    (f : X ⟶ₒ Y) (g : X' ⟶ₒ Y')

include hx hy

/-- The one-sided compatibility of boxed images becomes exact by lengths. -/
theorem dmap_eq (hbot : sx ⊥ = ⊥) (hk : sy ⊤ ⊓ g.dker = sy f.dker) (V : Y.DCut)
    (hle : g.dmap (sy V) ≤ sx (f.dmap V)) :
    g.dmap (sy V) = sx (f.dmap V) := by
  have hker : sy V ⊓ g.dker = sy V ⊓ sy f.dker := by
    rw [← hk, ← inf_assoc, inf_eq_left.mpr (hy.mono le_top)]
  refine eq_of_len_eq hle ?_
  have lx := hx.len_sub (f.dmap V) ⊥
  rw [hbot, DCut.len_bot, DCut.len_bot, sub_zero, sub_zero] at lx
  rw [lx, g.len_dmap, f.len_dmap, ← hy.gap_eq]
  rw [gap, gap, hker]

/-- If images match, inverse images match *inside* the stretching carrier. -/
theorem inf_dcomap_eq (hm : ∀ V, g.dmap (sy V) = sx (f.dmap V)) (U : X.DCut) :
    sy ⊤ ⊓ g.dcomap (sx U) = sy (f.dcomap U) := by
  symm
  refine eq_of_len_eq (le_inf (hy.mono le_top) ?_) ?_
  · rw [← Hom.dmap_le_iff_le_dcomap, hm]
    exact hx.mono (f.dgc.l_u_le U)
  · have hg : gap (sy ⊤) (g.dcomap (sx U)) = gap (sy ⊤) (sy (f.dcomap U)) := by
      rw [← g.gap_dmap, hm, hx.gap_eq, f.gap_dmap, ← hy.gap_eq]
    rw [gap, gap, inf_eq_right.mpr (hy.mono le_top)] at hg
    exact sub_right_inj.mp hg.symm

end BoxStretch
end OAI.NumberTheory.BSD
