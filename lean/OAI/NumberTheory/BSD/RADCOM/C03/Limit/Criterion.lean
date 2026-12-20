module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# A criterion for box laws on a full chart

To prove rectangle and strips degrees, test on cylinder inclusions and
projections.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet Sheet.Arr Sheet.Ob Sheet.Cut

variable {G : Sheet} [G.Ab] [G.Tensor] [G.Length]
variable {S : Shell G}

/-- Cylinder criterion. -/
public structure Boxes (c : Chart S ℝ) (P : S.Box S S) (q : S.Shapes) : Prop where
  law : c.Law
  full : c.Full q
  d {A B} : S.Ok A → S.Ok B →
    c.d (P.box A B) = c.d A * (S.η B).rk + (S.η A).rk * c.d B
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  incl {A B X} : c.Reg A X → S.Ok B →
    c.Tight (P.box (q.sub A X) B) (P.box A B) ((S.η A).incl X * (S.η B).id)
  proj {A B X} : c.Reg A X → S.Ok B →
    c.Integral (P.box A B) (P.box (q.quot A X) B) ((S.η A).proj X * (S.η B).id)

namespace Boxes
open OAI.NumberTheory.HeckeWeil.AR

variable {c : Chart S ℝ} {P : S.Box S S} {q : S.Shapes} (h : Boxes c P q)
variable {A B : S.F} {X X' Y Y' : G.Cut}
include h

theorem rk (x : c.Reg A X) : (S.η (q.sub A X)).rk = len X :=
  (h.full.incl x).on.src ▸ rk_sub (h.law.le x)

theorem deg (x : c.Reg A X) : c.d (q.sub A X) = c.deg A X := by
  rw [← (h.full.incl x).deg_im_mono h.law (mono_incl ..), im_incl (h.law.le x)]

variable [G.Rectangle] [G.PureRects]

omit h [G.Length] in
theorem mono : ((S.η A).incl X * (S.η B).id).Mono := by
  rw [Mono, ker_mul_id, (mono_incl ..).ker, bot_mul_cut]

theorem cyl (a : S.Ok A) (y : c.Reg B Y) :
    c.Reg (P.box A B) ((S.η A).full * Y) ∧
      c.deg (P.box A B) ((S.η A).full * Y) = c.d A * len Y + (S.η A).rk * c.deg B Y := by
  have i := h.incl y a
  have s := h.swap (h.law.ok y) a
  have r := i.im h.law
  have mk := And.intro (s.map h.law r)
    ((s.deg_map h.law r).trans (i.deg_im_mono h.law mono))
  rw [im_mul, im_id, im_incl (h.law.le y), map_swap_mul (h.law.le y) le_rfl,
    h.d (h.full.incl y).ok_src a, h.rk y, h.deg y] at mk
  exact mk.imp_right fun e => e.trans (by ring)

public theorem rect (x : c.Reg A X) (y : c.Reg B Y) :
    c.Reg (P.box A B) (X * Y) ∧
      c.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c.deg B Y := by
  have j := h.full.incl x
  have i := h.incl x (h.law.ok y)
  obtain ⟨r, e⟩ := h.cyl j.ok_src y
  have mk := And.intro (i.map h.law r) ((i.deg_map_mono h.law mono r).trans e)
  rwa [map_mul_id (by rw [j.on.src]) (h.law.le y), map_full j.on.src,
    im_incl (h.law.le x), h.rk x, h.deg x] at mk

/-- Exact decrement of rectangle degree on projection. -/
theorem proj_degree (x' : c.Reg A X') (x : c.Reg A X) (hx : X' ≤ X)
    (y : c.Reg B Y) :
    c.deg (P.box (q.quot A X') B) (((S.η A).proj X').map X * Y) =
      c.deg (P.box A B) (X*Y) - c.deg (P.box A B) (X'*Y) := by
  have p := h.full.proj x'
  rw [(h.rect (p.map h.law x) y).2, (h.rect x y).2, (h.rect x' y).2,
    len_map_proj (h.law.le x') (h.law.le x), gap_eq, inf_eq_right.mpr hx,
    p.deg_map h.law x (by rwa [ker_proj (h.law.le x')]), ker_proj (h.law.le x')]
  ring

public theorem strips (x' : c.Reg A X') (x : c.Reg A X) (hx : X' ≤ X)
    (y' : c.Reg B Y') (y : c.Reg B Y) (hy : Y' ≤ Y) :
    c.deg (P.box A B) (X' * Y') + c.deg (P.box A B) (X' * Y ⊔ X * Y') =
      c.deg (P.box A B) (X' * Y) + c.deg (P.box A B) (X * Y') := by
  have r := (h.rect x' y).1
  have s := (h.rect x y').1
  have u := h.law.le x
  have u' := h.law.le x'
  have v := h.law.le y
  have v' := h.law.le y'
  apply le_antisymm
  · have i := (h.proj x' (h.law.ok y)).deg_map h.law (h.law.sup r s)
    have t : X ≤ ((S.η A).proj X').src.full := by rwa [src_proj]
    rw [ker_mul_id, ker_proj u', sup_inf_assoc_of_le _ (mul_le_mul' le_rfl v),
      mul_inf_mul_cut u u' v' le_rfl, inf_eq_right.mpr hx, inf_eq_left.mpr v',
      sup_eq_left.mpr (mul_le_mul' le_rfl hy), map_sup, map_mul_id (hx.trans t) v,
      map_mul_id t v', (map_eq_bot_iff (hx.trans t)).mpr (ker_proj u').ge, bot_mul_cut,
      bot_sup_eq, h.proj_degree x' x hx y', ← add_sub_assoc] at i
    exact (le_sub_iff_add_le').mp i
  · have i := h.law.supermod r s
    rwa [mul_inf_mul_cut u' u v v', inf_eq_left.mpr hx, inf_eq_right.mpr hy] at i

end Boxes
end OAI.NumberTheory.BSD.RADCOM.Chart
