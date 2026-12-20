module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Scale
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Slope
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Grams on Coh

Use `Good.tuned_r` and `Good.tuned_d` directly for the Tuned API.
Additional results:

* Gram for W.r equals generic rank Gram (`Good.gram_r`).
* Neutrals are degree scalers by rank. Gram degree scales
  (`Good.gram_d_left`, `Good.gram_d_right`).
* If a bundle pencil at a width has slopes ≥ 0,
  its degree extension is positive there; in particular
  `Good.positive_d` and `gram_d_nonneg` for neutral.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} {W : Coh} {F G H : Pen T W.C} {u v : HMat ℕ}

lemma Coh.Neutral.scaler_d {X} (h : W.Neutral X) :
    Pen.Scaler (fun _ => True) W.d X (W.r X) :=
  .of_flat h.bundle.flat (fun _ _ => trivial)
    (fun _ _ => by rw [W.d_mul h.bundle, h.eq, zero_mul, add_zero])

variable [T.Laws] [W.Metric]

lemma Pen.Ex.slope_lower [Steps] (h : F.Ex) (b : F.Bun) {t : ℝ}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hle : u ≤ v)
    (hl : (W.slope (F.obj u)).Lower t) :
    (W.slope (F.obj v)).Lower t := by
  rw [(b hu).lower_iff_hi] at hl
  rw [(b hv).lower_iff_hi]
  have stable := b.stable_hi t
  refine le_antisymm (stable.le hv) ?_
  obtain ⟨ι, _, c, hc, hg⟩ := h.gen.exists_gen hu hv hle
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hg y hy
  apply Cut.sum_mem
  intro i _
  apply stable.action hu hv (hc i)
  exact ⟨x i, hl ▸ hx i, rfl⟩

lemma Pen.Ex.sunny_d [Steps] (h : F.Ex) (b : F.Bun) (hu : u ∈ F.dom)
    (hl : (W.slope (F.obj u)).Lower 0) : (F.ep W.d).Sunny u :=
  h.sunny_ep (fun _ _ => trivial) W.additiveOn_d hu
    (fun _ hv le => by simpa [(b hv).slope_moment] using (h.slope_lower b hu hv le hl).moment)

variable [Pen.Laws] [W.Linear KB] [W.TensorCompat]
variable {Y : Tests T W.N}

namespace Tests.Good
variable (h : Y.Good)
include h

lemma ext_r [W.Strict] (hf : F.Fine) {S} (hs : Fresh F.supp S) :
    F.extSys Y.c W.r S = F.gen.extSys Y.g Ob.rk S := by
  have p := h.tuned_r.prod_fine hf hs
  exact (h.tuned_g.ext_joint (hf.pushT W.η).sound_true hs
    ((h.tuned_r.prod_joint hf hs).pushT W.η) (p.pushT W.η).sound_true).symm

lemma gram_r [W.Strict] (hf : F.Fine) (u) :
    F.gram Y.c W.r u = F.gen.gram Y.g Ob.rk u :=
  gram_congr (fun _ => h.ext_r hf) _

omit [Pen.Laws] in
lemma tuned_bundle :
    Y.c.Tuned Y.J W.Bundle W.d :=
  h.tuned_d.restrict (fun _ _ => trivial) (Pen.bundle_kClosed W)
    (fun _ _ _ hx _ _ => hx.mul (Y.neutral ..).bundle)

lemma positive_d_lower (hf : F.Sound W.Bundle) (hu : u ∈ F.dom)
    (hl : (W.slope (F.obj u)).Lower 0) :
    PositiveAt F.supp (F.extSys Y.c W.d) u where
  «on» := (hf.width hu).on
  sunny {S} hs := by
    refine .of_eps (HMat.diagId (footprint S)) fun ε hε => ?_
    have p := h.tuned_bundle.prod_sound hf hs
    have j := h.tuned_bundle.prod_joint hf.fine hs
    have v := h.tuned_bundle.diag_mem hs.batch hε
    refine p.ex.sunny_d p.all (j.mem hu v) ?_
    rw [j.obj hu v, W.slope_mul (hf.all hu) (Y.neutral ..).bundle]
    simpa using hl.mul (Y.neutral S (ε • HMat.diagId (footprint S))).lower

lemma positive_d (hf : F.Sound W.Bundle) (hu : u ∈ F.dom)
    (hn : W.Neutral (F.obj u)) :
    PositiveAt F.supp (F.extSys Y.c W.d) u :=
  h.positive_d_lower hf hu hn.lower

variable [GramTheory]

lemma gram_d_nonneg (hf : F.Sound W.Bundle) (hu : u ∈ F.dom)
    (hn : W.Neutral (F.obj u)) :
    0 ≤ F.gram Y.c W.d u :=
  (h.tuned_bundle.tensorial hf).gram_nonneg h.test (h.positive_d hf hu hn)

lemma gram_d_left (j : H.Joint F G) (hf : F.Fine) (hg : G.Act) (hh : H.Fine)
    (hu : u.On F.supp) (hv : v ∈ G.dom)
    (hn : W.Neutral (G.obj v)) :
    (H.gram Y.c W.d (u+v)).onSet F.supp = W.r (G.obj v) • F.gram Y.c W.d u :=
  h.tuned_d.gram_left j hh.sound_true hf.sound_true hg hu hv hn.scaler_d

lemma gram_d_right (j : H.Joint F G) (hf : F.Act) (hg : G.Fine) (hh : H.Fine)
    (hu : u ∈ F.dom) (hv : v.On G.supp)
    (hn : W.Neutral (F.obj u)) :
    (H.gram Y.c W.d (u+v)).onSet G.supp = W.r (F.obj u) • G.gram Y.c W.d v :=
  h.tuned_d.gram_right j hh.sound_true hf hg.sound_true hu hv hn.scaler_d

end Tests.Good
end OAI.NumberTheory.BSD.RADCOM
