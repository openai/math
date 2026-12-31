module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.EquivExact
public import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Tactic.Linarith

/-!
# Translating a window

Translation action on window lattices. Underlying canonical isomorphism
`translateIso` reduces to the expected isomorphism on line twists by presenting
from the line at the upper endpoint.

A simple criterion: every window subobject is `(v.reduce a b).sub U`.
Translation carries this subobject to `(v.reduce c d).sub U`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {a b c d : ℝ}

theorem shift_isEquiv (t : ℝ) : (v.shift t).IsEquiv :=
  .of_inverse (v.shiftCancel t).symm
    ((v.shiftMulIso (neg_add_cancel t)).trans v.shiftUnitIso)

variable {t : ℝ}

theorem translate_ker (h : width a b = width c d) (e : b + t = d) (X : R.C) :
    ((v.shift t).map (v.proj a b X)).ker =
      ((v.shiftMul e X).hom ≫ₐ v.proj c d X).ker := by
  unfold width at h
  rcases le_or_gt b a with hab | hab
  · have hcd : d ≤ c := by
      apply sub_nonpos.mp
      calc
        _ ≤ max (d-c) 0 := le_max_left _ _
        _ = 0 := h.symm.trans (max_eq_right (sub_nonpos.mpr hab))
    rw [((v.shift t).map_isZero (v.reduce_isZero hab X)).eq_to ((v.shift t).map _),
      (v.reduce_isZero hcd X).eq_to (_ ≫ₐ _), Mor.ker_zero, Mor.ker_zero]
  rw [max_eq_left (by linarith)] at h
  have k : 0 ≤ d - c :=
    le_of_not_gt fun z => (sub_pos.mpr hab).ne' (h.trans (max_eq_right z.le))
  rw [max_eq_left k] at h
  have e' : a + t = c := by linarith

  apply (v.shiftMul e X).hom_monic.push_injective
  rw [Mor.ker_seq, (v.shiftMul e X).hom_epic.push_pull,
    ← (v.shift_exact t).sub_ker, ← ExactA.iff_range.mp (v.proj_exact hab.le X),
    (v.shift_exact t).sub_range, ← Mor.range_seq, v.shift_trans e' e hab.le,
    (v.shiftMul e' X).hom_epic.range_seq]
  exact ExactA.iff_range.mp (v.proj_exact (sub_nonneg.mp k) X)

/-- Tensor a window with a line to translate it. -/
def translateIso (h : width a b = width c d) (e : b + t = d) (X : R.C) :
    IsoA (v.shift t (v.reduce a b X)) (v.reduce c d X) :=
  ((v.shift_exact t).map_epic (v.proj_epic a b X)).iso
    ((v.shiftMul e X).hom_epic.seq (v.proj_epic c d X)) (v.translate_ker h e X)

theorem proj_translateIso (h : width a b = width c d) (e : b + t = d) (X : R.C) :
    (v.shift t).map (v.proj a b X) ≫ₐ (v.translateIso h e X).hom =
      (v.shiftMul e X).hom ≫ₐ v.proj c d X :=
  Mor.Epic.iso_hom ..

variable {X Y : R.C}

theorem translateIso_nat (h : width a b = width c d) (e : b + t = d) (f : Mor X Y) :
    (v.shift t).map ((v.reduce a b).map f) ≫ₐ (v.translateIso h e Y).hom =
      (v.translateIso h e X).hom ≫ₐ (v.reduce c d).map f := by
  apply ((v.shift_exact t).map_epic (v.proj_epic a b X)).cancel.mp

  rw [raₐ% (v.proj_translateIso h e X), ← Mor.seq_assoc, ← AF.map_seq, ← v.proj_nat,
    AF.map_seq, Mor.seq_assoc, v.proj_translateIso,
    raₐ% (v.shiftMul_nat e f), v.proj_nat]

/-- Translation on window subobjects. -/
def translate (h : width a b = width c d) (X : R.C) :
    Sb (v.reduce a b X) ≃o Sb (v.reduce c d X) :=
  ((v.shift_isEquiv (d - b)).sub _).trans
    (v.translateIso h (add_sub_cancel b d) X).sub

theorem translate_eq (h : width a b = width c d) (e : b + t = d)
    (U : Sb (v.reduce a b X)) :
    v.translate h X U = (v.translateIso h e X).hom.push ((v.shift t).sub U) := by
  obtain rfl : t = d - b := by linarith
  rfl

/-- Natural translation of an arbitrary window arrow, not necessarily a reduction. -/
theorem translate_push_of_comm {a' b' c' d' : ℝ}
    (h : width a b = width c d) (e : b + t = d)
    (h' : width a' b' = width c' d') (e' : b' + t = d')
    {f : Mor (v.reduce a b X) (v.reduce a' b' Y)}
    {g : Mor (v.reduce c d X) (v.reduce c' d' Y)}
    (p : (v.shift t).map f ≫ₐ (v.translateIso h' e' Y).hom =
      (v.translateIso h e X).hom ≫ₐ g)
    (U : Sb (v.reduce a b X)) :
    v.translate h' Y (f.push U) = g.push (v.translate h X U) := by
  rw [v.translate_eq h e, v.translate_eq h' e', (v.shift_exact t).sub_push,
    ← Mor.seq_push, p, Mor.seq_push]

theorem translate_pull_of_push {a' b' c' d' : ℝ}
    (h : width a b = width c d) (h' : width a' b' = width c' d')
    {f : Mor (v.reduce a b X) (v.reduce a' b' Y)}
    {g : Mor (v.reduce c d X) (v.reduce c' d' Y)}
    (p : ∀ U, v.translate h' Y (f.push U) = g.push (v.translate h X U))
    (W : Sb (v.reduce a' b' Y)) :
    v.translate h X (f.pull W) = g.pull (v.translate h' Y W) := by
  apply eq_of_forall_le_iff
  intro U
  obtain ⟨U, rfl⟩ := (v.translate h X).surjective U
  rw [OrderIso.le_iff_le, ← Mor.push_le_iff, ← Mor.push_le_iff, ← p, OrderIso.le_iff_le]

theorem translate_push (h : width a b = width c d) (f : Mor X Y)
    (U : Sb (v.reduce a b X)) :
    v.translate h Y (((v.reduce a b).map f).push U) =
      ((v.reduce c d).map f).push (v.translate h X U) :=
  v.translate_push_of_comm h (add_sub_cancel b d) h (add_sub_cancel b d)
    (v.translateIso_nat h _ f) U

theorem translate_pull (h : width a b = width c d) (f : Mor X Y)
    (W : Sb (v.reduce a b Y)) :
    v.translate h X (((v.reduce a b).map f).pull W) =
      ((v.reduce c d).map f).pull (v.translate h Y W) :=
  v.translate_pull_of_push h h (v.translate_push h f) W

theorem translate_sub (h : width a b = width c d) (U : Sb X) :
    v.translate h X ((v.reduce a b).sub U) = (v.reduce c d).sub U := by
  rw [AF.sub, AF.sub, ← Mor.push_top, v.translate_push, map_top, Mor.push_top]

/-- Every window subobject reduces from a coherent subobject. -/
theorem reduce_surjective (a b : ℝ) (X : R.C) :
    Function.Surjective ((v.reduce a b).sub (X := X)) := by
  intro W
  obtain ⟨U, hu⟩ := (v.shift_isEquiv b).sub_surjective ((v.proj a b X).pull W)
  refine ⟨U, ?_⟩
  have : (v.proj a b X).push ((v.shift b).sub U) = (v.reduce a b).sub U := by
    rw [AF.sub, AF.sub, ← Mor.range_seq, proj_nat, (v.proj_epic _ _ _).range_seq]
  rw [← this, hu, (v.proj_epic a b X).push_pull]

theorem translate_translate {e g : ℝ} (h : width a b = width c d)
    (k : width c d = width e g) (U : Sb (v.reduce a b X)) :
    v.translate k X (v.translate h X U) = v.translate (h.trans k) X U := by
  obtain ⟨W, rfl⟩ := v.reduce_surjective a b X U
  rw [translate_sub, translate_sub, translate_sub]

theorem translate_self (U : Sb (v.reduce a b X)) :
    v.translate (show width a b = _ from rfl) X U = U := by
  obtain ⟨W, rfl⟩ := v.reduce_surjective a b X U
  rw [translate_sub]

theorem translate_symm (h : width a b = width c d) (X : R.C) :
    (v.translate h X).symm = v.translate h.symm X := by
  apply OrderIso.ext
  funext U
  apply (v.translate h X).injective
  rw [OrderIso.apply_symm_apply, translate_translate, translate_self]

theorem translate_as_range (h : width a b = width c d) (e : b + t = d)
    (U : Sb (v.reduce a b X)) :
    v.translate h X U =
      ((v.shift t).map U.incl ≫ₐ (v.translateIso h e X).hom).range := by
  rw [v.translate_eq h e, Mor.range_seq]; rfl

/-- Object of translated window subobject identified with shifted object. -/
def translateObjIso (h : width a b = width c d) (e : b + t = d)
    (U : Sb (v.reduce a b X)) :
    IsoA (v.translate h X U).obj (v.shift t U.obj) :=
  (v.translate h X U).incl_monic.iso
    (((v.shift_exact t).map_monic U.incl_monic).seq (v.translateIso h e X).hom_monic)
    ((Sb.range_incl _).trans (v.translate_as_range h e U))

theorem deg_translate (h : width a b = width c d) (U : Sb (v.reduce a b X)) :
    R.deg (v.translate h X U).obj = R.deg U.obj := by
  rw [R.deg_iso (v.translateObjIso h (add_sub_cancel b d) U)]
  simp

theorem len_translate (h : width a b = width c d) (U : Sb (v.reduce a b X)) :
    v.len (v.translate h X U).obj = v.len U.obj := by
  rw [len, deg_translate, len]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
