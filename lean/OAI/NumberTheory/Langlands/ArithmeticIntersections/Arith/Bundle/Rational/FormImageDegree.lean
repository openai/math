module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Interval degree for the image form

An integral map from A to B, mapping X onto the full generic fiber,
gives a form on B from the image of the saturation of X.
Its degree on any cut is a difference of degrees at the source.
If an arbitrary form on B receives this image up to finite colength cost,
its degree function has uniform comparison to this slice.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A B : R.Bundle}

variable {X : A.Cut} {f : Mor A.obj B.obj}

/-- Interval degree for the image form. -/
theorem Rational.d_slice (hx : A.Rational X)
    (hf : (A.map B f).push X = ⊤)
    {L : Form B.gen} (hl : L ≤ B.form) (he : B.shadow L = f.push (A.sat X))
    (Y : B.Cut) :
    A.d (X ⊓ (A.map B f).pull Y) =
      L.d Y + ↑(R.deg (A.sat X ⊓ f.ker).obj) := by
  by_cases hy : B.Rational Y
  · have h := (hy.isSat_pull L.rep (B.fromForm hl)).d_eq
    rw [map_fromForm, Mor.aid_pull] at h
    change _ = L.rep.d _ + _
    rw [h, ← R.deg_push_of_monic (B.fromForm_monic hl), Mor.push_pull, range_fromForm,
      inf_comm _ (B.shadow L), he, (hx.inf (hy.pull A f)).d_eq, hx.sat_inf (hy.pull A f),
      hy.sat_pull, ← Mor.push_inf_pull, R.deg_push, inf_assoc, inf_eq_right.mpr (f.ker_le_pull _),
      ← EReal.coe_add, sub_add_cancel]
  · have hbot : L.d Y = ⊥ := bot_unique ((Form.d_mono hl Y).trans (by
      rw [d_form, d_eq_bot.mpr hy]))
    rw [hbot, EReal.bot_add, d_eq_bot]
    intro h
    exact hy (by simpa only [Mor.push_inf_pull, hf, top_inf_eq] using h.push B f)

/-- If X maps generically onto B, and a form L on B contains
the integral image up to leakage cost e, the image form
approximates it in both directions with explicit uniform errors.
Also the interval inside X has exactly the degree function of
the image form, up to an additive constant. -/
theorem Rational.exists_slice (hx : A.Rational X)
    (hf : (A.map B f).push X = ⊤)
    {L : Form B.gen} (hl : L ≤ B.form)
    {e : ℝ} (he : R.deg (A.sat X).obj -
      R.deg (A.sat X ⊓ f.pull (B.shadow L)).obj ≤ e) :
    ∃ I ≤ B.form, I.deg = R.deg (A.sat X).obj - R.deg (A.sat X ⊓ f.ker).obj ∧
      (∀ Y, A.d (X ⊓ (A.map B f).pull Y) =
        I.d Y + ↑(R.deg (A.sat X ⊓ f.ker).obj)) ∧
      (∀ Y, I.d Y ≤ L.d Y + e) ∧
      (∀ Y, L.d Y ≤ I.d Y + ↑(L.deg - I.deg + e)) := by
  obtain ⟨I, hi, hei⟩ := B.exists_shadow (f.push (A.sat X)) (by
    rw [A.fiber_push, hx.fiber_sat, hf])
  refine ⟨I, hi, by rw [← B.deg_shadow hi, hei, R.deg_push], hx.d_slice hf hi hei, ?_⟩
  obtain ⟨M,hm,hm',hm''⟩ := B.exists_glb_shadow hi hl
  have h₁ : M ≤ I := hm'.1 (by simp)
  have h₂ : M ≤ L := hm'.1 (by simp)
  have h : I.deg - M.deg ≤ e := by
    rw [← B.deg_shadow hi, ← B.deg_shadow hm, hm'', hei, ← Mor.push_inf_pull, R.deg_push,
      R.deg_push, inf_assoc, inf_eq_right.mpr (f.ker_le_pull _), sub_sub_sub_cancel_right]
    exact he
  refine ⟨fun Y => (Form.d_le_add h₁ Y).trans (add_le_add (Form.d_mono h₂ Y)
    (EReal.coe_le_coe_iff.mpr h)), fun Y => ?_⟩
  apply (Form.d_le_add h₂ Y).trans
  refine add_le_add (Form.d_mono h₁ Y) (EReal.coe_le_coe_iff.mpr ?_)
  rw [sub_add, sub_le_sub_iff_left, sub_le_comm]
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
