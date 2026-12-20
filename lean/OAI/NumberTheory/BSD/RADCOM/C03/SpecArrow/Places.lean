module
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime

/-!
# Places and arrow specialization

At a given place, shifts at a coprime place do not affect specializability.
This applies in particular to arrows that are integral after a twist.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {v w : W.Place} {A B : W.C.Ob}
    {h s t : ℝ} {f : W.G.Arr}

namespace Place

theorem specializes_step (v w : W.Place) (p : 0 ≤ h)
    (a : W.Bundle A) (le : s ≤ t) :
    v.Specializes h (w.shift s A) (w.shift t A) (W.η.ob A).id (v.redArr h (w.step s t A)) := by
  rw [← w.eta_step le]
  exact v.specializes_arr p (by wt) (by wt) (by wt)

theorem Coprime.shifts (c : v.Coprime w) (e : v.Extended)
    (p : 0 ≤ h) (a : W.Bundle A) (s t : ℝ) :
    ∃ g, v.Specializes h (w.shift s A) (w.shift t A) (W.η.ob A).id g ∧ g.Iso := by
  rcases le_total s t with le | le
  · exact ⟨_, v.specializes_step w p a le, c.iso_redArr_step p le A⟩
  · have i := c.iso_redArr_step p le A
    have k := (v.specializes_step w p a le).inv e (by wt) i
    have z : (W.η.ob A).id.inv = (W.η.ob A).id :=
      (iso_id _).inv_eq_of_right (by wt) (by rwₒ [id_comp]; rfl)
    rw [z] at k
    exact ⟨_, k, i.inv⟩

theorem Specializable.of_shift_right (u : v.Specializable h A (w.shift t B) f)
    (c : v.Coprime w) (e : v.Extended) :
    v.Specializable h A B f := by
  obtain ⟨_,g,_⟩ := c.shifts e u.nonneg (A := B) (by simpa using u.right) t 0
  have k := g.comp u.specializes e
  rwₒ [id_comp, shift_zero] at k
  exact k.specializable

theorem Specializable.shift_right (u : v.Specializable h A B f)
    (c : v.Coprime w) (e : v.Extended) (t : ℝ) :
    v.Specializable h A (w.shift t B) f := by
  obtain ⟨_,g,_⟩ := c.shifts e u.nonneg u.right 0 t
  rw [shift_zero] at g
  have k := g.comp u.specializes e
  rwₒ [id_comp] at k
  exact k.specializable

theorem Specializable.shadow_shift_right (u : v.Specializable h A B f)
    (e : v.Extended) (w : W.Place) (ht : 0 ≤ t) :
    v.shadow h A (w.shift t B) f =
      v.redArr h (w.step 0 t B) ⊚ v.shadow h A B f := by
  have g := v.specializes_step w u.nonneg u.right ht
  rw [shift_zero] at g
  have k := g.comp u.specializes e
  rwₒ [id_comp] at k
  exact k.shadow

end Place

theorem Integral.specializable_of_shift (u : W.Integral A (w.shift t B) f)
    (c : v.Coprime w) (e : v.Extended) (p : 0 ≤ h) :
    v.Specializable h A B f :=
  (u.specializes v p).specializable.of_shift_right c e

/-- When `f` lifts after increasing the target lattice elsewhere, the
lift reduction recovers the specialization (the step reduction here
is itself an iso). -/
theorem Integral.redArr_shift (u : W.Integral A (w.shift t B) f)
    (c : v.Coprime w) (e : v.Extended) (p : 0 ≤ h) (ht : 0 ≤ t) :
    v.redArr h (W.lift A (w.shift t B) f) =
      v.redArr h (w.step 0 t B) ⊚ v.shadow h A B f := by
  rw [← (u.specializes v p).shadow]
  exact (u.specializable_of_shift c e p).shadow_shift_right e w ht

end OAI.NumberTheory.BSD.RADCOM.Coh
