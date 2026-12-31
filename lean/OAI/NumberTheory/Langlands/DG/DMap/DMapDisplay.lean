module

public import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale

/-! # Scale and display comparisons for dg arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.DMap

open CategoryTheory Limits

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
  {P P' : Price A.triCat} {Q Q' : Price B.triCat} {R : Price C.triCat}
  {F : A ⟶ B} {G : B ⟶ C} {r s t d p : ℝ} {X : A.Obj}

namespace Shows

variable (a : F.Shows P Q r)
include a

theorem mass (X : A.Obj) : Q.mass (F.obj X) = r * P.mass X :=
  (a.display.mass X).trans (P.scale_mass a.pos 0 X)

theorem isZero_iff : IsZero (F.obj X) ↔ IsZero X := a.display.isZero_iff

theorem high_iff : Q.High p (F.obj X) ↔ P.High p X :=
  a.display.high_iff.trans (by simp only [Price.scale_high, sub_zero])

theorem low_iff : Q.Low p (F.obj X) ↔ P.Low p X :=
  a.display.low_iff.trans (by simp only [Price.scale_low, sub_zero])

theorem ge_iff : Q.Ge p (F.obj X) ↔ P.Ge p X :=
  a.display.ge_iff.trans (by simp only [Price.scale_ge, sub_zero])

theorem reflectsIsomorphisms : F.h.ReflectsIsomorphisms := a.display.reflectsIsomorphisms

theorem toll (nn : 0 ≤ d) (le : r ≤ Real.exp d) : F.Toll P Q d where
  sends := a.sends.mono nn
  mass X := (a.mass X).trans_le (mul_le_mul_of_nonneg_right le (P.mass_nonneg X))

theorem bounded : P.MapBounded Q F.h := ⟨⟨0,a.sends⟩, ⟨r, fun X => (a.mass X).le⟩⟩


theorem display' : P.Display (Q.scale r⁻¹ 0) F.h := by
  simpa only [P.scale_scale a.pos (inv_pos.mpr a.pos), inv_mul_cancel₀ a.pos.ne',
    mul_inv_cancel₀ a.pos.ne', add_zero, Price.scale_one]
    using a.display.scale (inv_pos.mpr a.pos) 0

theorem close (b : F.Shows P' Q' r) (c : Q.Close Q' d) : P.Close P' d :=
  a.display'.close b.display' (c.scale (inv_pos.mpr a.pos) 0)

theorem unique (b : F.Shows P' Q r) : P = P' :=
  a.display'.unique b.display'

theorem unique_scale (b : F.Shows P Q s) (nz : ¬ IsZero X) : r = s :=
  mul_right_cancel₀ (mt P.mass_eq_zero_iff.mp nz) ((a.mass X).symm.trans (b.mass X))

end Shows

theorem shows_of_trans (b : G.Shows Q R s) (c : (F ≫ G).Shows P R (r * s)) :
    F.Shows P Q r where
  pos := pos_of_mul_pos_left c.pos b.pos.le
  charge X := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr b.pos.ne')
    rw [← b.charge, ← R.Z_iso (objComp ..), c.charge, Complex.ofReal_mul]
    ring
  high _ _ h := b.high_iff.mp (R.high_iso (c.high h) (objComp ..))
  low _ _ h := b.low_iff.mp (R.low_iso (c.low h) (objComp ..))

theorem Shows.inv [IsIso F] (a : F.Shows P Q r) : Shows (inv F) Q P r⁻¹ :=
  shows_of_trans a (by rw [IsIso.inv_hom_id, inv_mul_cancel₀ a.pos.ne']; exact .refl _)


theorem sends_of_show (b : G.Shows Q R s) (c : P.Sends R (F ≫ G).h d) :
    P.Sends Q F.h d where
  ge _ _ h := b.ge_iff.mp ((c.of_iso (hComp ..)).ge h)
  low _ _ h := b.low_iff.mp ((c.of_iso (hComp ..)).low h)

theorem toll_of_show (b : G.Shows Q R s) (c : (F ≫ G).Toll P R d)
    {e : ℝ} (nn : 0 ≤ e) (le : s⁻¹ ≤ Real.exp e) : F.Toll P Q (e + d) where
  sends := (sends_of_show b c.sends).mono (le_add_of_nonneg_left nn)
  mass X := by
    rw [Real.exp_add, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (c.mass X) (Real.exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_right le (R.mass_nonneg _))
    rw [R.mass_iso (objComp ..), b.mass, inv_mul_cancel_left₀ b.pos.ne']

theorem mapBounded_of_show (b : G.Shows Q R s) (c : P.MapBounded R (F ≫ G).h) :
    P.MapBounded Q F.h := by
  obtain ⟨_,t⟩ := exists_toll c
  exact (toll_of_show b t (inv_nonneg.mpr b.pos.le) (by linarith [Real.add_one_le_exp s⁻¹])).bounded

theorem Shows.scale (a : F.Shows P Q r) (hs : 0 < s) (ht : 0 < t) (α : ℝ) :
    F.Shows (P.scale s α) (Q.scale t α) (t * r / s) :=
  shows_of_display (div_pos (mul_pos ht a.pos) hs) (by
    rw [P.scale_scale hs (div_pos (mul_pos ht a.pos) hs)]
    convert a.display.scale ht α using 1
    rw [P.scale_scale a.pos ht]
    congr 1
    · field_simp
    · ring)


end OAI.NumberTheory.Langlands.DG.DMap
