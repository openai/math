module

public import OAI.NumberTheory.BSD.C04.Wall.Marker
import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.C04.Herm.RankOne

/-!
# Cover from pencil exactness for determinant lengths

For use in the elliptic action construction.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

variable {ι R : Type*} [Finite ι]
variable [Field R] [StarRing R] [TrivialStar R] [LinearOrder R] [StarOrderedRing R]

public theorem Herm.PD.delta_grid {A : Herm ι R} (h : A.PD)
    {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : ι → R) :
    (A + s • outer v).delta + (A + t • outer v).delta =
      A.delta + (A + s • outer v + t • outer v).delta := by
  have pd (r : R) (hr : 0 ≤ r) := h.add_nonneg (smul_nonneg hr (outer_nonneg v))
  rw [add_assoc, ← add_smul, h.delta, (pd s hs).delta, (pd t ht).delta,
    (pd _ (_root_.add_nonneg hs ht)).delta, Herm.det_add_outer h.isUnit_det,
    Herm.det_add_outer h.isUnit_det, Herm.det_add_outer h.isUnit_det]
  ring

variable [Algebra R ℝ] {C : Stage} [C.Strict] {X : Herm ι R → C.Obj} {c : ℝ}

public theorem GOp.Lex.cover_delta {a b : GOp X X}
    (h : a.Lex b)
    (vol : ∀ A, (X A).vol = c * algebraMap R ℝ A.delta)
    {v : ι → R} {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a.deg = s • Herm.outer v)
    (hb : b.deg = t • Herm.outer v)
    {A} (pd : (A - a.deg - b.deg).PD) :
    a.Cover b A := by
  obtain ⟨U, hu⟩ : ∃ U, U + a.deg + b.deg = A :=
    ⟨A - b.deg - a.deg, by rw [sub_add_cancel, sub_add_cancel]⟩
  subst A
  rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right] at pd
  rw [h.cover_iff rfl rfl rfl, vol, vol, vol, vol, ← mul_add, ← mul_add, ← map_add, ← map_add,
    ha, hb, pd.delta_grid hs ht]

public theorem WallAct.cover_of_lex
    (D : WallAct WallPos.weight X)
    (vol : ∀ A, (X A).vol = c * algebraMap R ℝ A.delta)
    (lex : ∀ ⦃a b : Wall ι⦄, a.Alt b → ∀ s t : Thick R, 0 < s.val → 0 < t.val →
      (D.single a s).Lex (D.single b t)) :
    D.Cover := by
  intro a b h A s t pd
  rcases eq_or_lt_of_le s.property with hs|hs
  · rw [show s = 0 from Subtype.ext hs.symm, single_zero, GOp.Cover,
      GOp.epi_iff.mp GOp.iso_one.2, top_sup_eq]
  rcases eq_or_lt_of_le t.property with ht|ht
  · rw [show t = 0 from Subtype.ext ht.symm, single_zero, GOp.Cover,
      GOp.epi_iff.mp GOp.iso_one.2, sup_top_eq]
  apply (lex h s t hs ht).cover_delta vol (v := a.col.vec R) hs.le ht.le
  · rw [deg_single, WallPos.weight_single, ← a.sq_col R, Col.sq_eq]
  · rw [deg_single, WallPos.weight_single, ← h.sq R, ← a.sq_col R, Col.sq_eq]
  · rwa [deg_single, deg_single, WallPos.weight_single, WallPos.weight_single,
      ← h.sq R, sub_sub, ← add_smul]

public theorem MarkerAct.cover_of_lex
    {κ : Type} [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ Herm ι R}
    (m : MarkerAct M inc X)
    (vol : ∀ A, (X A).vol = c * algebraMap R ℝ A.delta)
    (rank : ∀ ⦃H : Herm κ ℚ⦄, H.RankOne → ∃ (s : R) (v : ι → R), 0 ≤ s ∧ inc H = s • Herm.outer v)
    (lex : ∀ ⦃a b : M.Lbl κ⦄, a.Pencil b → (m a).Lex (m b)) :
    m.Cover := by
  intro a b h A pd
  obtain ⟨s, v, hs, hv⟩ := rank h.2
  apply (lex h).cover_delta vol (v := v) hs hs
  · rw [m.deg, hv]
  · rw [m.deg, ← h.1.1, hv]
  · rwa [m.deg, m.deg]

end OAI.NumberTheory.BSD
