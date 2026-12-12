module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Transvection induction over a local ring

A determinant-one matrix over a local ring reduces to the identity by row
transvections. The determinant expansion supplies a unit pivot in any column
that remains to be reduced.
-/

public section
namespace OAI.LinearAlgebra

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

private structure UnreducedColumns (s : Finset I) (g : Matrix I I R) : Prop where
  det : g.det = 1
  eq : ∀ b ∉ s, ∀ a, g a b = (1 : Matrix I I R) a b

variable {s : Finset I} {g : Matrix I I R}

private lemma UnreducedColumns.transvection_mul (hg : UnreducedColumns s g) {a b : I} (ne : a ≠ b)
    (hb : b ∈ s) (x : R) : UnreducedColumns s (transvection a b x * g) where
  det := by rw [det_mul, det_transvection_of_ne _ _ ne, hg.det, one_mul]
  eq d hd c := by
    by_cases e : c = a
    · subst c
      rw [transvection_mul_apply_same, hg.eq d hd, hg.eq d hd,
        one_apply_ne (show b ≠ d from ne_of_mem_of_not_mem hb hd), mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hg.eq d hd]

private lemma UnreducedColumns.exists_unit_entry [IsLocalRing R] (hg : UnreducedColumns s g) {b : I} (hb : b ∈ s) :
    ∃ i ∈ s, IsUnit (g i b) := by
  have hu : IsUnit g.det := hg.det.symm ▸ isUnit_one
  rw [det_apply'] at hu
  obtain ⟨σ, _, hσ⟩ := IsLocalRing.exists_of_isUnit_sum hu
  have all (i) : IsUnit (g (σ i) i) :=
    isUnit_iff_dvd_one.mpr <|
    (Finset.dvd_prod_of_mem (fun j => g (σ j) j) (Finset.mem_univ i)).trans
      (isUnit_iff_dvd_one.mp (isUnit_of_mul_isUnit_right hσ))
  refine ⟨σ b, ?_, all _⟩
  by_contra h
  apply (all (σ b)).ne_zero
  rw [hg.eq _ h,
    one_apply_ne (σ.injective.ne (Ne.symm (ne_of_mem_of_not_mem hb h)))]

private def TransvectionReduction (P : Matrix I I R → Prop) : Prop :=
  ∀ {a b : I}, a ≠ b → ∀ (x : R) {g}, P (transvection a b x * g) → P g

variable {P : Matrix I I R → Prop}

/-- Eliminate off-diagonal entries of current column. -/
private lemma reduce_offDiagonal (step : TransvectionReduction P) (b : I)
    (ih : ∀ g, UnreducedColumns s g → P g)
    (r : Finset I) (hr : b ∉ r) (hg : UnreducedColumns (insert b s) g)
    (hs : ∀ a ∉ r, g a b = (1 : Matrix I I R) a b) :
    P g := by
  induction r using Finset.induction_on generalizing g with
  | empty =>
    apply ih g
    refine ⟨hg.det, fun c hc a => ?_⟩
    by_cases e : c = b
    · subst c; exact hs a (by simp)
    · exact hg.eq c (by simp [e, hc]) a
  | @insert a r _ ihr =>
    have ne : a ≠ b := ne_of_mem_of_not_mem (Finset.mem_insert_self ..) hr
    apply step ne (-(g a b))
    apply ihr (fun h => hr (Finset.mem_insert_of_mem h))
      (hg.transvection_mul ne (Finset.mem_insert_self ..) _)
    intro c hc
    by_cases e : c = a
    · subst c; simp [transvection_mul_apply_same, hs b hr, one_apply_ne ne]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hs c (by simp [e, hc])]

variable [IsLocalRing R]

private lemma reduce_columns (one : P 1) (step : TransvectionReduction P) :
    ∀ g, UnreducedColumns s g → P g := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = 1 := Matrix.ext fun a b => hg.eq b (by simp) a
    exact this.symm ▸ one
  | @insert b s hb ih =>
    intro g hg
    -- Goal g_bb = 1.
    have good {G} (hG : UnreducedColumns (insert b s) G) (h : G b b = 1) : P G := by
      apply reduce_offDiagonal step b ih (Finset.univ.erase b) (by simp) hG
      simpa
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · -- Last column.
      apply good hg
      have e := det_updateCol_sum (1 : Matrix I I R) b (fun a => g a b)
      simp [one_apply] at e
      rw [← e, ← hg.det]
      congr 1
      ext x y
      by_cases h : y = b
      · simp [h]
      · rw [hg.eq y (by simp [h])]
        simp [h]
    · -- One row operation suffices given off-diagonal pivot.
      have aux {G} (hG : UnreducedColumns (insert b s) G) {i} (hi : i ∈ insert b s)
          (ne : b ≠ i) (hp : IsUnit (G i b)) : P G := by
        obtain ⟨r, hr⟩ := isUnit_iff_exists_inv'.mp hp
        apply step ne ((1 - G b b) * r)
        apply good (hG.transvection_mul ne hi _)
        rw [transvection_mul_apply_same, _root_.mul_assoc, hr, mul_one, add_sub_cancel]
      obtain ⟨i, hi, hp⟩ := hg.exists_unit_entry (Finset.mem_insert_self ..)
      rcases eq_or_ne b i with h | ne
      · -- Can first make such a pivot.
        subst i
        obtain ⟨r, hr⟩ := isUnit_iff_exists_inv'.mp hp
        have ne := ne_of_mem_of_not_mem ha hb
        apply step ne ((1 - g a b) * r)
        apply aux (hg.transvection_mul ne hi _) (Finset.mem_insert_of_mem ha) ne.symm
        rw [transvection_mul_apply_same, _root_.mul_assoc, hr, mul_one, add_sub_cancel]
        exact isUnit_one
      · exact aux hg hi ne hp

/-- If a predicate holds on elementary matrices and is closed under
multiplication, it holds on all matrices with determinant one. -/
theorem det_one_induction_on_transvections (P : Matrix I I R → Prop)
    (one : P 1)
    (trans : ∀ {a b}, a ≠ b → ∀ x, P (transvection a b x))
    (mul : ∀ {A B}, P A → P B → P (A * B))
    (g : Matrix I I R) (hg : g.det = 1) :
    P g := by
  apply reduce_columns one _ g (s := Finset.univ) ⟨hg, by simp⟩
  intro a b ne x G h
  have := mul (trans ne (-x)) h
  rwa [← Matrix.mul_assoc, transvection_mul_transvection_same _ _ ne,
    neg_add_cancel, transvection_zero, Matrix.one_mul] at this

end OAI.LinearAlgebra
