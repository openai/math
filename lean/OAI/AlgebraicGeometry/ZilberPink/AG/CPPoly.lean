module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPProjection
public import OAI.AlgebraicGeometry.ZilberPink.AG.Homogenize
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Projective principal opens and homogeneous fractions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace MvPolynomial Filter

variable {I R : Type} [CommSemiring R] [Algebra R ℂ]
variable {p q : MvPolynomial I R} {d : ℕ} {z : CP I} {v : I → ℂ}

/-- Open D₊ on projective space. -/
def cpD (p : MvPolynomial I R) : Set (CP I) :=
  {z | ∃ v, Rep z v ∧ aeval v p ≠ 0}

/-- Evaluate the ratio, totalized. -/
def cpFrac (p q : MvPolynomial I R) (z : CP I) : ℂ :=
  let v := (exists_rep z).choose
  aeval v p / aeval v q

lemma mem_cpD (hp : p.IsHomogeneous d) (h : Rep z v) :
    z ∈ cpD p ↔ aeval v p ≠ 0 := by
  refine ⟨?_,fun hv => ⟨_,h,hv⟩⟩
  rintro ⟨w,hw,k⟩
  obtain ⟨a,rfl⟩ := h.exists_unit_smul hw
  rw [show a • v = a.val • v from rfl, homog_aeval_smul hp] at k
  exact right_ne_zero_of_mul k

lemma cpFrac_eq (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (h : Rep z v) :
    cpFrac p q z = aeval v p / aeval v q := by
  obtain ⟨a,ha⟩ := h.exists_unit_smul (exists_rep z).choose_spec
  simp only [cpFrac, ← ha]
  rw [show a • v = a.val • v from rfl, homog_aeval_smul hp, homog_aeval_smul hq,
    mul_div_mul_left _ _ (pow_ne_zero d a.ne_zero)]

lemma cpD_mul (hp : p.IsHomogeneous d) (q : MvPolynomial I R) :
    cpD (p*q) = cpD p ∩ cpD q := by
  ext z
  constructor
  · rintro ⟨v,h,k⟩
    rw [map_mul,mul_ne_zero_iff] at k
    exact ⟨⟨_,h,k.1⟩,⟨_,h,k.2⟩⟩
  · rintro ⟨hz,v,h,k⟩
    exact ⟨_,h, by rw [map_mul]; exact mul_ne_zero ((mem_cpD hp h).mp hz) k⟩

lemma cpD_X (i : I) : cpD (MvPolynomial.X (R := R) i) = patch i := by
  ext z
  obtain ⟨v,h⟩ := exists_rep z
  rw [mem_cpD (isHomogeneous_X ..) h,aeval_X, ← rep_inChart h]
  rfl

lemma cpD_image (p : MvPolynomial I R) :
    cpD p = cpProj '' {v | aeval v.val p ≠ 0} := by
  ext z
  constructor
  · rintro ⟨v,h,k⟩
    exact ⟨⟨v,CP.rep_ne_zero h⟩,k,(rep_cpProj _).unique h⟩
  · rintro ⟨v,k,rfl⟩
    exact ⟨_,rep_cpProj v,k⟩

variable [Finite I]

lemma zo_cpD (p : MvPolynomial I R) : ZO (cpD p) := by
  rw [cpD_image]
  exact zIsOpenMap_cpProj _ (Morph.aeval morph_val.apply p).zo_nz

lemma defined_cpD (p : MvPolynomial I qbar) : Defined (cpD p) := by
  rw [cpD_image]
  exact (QMorph.aeval qmorph_val.apply p).defined_nz.image qmorph_cpProj

lemma morphAt_cpFrac (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (hz : z ∈ cpD q) :
    MorphAt (cpFrac p q) z := by
  obtain ⟨i,hi⟩ := exists_inChart z
  have m := morphAt_normVec hi
  exact ((MorphAt.aeval m.apply p).div (MorphAt.aeval m.apply q)
    ((mem_cpD hq hi.rep).mp hz)).congr
    (eventually_of_mem ((zo_inChart i).mem_znhds hi)
      fun _ h => (cpFrac_eq hp hq (InChart.rep h)).symm)

lemma qmorphAt_cpFrac {p q : MvPolynomial I qbar} (hp : p.IsHomogeneous d)
    (hq : q.IsHomogeneous d) (hz : z ∈ cpD q) : QMorphAt (cpFrac p q) z := by
  obtain ⟨i,hi⟩ := exists_inChart z
  have m := qmorphAt_normVec hi
  exact ((QMorphAt.aeval m.apply p).div (QMorphAt.aeval m.apply q)
    ((mem_cpD hq hi.rep).mp hz)).congr
    (eventually_of_mem ((zo_inChart i).mem_qnhds (defined_inChart i) hi)
      fun _ h => (cpFrac_eq hp hq (InChart.rep h)).symm)

end OAI.AlgebraicGeometry.ZilberPink.AG
