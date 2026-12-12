module

public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
public import OAI.AlgebraicGeometry.ZilberPink.AG.Matrix

/-!
# Matrices and local morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open Matrix Set Filter

variable {m n k : Type}

private lemma qadj [Fintype n] [DecidableEq n] :
    QMorph (fun A : Matrix n n ℂ => A.adjugate) := by
  refine qmorph_matrix_iff.mpr fun i j => ?_
  simp only [adjugate_apply]
  refine (qmorph_matrix_iff.mpr fun a b => ?_).det
  by_cases h : a = j
  · subst a
    simp only [updateRow_self, Pi.single_apply]
    split_ifs
    · exact QMorph.one
    · exact QMorph.zero
  · simpa only [updateRow_ne h] using qmorph_matrix_apply a b

variable [Finite m] [Finite n] [Finite k]
variable {X : Type} [Var X] {x : X} {A : X → Matrix m n ℂ}

lemma morphAt_matrix_iff : MorphAt A x ↔ ∀ i j, MorphAt (fun y => A y i j) x :=
  morphAt_pi_iff.trans (forall_congr' fun _ => morphAt_pi_iff)

namespace MorphAt

lemma entry (h : MorphAt A x) : ∀ i j, MorphAt (fun y => A y i j) x :=
  morphAt_matrix_iff.mp h

lemma col (h : MorphAt A x) (j) : MorphAt (fun y => (A y).col j) x :=
  pi (fun _ => h.entry _ _)

variable [Fintype n]

lemma matrix_mul {B : X → Matrix n k ℂ} (ha : MorphAt A x) (hb : MorphAt B x) :
    MorphAt (fun y => A y * B y) x :=
  morphAt_matrix_iff.mpr fun i j =>
    finset_sum _ (fun l _ => (ha.entry i l).mul (hb.entry l j))

lemma matrix_mulVec {v : X → n → ℂ} (ha : MorphAt A x) (hv : MorphAt v x) :
    MorphAt (fun y => A y *ᵥ v y) x :=
  pi fun i => finset_sum _ (fun j _ => (ha.entry i j).mul (hv.apply j))

variable [DecidableEq n] {B : X → Matrix n n ℂ}

lemma det (h : MorphAt B x) : MorphAt (fun y => (B y).det) x :=
  (Morph.id.det.morphAt _).comp h

lemma ev_unit (h : MorphAt B x) (hu : IsUnit (B x)) :
    ∀ᶠ y in znhds x, IsUnit (B y) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  exact h.det.tendsto.eventually (zc_singleton.compl.mem_znhds hu)

lemma matrix_inv (h : MorphAt B x) (hu : IsUnit (B x)) :
    MorphAt (fun y => (B y)⁻¹) x := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  have a := (qadj.morph.morphAt _).comp h
  exact morphAt_matrix_iff.mpr fun i j => (h.det.inv hu).mul (a.entry i j)

end MorphAt

variable [QForm X]

lemma qmorphAt_matrix_iff : QMorphAt A x ↔ ∀ i j, QMorphAt (fun y => A y i j) x :=
  qmorphAt_pi_iff.trans (forall_congr' fun _ => qmorphAt_pi_iff)

namespace QMorphAt

lemma entry (h : QMorphAt A x) : ∀ i j, QMorphAt (fun y => A y i j) x :=
  qmorphAt_matrix_iff.mp h

lemma col (h : QMorphAt A x) (j) : QMorphAt (fun y => (A y).col j) x :=
  pi (fun _ => h.entry _ _)

variable [Fintype n]

lemma matrix_mul {B : X → Matrix n k ℂ} (ha : QMorphAt A x) (hb : QMorphAt B x) :
    QMorphAt (fun y => A y * B y) x :=
  qmorphAt_matrix_iff.mpr fun i j =>
    finset_sum _ (fun l _ => (ha.entry i l).mul (hb.entry l j))

lemma matrix_mulVec {v : X → n → ℂ} (ha : QMorphAt A x) (hv : QMorphAt v x) :
    QMorphAt (fun y => A y *ᵥ v y) x :=
  pi fun i => finset_sum _ (fun j _ => (ha.entry i j).mul (hv.apply j))

variable [DecidableEq n] {B : X → Matrix n n ℂ}

lemma det (h : QMorphAt B x) : QMorphAt (fun y => (B y).det) x :=
  (QMorph.id.det.qmorphAt _).comp h

lemma ev_unit (h : QMorphAt B x) (hu : IsUnit (B x)) :
    ∀ᶠ y in qnhds x, IsUnit (B y) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  have d : Defined ({0} : Set ℂ) :=
    defined_singleton.mpr (fun σ => by rw [qconj_complex,map_zero])
  exact h.det.tendsto.eventually (zc_singleton.compl.mem_qnhds d.compl hu)

lemma matrix_inv (h : QMorphAt B x) (hu : IsUnit (B x)) :
    QMorphAt (fun y => (B y)⁻¹) x := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  have a := (qadj.qmorphAt _).comp h
  exact qmorphAt_matrix_iff.mpr fun i j => (h.det.inv hu).mul (a.entry i j)

end QMorphAt

end OAI.AlgebraicGeometry.ZilberPink.AG
