module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.RationalSpecialization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Rational specialization of matrices
-/

open PowerSeries Matrix
open scoped Polynomial

variable {K L : Type} [Field K] [Field L] {Y : Type*} {n : Type}

def MatrixSpecialization (σ : K →+* L) (z : Y → L)
    (A : Matrix n n K⟦X⟧) (B : Y → Matrix n n L) : Prop :=
  ∀ i j, RationalSpecialization σ z (A i j) (fun y => B y i j)

namespace MatrixSpecialization

variable {σ : K →+* L} {z : Y → L}
variable {A D : Matrix n n K⟦X⟧} {B E : Y → Matrix n n L}

lemma ini (h : MatrixSpecialization σ z A B) {y} (hy : z y = 0) :
    (A.map constantCoeff).map σ = B y :=
  ext fun i j => (h i j).initial hy

lemma ini_eq (h : MatrixSpecialization σ z A B) {y} (hy : z y = 0)
    {a : Matrix n n K} (e : a.map σ = B y) :
    A.map constantCoeff = (a : Matrix n n K) :=
  Matrix.map_injective σ.injective ((h.ini hy).trans e.symm)

lemma const (a : Matrix n n K) :
    MatrixSpecialization σ z (a.map C) (fun _ => a.map σ) := fun _ _ => .constant _

lemma pull (h : MatrixSpecialization σ z A B) {Z : Type*} (e : Z → Y) :
    MatrixSpecialization σ (z ∘ e) A (B ∘ e) :=
  fun i j => (h i j).pull e

lemma pull' (h : MatrixSpecialization σ z A B) {Z : Type*} (e : Z → Y) {w : Z → L}
    (hw : z ∘ e = w) : MatrixSpecialization σ w A (B ∘ e) := hw ▸ h.pull e

lemma eq (h : MatrixSpecialization σ z A B) (k : MatrixSpecialization σ z D E)
    (hz : (Set.range z).Infinite) (e : ∀ y, B y = E y) :
    A = D :=
  Matrix.ext fun i j => (h i j).eq (k i j) hz (fun y => congrFun (congrFun (e y) i) j)

lemma resize {a : K} (h : MatrixSpecialization σ (fun y => σ a * z y) A B) :
    MatrixSpecialization σ z (A.map (rescale a)) B :=
  fun i j => (h i j).rescale

lemma smul (h : MatrixSpecialization σ z A B) {f b} (k : RationalSpecialization σ z f b) :
    MatrixSpecialization σ z (f • A) (fun y => b y • B y) :=
  fun i j => k.mul (h i j)

lemma add (h : MatrixSpecialization σ z A B) (k : MatrixSpecialization σ z D E) :
    MatrixSpecialization σ z (A+D) (fun y => B y + E y) :=
  fun i j => (h i j).add (k i j)

lemma mul [Fintype n] (h : MatrixSpecialization σ z A B) (k : MatrixSpecialization σ z D E) :
    MatrixSpecialization σ z (A*D) (fun y => B y * E y) := by
  intro i j
  exact RationalSpecialization.sum (fun l => (h i l).mul (k l j)) _

private def ring (σ : K →+* L) (z : Y → L) : Subring (K⟦X⟧ × (Y → L)) where
  carrier := {x | RationalSpecialization σ z x.1 x.2}
  zero_mem' := RationalSpecialization.zero
  one_mem' := RationalSpecialization.one
  neg_mem' := RationalSpecialization.neg
  add_mem' := RationalSpecialization.add
  mul_mem' := RationalSpecialization.mul

variable [Fintype n] [DecidableEq n]

lemma inv (h : MatrixSpecialization σ z A B) (ha : IsUnit A) (hb : ∀ y, IsUnit (B y)) :
    MatrixSpecialization σ z A⁻¹ (fun y => (B y)⁻¹) := by
  let R := ring σ z
  let m : Matrix n n R := .of fun i j => ⟨(_, _), h i j⟩
  let l := (RingHom.fst _ _).comp R.subtype
  let r (y) := (Pi.evalRingHom (fun _ : Y => L) y).comp ((RingHom.snd _ _).comp R.subtype)
  have t (a : R) : RationalSpecialization σ z (l a) (fun y => r y a) := a.2
  have d : RationalSpecialization σ z A.det (fun y => (B y).det) := by
    convert t m.det using 1
    · exact (l.map_det m).symm
    · exact funext fun y => ((r y).map_det m).symm
  have u : MatrixSpecialization σ z A.adjugate (fun y => (B y).adjugate) := by
    intro i j
    convert t (m.adjugate i j) using 1
    · exact congrFun (congrFun (l.map_adjugate m).symm i) j
    · exact funext fun y => congrFun (congrFun ((r y).map_adjugate m).symm i) j
  simp_rw [Matrix.inv_def]
  exact u.smul (d.of_inverse (Ring.mul_inverse_cancel _ (A.isUnit_iff_isUnit_det.mp ha))
    (fun y => Ring.mul_inverse_cancel _ ((B y).isUnit_iff_isUnit_det.mp (hb y))))
