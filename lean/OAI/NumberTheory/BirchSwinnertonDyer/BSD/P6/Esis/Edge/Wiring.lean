module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Token
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Determinants and averaging for the edge configuration

Every maximal minor of the incidence matrix is 1 with the
Laplace sign. Even after changing vertices by a signed permutation
they remain equal, up to that sign, and unimodular.

This is used both for evaluating a determinant of differentials
and to change variables in the averaging integrals: any t edges
give measure-preserving coordinates (here we only need nonzero
determinant in principle). We also show almost all positions are bright.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open Matrix

private instance : SecondCountableTopology Tor := inferInstance
private instance : BorelSpace Tor := inferInstance

variable {t D : ℕ}

section
variable {R : Type*}

/-- Delete row. -/
def prune (A : Matrix (Fin (t+1)) (Fin t) R) (j : Fin (t+1)) :=
  A.submatrix j.succAbove id

/-- Prepend column. -/
def border (c : Fin (t+1) → R) (A : Matrix (Fin (t+1)) (Fin t) R) :
    Matrix (Fin (t+1)) (Fin (t+1)) R :=
  of fun j => Fin.cases (c j) (A j)

variable (c : Fin (t+1) → R) (A : Matrix (Fin (t+1)) (Fin t) R) (j : Fin (t+1))

@[simp] lemma border_zero : border c A j 0 = c j := rfl
@[simp] lemma border_succ (i) : border c A j i.succ = A j i := by simp [border]

lemma border_submatrix :
    (border c A).submatrix j.succAbove Fin.succ = prune A j := by ext; simp [prune]

lemma det_border [CommRing R] :
    (border c A).det = ∑ i : Fin (t+1), (-1) ^ (i : ℕ) * c i * (prune A i).det := by
  rw [det_succ_column_zero]
  simp [border_submatrix]

end

lemma det_prune_zero :
    (prune (arc t) 0).det = 1 := by
  rw [_root_.Matrix.det_of_isUpperTriangular]
  · simp [prune, arc_apply, Fin.ext_iff]
  · intro i j h
    simp [prune, arc_apply, Fin.ext_iff]
    change j.val < i.val at h
    split_ifs <;> omega

lemma det_prune (j : Fin (t+1)) :
    (prune (arc t) j).det = (-1) ^ (j : ℕ) := by
  unfold prune
  rw [submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det _ _ j 0]
  · change _ • (prune (arc t) 0).det = _
    simp [det_prune_zero, Units.smul_def, Int.coe_negOnePow_natCast]
  · ext; simp [sum_arc]

lemma unit_prune (j : Fin (t+1)) : IsUnit (prune (arc t) j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_prune]
  exact (isUnit_one.neg).pow _

namespace Swirl

variable (g : Swirl D t)

/-- Incidence after changing vertices by a signed permutation. -/
def incidence := arc t * g.rot.mat

lemma det_incidence (j : Fin (t+1)) :
    (prune g.incidence j).det = (-1) ^ (j : ℕ) * (sign g : ℤ) := by
  change (prune (arc t) j * g.rot.mat).det = _
  rw [det_mul, det_prune, Signed.mat_det]; rfl

lemma unit_incidence (j : Fin (t+1)) : IsUnit (prune g.incidence j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_incidence]
  exact (isUnit_one.neg.pow _).mul (sign g).isUnit

/-- Coefficients of the one-forms. -/
def register (h v : Fin (t+1) → ℂ) : Matrix (Fin (t+1)) (Fin (t+1)) ℂ :=
  border h (of fun j i => v j * (g.incidence j i : ℂ))

lemma register_zero (h v j) : g.register h v j 0 = h j := rfl
lemma register_succ (h v j i) :
    g.register h v j i.succ = v j * (g.incidence j i : ℂ) := by simp [register]

theorem det_register (h v) :
    (g.register h v).det =
      ((sign g : ℤ) : ℂ) * ∑ j, h j * ∏ i : Fin t, v (j.succAbove i) := by
  rw [register, det_border, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)

  change _ * (of (fun i k => v (j.succAbove i) *
    (Int.castRingHom ℂ).mapMatrix (prune g.incidence j) i k)).det = _
  rw [det_mul_column, ← RingHom.map_det, det_incidence]
  have hp : (-1 : ℂ) ^ j.val * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination ((sign g : ℤ) : ℂ) * h j * (∏ i, v (j.succAbove i)) * hp

lemma register_mul (h v : Fin (t+1) → ℂ) (Z : Matrix (Fin (t+1)) (Fin (t+1)) ℂ) (j k) :
    (g.register h v * Z) j k = h j * Z 0 k +
      v j * ∑ i, g.incidence j i * Z i.succ k := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [register_zero, register_succ, mul_assoc, Finset.mul_sum]

end Swirl

section

variable {I J K A : Type*} [Fintype J] [AddCommGroup A]

/-- Action of integer matrices. -/
def route (M : Matrix I J ℤ) : (J → A) →+ (I → A) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]

lemma route_apply (M : Matrix I J ℤ) (x : J → A) (i) :
    route M x i = ∑ j, M i j • x j := rfl

lemma route_mul [Fintype K] (M : Matrix I J ℤ) (N : Matrix J K ℤ) (x : K → A) :
    route (M * N) x = route M (route N x) := by
  ext
  simp only [route_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

@[simp] lemma route_one [DecidableEq J] (x : J → A) :
    route (1 : Matrix J J ℤ) x = x := by
  ext; simp [route_apply, Matrix.one_apply, ite_smul]

lemma route_bijective [DecidableEq J] {M : Matrix J J ℤ} (h : IsUnit M) :
    Function.Bijective (route M (A := A)) := by
  obtain ⟨u,rfl⟩ := h
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨route ↑u⁻¹, fun x => by rw [← route_mul]; simp, fun x => by rw [← route_mul]; simp⟩

lemma route_continuous [TopologicalSpace A] [IsTopologicalAddGroup A]
    (M : Matrix I J ℤ) : Continuous (route M (A := A)) := by
  refine continuous_pi fun i => ?_
  simp only [route_apply]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).const_smul (M i j)

lemma route_signed (s : Signed t) (x : Fin t → A) : route s.mat x = s.on x :=
  funext fun i => (s.on_mat x i).symm

/-- Arbitrary prescribed values at all but one edge. -/
lemma arc_prescribe (j : Fin (t+1)) (y : Fin (t+1) → A) :
    ∃ x, ∀ k ≠ j, route (arc t) x k = y k := by
  obtain ⟨x,hx⟩ := (route_bijective (unit_prune j)).2 (fun i => y (j.succAbove i))
  refine ⟨x, ?_⟩
  intro k
  induction k using Fin.succAboveCases j
  · exact fun h => False.elim (h rfl)
  · rename_i i; exact fun _ => congrFun hx i

end

/-! ### Haar measure -/

open MeasureTheory Function

variable [NeZero D]

local instance : Measure.IsAddHaarMeasure (volume : Measure (Fin t → Tor)) :=
  Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite (G := fun _ : Fin t => Tor)

namespace Token

variable (a : Token D t) (M : Label D) (g : Swirl D t)

/-- The edge coordinates after the affine action. -/
def cord (x : Fin t → Tor) := a.wire M (g.apply M x)

lemma sum_cord (x) :
    ∑ j, a.cord M g x j = -spot M a.R := a.sum_wire M _

lemma cord_zero (x) :
    a.cord M g x = route g.incidence x + a.cord M g 0 := by
  rw [Swirl.incidence, route_mul, route_signed]
  funext j
  simp [cord, wire, Swirl.apply, route_apply, Finset.sum_add_distrib, add_assoc]

lemma cord_add (x y) : a.cord M g (x+y) = a.cord M g x + route g.incidence y := by
  rw [a.cord_zero, a.cord_zero M g x, map_add, add_right_comm]

theorem cord_measure (j : Fin (t+1)) :
    MeasurePreserving (fun x i => a.cord M g x (j.succAbove i)) := by
  let f := route (prune g.incidence j) (A := Tor)
  have hf : MeasurePreserving f :=
    AddMonoidHom.measurePreserving (route_continuous _)
      (route_bijective (g.unit_incidence j)).surjective rfl
  convert! (measurePreserving_add_right volume (fun i => a.cord M g 0 (j.succAbove i))).comp hf using 1
  funext x i
  rw [a.cord_zero]
  rfl

end Token

open scoped Topology in
local instance : (𝓝[≠] (0 : Tor)).NeBot := by
  have : Nontrivial Tor := (mark_injective 2).nontrivial
  constructor
  intro h
  rw [nhdsWithin, Filter.inf_principal_eq_bot, compl_compl] at h
  have hc : IsClopen ({0} : Set Tor) :=
    ⟨isClosed_singleton, isOpen_iff_mem_nhds.mpr (by simpa)⟩
  simpa using hc.eq_univ (Set.singleton_nonempty _)

local instance : NullSingletonClass (volume : Measure Tor) :=
  Measure.IsAddHaarMeasure.nullSingletonClass volume

private lemma ae_route_ne (A : Matrix (Fin t) (Fin t) ℤ) (hA : A ≠ 0)
    (p : Fin t → Tor) : ∀ᵐ x, route A x ≠ p := by
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h; exact hA (Matrix.ext h)
  let f : (Fin t → Tor) →+ Tor := {
    toFun x := route A x i
    map_zero' := by simp
    map_add' _ _ := by simp
  }
  have hc : Continuous f := (continuous_apply i).comp (route_continuous A)
  have hs : Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := DivisibleBy.surjective_smul Tor ℤ hij y
    exact ⟨Pi.single j z, by simp [f, route_apply, Pi.single_apply, smul_ite]⟩
  have hm : MeasurePreserving f := AddMonoidHom.measurePreserving hc hs (by simp)
  have h : ∀ᵐ y, y ≠ p i := by simp [ae_iff]
  filter_upwards [hm.quasiMeasurePreserving.ae h] with x hx
  exact fun e => hx (congrFun e i)

theorem ae_bright (M : Label D) : ∀ᵐ x : Fin t → Tor, Bright M x := by
  unfold Bright
  simp only [ae_all_iff]
  intro g sg
  have hA : 1 - g.rot.mat ≠ 0 := by
    intro e
    have h := g.rot.mat_det
    rw [show g.rot.mat = 1 from (sub_eq_zero.mp e).symm, det_one] at h
    change Signed.sign g.rot = -1 at sg
    simp [sg] at h
  filter_upwards [ae_route_ne _ hA (fun i => spot M (g.shift i))] with x hx
  intro e
  apply hx
  have u : route (1 - g.rot.mat) x = x - g.rot.on x := by
    rw [←route_signed]
    funext i
    simp [route_apply, Matrix.one_apply, ite_smul, sub_smul, Finset.sum_sub_distrib]
  rw [u, sub_eq_iff_eq_add, add_comm]
  exact e.symm

theorem dense_bright (M : Label D) : Dense {x : Fiber t | Bright M (positions x)} :=
  (Measure.dense_of_ae (ae_bright (t := t) M)).preimage isOpenMap_positions

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
