module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.LayerAdjustment
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift

/-!
# Simultaneous change via solar charges

A coprime patch preserves bounded slopes. Change in degree and flag cost is
given by solar charges, even with infinite values in our conventions.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Place

variable {R : Arith} {ι : Type*}

theorem Bundle.BoundedSlopes.of_near_form {v : R.Place} {A : R.Bundle}
    {L : Form A.gen} (hA : A.BoundedSlopes) (h : v.Near A.form L) :
    L.rep.BoundedSlopes := by
  obtain ⟨a,b,g⟩ := hA
  obtain ⟨i,j,p,q⟩ := h
  rw [A.shift_form] at p q
  refine ⟨a + v.weight*i, b + v.weight*j, ⟨fun X => ?_, fun X => ?_⟩⟩
  · change L.d X ≤ ↑(L.deg - _ * (A.rank - _))
    refine (Form.d_le_add p X).trans ?_
    rw [Bundle.d_form, Bundle.d_shift, Bundle.deg_form, Bundle.deg_shift]
    refine (add_le_add (add_le_add (g.lower X) le_rfl) le_rfl).trans ?_
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · refine (Form.d_mono q X).trans ?_
    rw [Bundle.d_form, Bundle.d_shift]
    refine (add_le_add (g.upper X) le_rfl).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

theorem Bundle.BoundedSlopes.patch_form {A : R.Bundle} (hA : A.BoundedSlopes)
    (p : ι → R.Place) (x : ∀ i, (p i).Lat A) (S : Finset ι) :
    (A.patch p x S).rep.BoundedSlopes := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Bundle.patch_empty]
    obtain ⟨a,b,g⟩ := hA
    refine ⟨a,b,⟨fun X => ?_, fun X => ?_⟩⟩
    · change A.form.d X ≤ ↑(A.form.deg - a * (A.rank - _))
      rw [Bundle.d_form, Bundle.deg_form]
      exact g.lower X
    · change A.form.d X ≤ _
      rw [Bundle.d_form]
      exact g.upper X
  | @insert i S _ ih =>
    apply ih.of_near_form (v := p i)
    rw [Form.form_rep]
    exact A.patch_edges p x S i

variable [LMS.CompletionTheory.{0}]

theorem Specialization.byLayer_J [LengthComplete R.G]
    {v : R.Place} (s : Specialization v) [s.Good]
    (A : Row R.B) (x : v.Lat A.bdl) (F : Score2 A.bdl.Cut) :
    F.ByLayer (fun u => (s.prismSystem A).J (.ind u) ⟨x.pt⟩)
      ((s.prismSystem A).J F ⟨x.pt⟩) := by
  have := BTMetric.rankCC (v.Total A)
  obtain ⟨t,l,r⟩ := x.isScalarBound_pt
  have ht : -t ≤ t := by simpa [rk_shift] using rk_mono (l.trans r)
  have e (u) := (s.prismSystem A).J_ind (z := ⟨x.pt⟩) ht l r u
  simp_rw [e]
  exact ((s.prismSystem A).hasRay F.l2).by_layer F.l2.l1 ht l r

namespace Bundle

variable {p : ι → R.Place} (s : ∀ i, Specialization (p i))
  [∀ i, (s i).Good] (A : Row R.B) (x : ∀ i, (p i).Lat A.bdl)
  {S : Finset ι} (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))

include hc

theorem d_patch_J [LengthComplete R.G] (U : A.bdl.Cut) :
    (A.bdl.patch p x S).d U =
      A.bdl.d U + ↑(∑ i ∈ S, (p i).weight *
        ((s i).prismSystem A).J (.ind U) ⟨(x i).pt⟩) := by
  rw [← Bundle.d_form]
  apply d_patch _ _ hc U
  intro i _
  rw [Bundle.d_form]
  exact (s i).d_J_lat A (x i) U

variable [Coherent R]

theorem lovasz_patch_J (F : Score2 A.bdl.Cut) :
    (A.bdl.patch p x S).rep.degree.lovasz F = A.bdl.degree.lovasz F +
      ↑(∑ i ∈ S, (p i).weight * ((s i).prismSystem A).J F ⟨(x i).pt⟩) := by
  let g (i) (U) := (p i).weight * ((s i).prismSystem A).J (.ind U) ⟨(x i).pt⟩
  let E : Degree A.bdl.Cut := (A.bdl.patch p x S).rep.degree
  change E.lovasz F.toScore = _
  apply Score.ByLayer.lovasz (g := fun U => ∑ i ∈ S, g i U)
  · apply Score.ByLayer.sum
    intro i _
    exact ((s i).byLayer_J A (x i) F).mul _
  intro U
  exact d_patch_J s A x hc U

theorem cost_patch_solar [LMS.JTheory.{0}] (y : R.generic A) :
    (↑(A.dim⁻¹) : EReal) * (A.bdl.patch p x S).rep.degree.cost (A.toScore y) =
      R.rowCost y - ↑(∑ i ∈ S, (p i).weight * (s i).solar.J y (x i).pt) := by
  rw [rowCost, Degree.cost, lovasz_patch_J s A x hc]
  simp_rw [Specialization.prismSystem_J]

  have h : (0 : EReal) ≤ ↑(A.dim⁻¹) := by simpa using inv_nonneg.mpr A.dim_pos.le
  rw [EReal.neg_add (.inr (by simp)) (.inr (by simp)),
    EReal.mul_sub_of_nonneg_of_ne_top h (by simp),
    Degree.cost, ← EReal.coe_mul, Finset.mul_sum]
  have hmul (a b : ℝ) : A.dim⁻¹ * (a * (A.dim * b)) = a * b := by
    rw [mul_left_comm, inv_mul_cancel_left₀ A.dim_ne_zero]
  simp_rw [hmul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
