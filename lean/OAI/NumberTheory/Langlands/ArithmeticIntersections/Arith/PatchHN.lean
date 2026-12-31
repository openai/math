module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Patching by a split flag

At finitely many coprime places modify by the specialization of the
same split flag. This gives a bounded modification; the new HN flag is a cone sum.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Geometry.Langlands

open Place LMS

variable {R : Arith} {I : Type*} [Fintype I]

private theorem form_deg [Coherent R] (A : R.Bundle) :
    A.form.rep.degree = A.degree := by
  ext x
  exact A.d_form x

private theorem bip_hn [Coherent R] {P Q : R.G} (L : Form P) (M : Form Q) :
    (L.bip M).rep.degree.hn = L.rep.degree.hn.prod M.rep.degree.hn := by
  have h := L.rep.bip_form M.rep
  rw [Form.form_rep, Form.form_rep] at h
  rw [h, form_deg]
  exact L.rep.hn_bip _

variable (v : I → R.Place) (hc : Pairwise fun i j => (v i).Coprime (v j))

include hc

private theorem scalar_degree [Coherent R] (A : R.Bundle) (t : ℝ) :
    (A.patch v (fun i => (v i).scalarLat A t) Finset.univ).rep.degree =
    A.degree + Degree.flat ((∑ i, (v i).weight) * t) := by
  ext x
  rw [Degree.add_apply, Degree.flat_apply, Bundle.degree_apply, Bundle.degree_apply]
  refine (A.d_patch _ (hc.set_pairwise _) x
    (fun i => (v i).weight * t * rk x) (fun i _ => ?_)).trans ?_
  · rw [form_scalarLat, Bundle.shift_form, Bundle.d_form, Bundle.d_form, Bundle.d_shift,
        mul_comm (R.rank _)]
    rfl
  · rw [← Finset.sum_mul, ← Finset.sum_mul, Bundle.d_form]

private theorem act_hn [Coherent R] {A B : Row R.B} (e : A.Iso B)
    (x : ∀ i, (v i).Lat A.bdl) :
    let y := (fun i => Lat.act (B := B.obj) e.toIsoA (x i))
    (B.bdl.patch v y Finset.univ).rep.degree.hn =
      e.bdlGen.score (A.bdl.patch v x Finset.univ).rep.degree.hn := by
  intro y
  let L := A.bdl.patch v x Finset.univ
  let M := B.bdl.patch v y Finset.univ
  have a : L.Integral M e.bdlGen.hom := by
    refine A.bdl.patch_integral (hc.set_pairwise _) _
      (A.bdl.integral_map B.bdl e.hom) ?_
    intro i _
    rw [Lat.form_act]
    exact (x i).form.integral_reframe_hom _
  have b : M.Integral L e.bdlGen.inv := by
    refine B.bdl.patch_integral (hc.set_pairwise _) _
      (B.bdl.integral_map A.bdl e.inv) ?_
    intro i _
    rw [Lat.form_act]
    exact (x i).form.integral_reframe_inv _
  ext t : 2
  rw [IsoA.ge_score]
  refine le_antisymm ?_ (Bundle.Integral.hn a t)
  have h := (Mor.push_mono e.bdlGen.hom) (Bundle.Integral.hn b t)
  rw [← Mor.seq_push] at h
  simp at h
  exact h

omit hc in
private theorem coneAdd_scalar {C : Ac} [Tensor C] [Rows C]
    (S : LMS C) [S.Cone] {A} (x : S A) (t : ℝ) :
    coneAdd x (shift 0 t) = shift x t := by
  symm
  apply eq_coneAdd <;>
    simp only [pairing_shift, pairing_shift_right, rk_shift, rk_zero, mass,
      pairing_zero] <;> linarith


variable [CompletionTheory.{0}] [Compatible R] [BsClosed R]
  (τ : ∀ i, Specialization (v i)) [∀ i, (τ i).Good]

private def Goal (A : Row R.Bs) (y : R.generic A.asB) : Prop :=
  ∃ x : ∀ i, (v i).Lat A.asB.bdl, (∀ i, (x i).pt = (τ i).solar y) ∧
    (A.asB.bdl.patch v x Finset.univ).rep.degree.hn =
      (A.asB.toScore (coneAdd (R.hnFlag A) (dilate (∑ i, (v i).weight) y))).toScore

private theorem Goal.scalar (A : Row R.Bs) (t : ℝ) : Goal v τ A (shift 0 t) := by
  refine ⟨fun i => (v i).scalarLat _ t, ?_, ?_⟩
  · intro i
    rw [Lat.pt_scalarLat, (τ i).solar.map_shift]
    rw [show (τ i).solar (0 : R.generic A.asB) = 0 from (τ i).app_zero]
  · rw [dilate_shift _ (Finset.sum_nonneg fun i _ => (v i).weight_pos.le),
      dilate_zero, coneAdd_scalar, scalar_degree v hc, Degree.hn_add_flat, Row.toScore_shift,
      Score2.toScore_addConst, toScore_hnFlag]

private theorem Goal.act {A B : Row R.Bs} (e : A.Iso B) {y}
    (hy : Goal v τ A y) : Goal v τ B ((R.generic.pull R.bs.inclR).act e y) := by
  obtain ⟨x, hx, he⟩ := hy
  let i : A.asB.Iso B.asB := R.bs.inclR.rowIso e
  unfold Goal
  rw [pull_act]
  refine ⟨fun j => Lat.act (B := B.asB.obj) i.toIsoA (x j), ?_, ?_⟩
  · intro j
    rw [← Lat.act_pt _ i, hx, (τ j).solar.map_act]
  · have hk : R.hnFlag B = R.generic.act i (R.hnFlag A) := (R.hnSection.act e).symm
    rw [hk, coneAdd, ← R.generic.act_dilate, ← R.generic.act_interp,
      ← R.generic.act_dilate, Row.toScore_act, act_hn v hc i, he]
    rfl

private theorem Goal.sum {A B : Row R.Bs} (s : A.Same B) {y z}
    (hy : Goal v τ A y) (hz : Goal v τ B z) :
    Goal v τ s.sum ((R.generic.pull R.bs.inclR).sum s y z) := by
  obtain ⟨x, hx, he⟩ := hy
  obtain ⟨u, hu, hf⟩ := hz
  let t : A.asB.Same B.asB := R.bs.inclR.same s
  have hk : R.hnFlag s.sum = R.generic.sum t (R.hnFlag A) (R.hnFlag B) := by
    have h := R.hnSection.sum s
    rw [pull_sum, FullSub.inclR_sumIso, act_refl] at h
    exact h
  rw [pull_sum, FullSub.inclR_sumIso, act_refl]
  refine ⟨fun i => (x i).bip (u i), ?_, ?_⟩
  · intro i
    rw [← Lat.sum_pt _ _ t, hx, hu, (τ i).solar.map_sum]
  · rw [hk, coneAdd, ← R.generic.sum_dilate, ← R.generic.sum_interp,
      ← R.generic.sum_dilate]
    erw [Row.toScore_sum t, A.asB.bdl.patch_bip (hc.set_pairwise _) B.asB.bdl x u,
      bip_hn, he, hf]
    rfl

public theorem patch_hn {A} {y : R.generic.pull R.bs.inclR A}
    (h : (R.generic.pull R.bs.inclR).Split y) :
    ∃ x : ∀ i, (v i).Lat A.asB.bdl, (∀ i, (x i).pt = (τ i).solar y) ∧
      (A.asB.bdl.patch v x Finset.univ).rep.degree.hn =
        (A.asB.toScore (coneAdd (R.hnFlag A) (dilate (∑ i, (v i).weight) y))).toScore := by
  suffices H : ∀ t, Goal v τ A (shift y t) from (shift_zero y ▸ H 0 : Goal v τ A y)
  induction h with
  | zero _ => exact Goal.scalar v hc τ _
  | shift _ _ ih =>
    intro t
    rw [shift_shift]
    exact ih _
  | act _ e ih =>
    intro t
    rw [← act_shift]
    exact Goal.act v hc τ e (ih _)
  | sum _ _ s ih ik =>
    intro t
    rw [← sum_shift]
    exact Goal.sum v hc τ s (ih _) (ik _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
