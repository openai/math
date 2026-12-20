module

public import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C03.Lit.ApproxBudget

/-!
# Literal approximation

* Degree-zero static budgets are principal in the asymptotic sense.
* Split a matrix over two comaximal negative shifts.
* Approximate a locally bounded matrix on a region to arbitrary depth.

All targets have entries in a fixed number field, but we need no global
budget on those entries in order to approximate on a region.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit.Space.Mat

variable {Ω F : Amb}
variable {X Y : Space} {d e : Budget Ω}
variable {A : X.Mat Y}

theorem principal_nonneg (d : Budget Ω) (h : 0 ≤ d.degree) :
    ∃ x : ℕ+ → ℂ, (∀ D, x D ≠ 0) ∧ (Mat.scalar unit x).Cost d := by
  obtain ⟨F,hF,i,d,rfl⟩ := d.exists_extend
  rw [Budget.degree_extend] at h
  obtain ⟨C,-,hC⟩ := Budget.approx_scalings h
  choose x mem ne hx using (fun D => (hC _ (K_cast_pos D).le).zero)
  refine ⟨x,ne,⟨F,hF,i,(Over.scalar_unit_iff x).mpr (Eventually.of_forall mem)⟩,?_⟩
  apply Bound.of_bounded_error (C • Budget.rat none : Budget F).wFinite
  refine Eventually.of_forall (fun D w i j => ?_)
  cases i; cases j
  simpa using hx D w

theorem principal (d : Budget Ω) (h : d.degree = 0) :
    ∃ x : ℕ+ → ℂ, (∀ D, x D ≠ 0) ∧ (Mat.scalar unit x).Cost d :=
  principal_nonneg d h.ge

theorem localBound.of_bounded_error {v : AbsoluteValue ℂ ℝ} {r : ℝ} (C : ℝ)
    (h : ∀ᶠ D in dlarge, ∀ i j, v (A D i j) ≤ Real.exp (K D * r + C)) :
    A.localBound v r := by
  intro ε hε
  filter_upwards [h, eventually_le_radius hε (Real.exp C)] with D hD hε i j
  refine (hD i j).trans ?_
  rw [_root_.mul_add, Real.exp_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hε (Real.exp_nonneg _)

private theorem approx_mask_raw [NumberField F] (hA : A.Over F)
    (mask : Budget F) {d : Budget F} (hd : 0 ≤ d.degree) :
    ∃ (C : ℝ) (B : X.Mat Y), B.Over F ∧
      ∀ᶠ D in dlarge, ∀ w : World, ∀ i j,
        w.v (B D i j - if mask w = 0 then 0 else A D i j) ≤
          Real.exp (K D * d w + if w.base = none then C else 0) := by
  obtain ⟨C,-,hC⟩ := Budget.approx_scalings hd
  choose! x mem ne hx using (fun D i j (h : A D i j ∈ F) =>
    hC _ (K_cast_pos D).le _ (.mask mask h))
  refine ⟨C,⟨fun D => Matrix.of (x D)⟩,
    Eventually.mono hA (fun _ hD i j => mem _ _ _ (hD i j)),?_⟩
  filter_upwards [hA] with D hD w i j
  simpa [mul_ite] using hx D i j (hD i j) w

private theorem approx_mask_nf [NumberField F] (hA : A.Over F)
    (mask : Budget F) {d e : Budget F} (hd : 0 ≤ d.degree)
    (hle : d ≤ e)
    (h : ∀ w : World, mask w ≠ 0 → A.localBound w.v (e w)) :
    ∃ B : X.Mat Y, B.Cost e ∧
      ∀ w : World, mask w ≠ 0 → (A-B).localBound w.v (d w) := by
  obtain ⟨C,B,hB,h'⟩ := approx_mask_raw hA mask hd
  have hab (w : World) (hw : mask w ≠ 0) : (A-B).localBound w.v (d w) := by
    rw [← neg_sub]
    apply localBound.neg
    apply localBound.of_bounded_error (if w.base = none then C else 0)
    filter_upwards [h'] with D hD i j
    simpa only [sub_apply,Matrix.sub_apply,ite_eq_right hw] using hD w i j
  refine ⟨B,⟨⟨F,le_rfl,inferInstance,hB⟩,?_⟩,hab⟩
  apply Bound.of_local hB e.onField _ (insert none mask.support)
  · filter_upwards [h'] with D hD w hw i j
    apply le_trans _ (radius_mono (hle w))
    simp only [Finset.mem_insert,not_or] at hw
    simpa [mask.eq_zero_of_notMem_support w hw.2,hw.1,radius] using hD w i j
  · intro w
    by_cases hw : mask w = 0
    · apply localBound.mono _ (hle w)
      apply localBound.of_bounded_error (if w.base = none then C else 0)
      filter_upwards [h'] with D hD i j
      simpa only [ite_eq_left hw,sub_zero,Budget.val_eq_coe] using hD w i j
    · simpa only [sub_sub_cancel] using
        (h w hw).sub ((hab w hw).mono (hle w))

/-- Approximation on a mask. Pay for error `d` globally, target `A` only
on the mask. -/
theorem approx_mask (hA : ∃ F ≤ Ω, NumberField F ∧ A.Over F)
    (mask : Budget Ω) (hd : 0 ≤ d.degree)
    (hle : d ≤ e)
    (h : ∀ w : World, mask w ≠ 0 → A.localBound w.v (e w)) :
    ∃ B : X.Mat Y, B.Cost e ∧
      ∀ w : World, mask w ≠ 0 → (A-B).localBound w.v (d w) := by
  obtain ⟨F,hF,i,hA⟩ := hA
  obtain ⟨E,hE,i',hm⟩ := mask.over_nf
  obtain ⟨L,hL,i'',hd',he'⟩ := d.pair_over_nf e
  obtain ⟨B,hB,h'⟩ := approx_mask_nf (F := F ⊔ E ⊔ L)
    (hA.mono (le_sup_of_le_left le_sup_left))
    (mask.restrict (hm.mono (le_sup_of_le_left le_sup_right)))
    (d := d.restrict (hd'.mono le_sup_right)) (e := e.restrict (he'.mono le_sup_right))
    hd hle h
  exact ⟨B,hB.extend (sup_le (sup_le hF hE) hL),h'⟩

theorem Cost.split_sup (h : A.Cost (d⊔e)) (hd : 0 ≤ (d⊓e).degree) :
    ∃ B : X.Mat Y, B.Cost d ∧ (A-B).Cost e := by
  let mask := (d⊔e)-e
  have off (w : World) : mask w = 0 ↔ d w ≤ e w := by simp [mask,sub_eq_zero]
  have ha (w : World) (hw : mask w ≠ 0) : A.localBound w.v (d w) := by
    have he := lt_of_not_ge (mt (off w).mpr hw)
    simpa only [Budget.sup_apply,sup_eq_left.mpr he.le] using h.localBound w
  obtain ⟨B,hB,hab⟩ := approx_mask h.over_nf mask hd inf_le_left ha
  have coarse := h.sub (hB.mono le_sup_left)
  refine ⟨B,hB,coarse.of_localBound (fun w => ?_)⟩
  by_cases hw : mask w = 0
  · simpa only [Budget.sup_apply,sup_eq_right.mpr ((off w).mp hw)] using coarse.localBound w
  · exact (hab w hw).mono inf_le_right

theorem Cost.split {f : Budget Ω} (h : A.Cost f)
    (hj : d⊔e = 0) (hd : 0 ≤ (d+e+f).degree) :
    ∃ B : X.Mat Y, B.Cost (d+f) ∧ (A-B).Cost (e+f) := by
  apply Cost.split_sup
  · rwa [← sup_add, hj, zero_add]
  · have he := inf_add_sup d e
    rw [hj,add_zero] at he
    rwa [← inf_add, he]

variable {R : Region Ω} {r s : ℝ}

theorem LocalCost.approx_budget (h : A.LocalCost R r) (d : Budget Ω)
    (hd : 0 ≤ d.degree) (hds : ∀ w ∈ R, d w ≤ s) :
    ∃ B : X.Mat Y, B.Cost (R.setTo d (r⊔s)) ∧ (A-B).LocalCost R s := by
  have hle : d ≤ R.setTo d (r⊔s) := by
    rw [Budget.le_def]
    intro w
    rw [Region.setTo_apply]
    split
    · exact (hds w ‹_›).trans le_sup_right
    · exact le_rfl
  obtain ⟨B,hB,hab⟩ := approx_mask h.over_nf R.budget hd hle (by
    intro w hw
    have hmem : w ∈ R := by_contra fun h' => hw (Region.budget_notMem h')
    rw [Region.setTo_apply, ite_eq_left hmem]
    exact (h.bound w hmem).mono le_sup_left)
  refine ⟨B,hB,?_,fun w hw =>
    (hab w (by rw [Region.budget_mem hw]; exact one_ne_zero)).mono (hds w hw)⟩
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  obtain ⟨E,hE,i',hB⟩ := hB.over_nf
  exact ⟨F⊔E,sup_le hF hE,inferInstance,(hA.mono le_sup_left).sub (hB.mono le_sup_right)⟩

theorem LocalCost.approx (h : A.LocalCost R r) (s : ℝ) (hg : X.grade = Y.grade) :
    ∃ B : X.Mat Y, B.Good Ω ∧ (A-B).LocalCost R s := by
  obtain ⟨d,hd,hds⟩ := R.exists_zero_degree s
  obtain ⟨B,hB,hab⟩ := h.approx_budget d hd.ge (fun w hw => (hds w hw).le)
  exact ⟨B,hB.good hg,hab⟩

theorem Good.exists_away (hg : A.Good Ω) (h : A.LocalCost R 0) :
    ∃ d : Budget Ω, 0 ≤ d ∧ (∀ w ∈ R, d w = 0) ∧ A.Cost d := by
  obtain ⟨d,hd,h₁,h₂⟩ := hg.cost_with_local h
  refine ⟨d,Budget.le_def.mpr (fun w => ?_),h₁,hd⟩
  by_cases hw : w ∈ R
  · exact (h₁ w hw).ge
  · exact h₂ w hw

end OAI.NumberTheory.BSD.Lit.Space.Mat

end
end
