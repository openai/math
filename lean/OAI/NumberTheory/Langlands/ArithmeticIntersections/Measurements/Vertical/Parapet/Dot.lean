module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Elements supported at zero act like scalars on geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

section

def Dot (a : Apt N) (x : M.A w s) : Prop :=
  ∀ q ≠ 0, level a x q = ⊤

lemma mul_disjoint {E : Cell Plane} (hx : (M.cuts w s a).On C x)
    (hx' : (M.cuts w s a).On D x')
    (h : ∀ r ∈ C, ∀ t ∈ D, r + t ∉ E) :
    (M.cuts w s a).proj E (x*x') = 0 := by
  simpa [Fintype.prod_bool] using (M.cuts w s a).prod_disjoint
    (c := fun i : Bool => cond i C D) (d := E)
    (x := fun i => cond i x x') Finset.univ
    (fun | true, _ => hx | false, _ => hx')
    (fun z hz => by
      simpa [Fintype.sum_bool] using
        h _ (hz true (by simp)) _ (hz false (by simp)))

variable [SpectrumLaw M]

lemma Dot.on (h : Dot a x) (hc : C.IsCentral) : (M.cuts w s a).On C x :=
  on_iff.mpr (.of_forall fun _ hq => h _ (by rintro rfl; exact hq hc))

lemma Dot.on_mul (h : Dot a x) (hx' : (M.cuts w s a).On C x') :
    (M.cuts w s a).On C (x*x') := by
  rw [on_iff]
  filter_upwards [field_cell C] with q hq hn
  have o : IsOpen {z : Plane × Plane | z.1 - z.2 ∉ closure (C : Set Plane)} :=
    isClosed_closure.isOpen_compl.preimage (by fun_prop)
  obtain ⟨U,u,V,v,k⟩ := mem_nhds_prod_iff.mp (o.mem_nhds (x := (q,0)) (by simpa using mt hq hn))
  obtain ⟨E,he,he'⟩ := Cell.exists_mem_subset u
  obtain ⟨D,hd,hd'⟩ := Cell.exists_mem_subset v
  have z := mul_disjoint (E := E) (h.on hd) hx' (fun r hr t ht he =>
    k (a := (r+t,r)) ⟨he' he,hd' hr⟩ (subset_closure (by simpa)))
  exact top_unique (firm fun _ _ => level_ge he (by rw [z]; exact grade_zero))

lemma Dot.proj_mul (h : Dot a x) (C) (x' : M.A w s) :
    (M.cuts w s a).proj C (x*x') = x * (M.cuts w s a).proj C x' := by
  obtain ⟨S,k,hC⟩ := Cell.exists_isSubdivision_mem (le_top (a := C))
  conv_lhs =>
    arg 2; arg 2;
    rw [← (M.cuts w s a).proj_top x', ← CellCuts.sum_proj _ k]
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem C hC]
  · exact h.on_mul (CellCuts.on_proj ..)
  · exact fun E hE he => (h.on_mul (CellCuts.on_proj _ E _)).disjoint (k.disjoint hE hC he)

lemma Dot.noncentral (h : Dot a x) (hc : ¬C.IsCentral) :
    (M.cuts w s a).proj C x = 0 :=
  eq_zero_of_grade fun _ => (ess_inf hc).mpr
    (.of_forall fun _ hq => by rw [h _ (by rintro rfl; exact hc hq)]; exact le_top)

end

/-!
# Profile under constant valuation shift
-/

section

lemma level_shift (b : ℝ)
    (h : ∀ (C : Cell Plane) (r : ℝ), Grade ((M.cuts w s a).proj C x') (r+b) ↔
      Grade ((M.cuts w s a).proj C x) r) (q) :
    level a x' q = level a x q + ↑b := by
  apply le_antisymm
  · refine level_le fun r C hq g => ?_
    have le := level_ge hq ((h C (r-b)).mp (by simpa))
    simpa only [← WithTop.coe_add,sub_add_cancel] using add_le_add_left le (b : WithTop ℝ)
  · suffices level a x q ≤ level a x' q + ↑(-b) by
      simpa [add_assoc,← WithTop.coe_add] using add_le_add_left this (b : WithTop ℝ)
    refine level_le fun r C hq g => ?_
    simpa only [← WithTop.coe_add,add_neg_cancel_right] using
      add_le_add_left (level_ge hq ((h C r).mpr g)) (↑(-b) : WithTop ℝ)

theorem level_smul [SpectrumLaw M] (a) (x : M.A w s) {r : Cp p} (hr : r ≠ 0) (q) :
    level a (r • x) q = level a x q + ↑(-Real.log ‖r‖) := by
  refine level_shift _ (fun C b => ?_) q
  rw [SpectrumLaw.proj_smul,Grade,Grade,norm_smul,neg_add_rev,
    neg_neg,Real.exp_add,Real.exp_log (norm_pos_iff.mpr hr),
    mul_le_mul_iff_right₀ (norm_pos_iff.mpr hr)]

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
