module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.SelMoment
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Grade selectors and moments on words

* `Label.wordSel` compatibility with `renameLabel`, `splitLabel`, ...
* Word grade L²: matrix entries and quad
* Word identities: mean of G and T matrices,
  mixed with selector (for rank shifts)
* Word contribution of grade to Euler on two-column probes
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {C : Sheet} [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Complete] {W : C.Ob}

namespace Label
open C11 Word

variable (L : Label W.End GVal) (S : Finset TBin) [Nonempty S]

lemma arr_wordSel_singleton (t : I → S) :
    (L.wordSel S I {t}).arr =
      Finset.univ.ten (fun i => (L.gradeSel S {t i}).arr) := by
  have eq : GVal.bins S ⁻¹' {t} = Set.univ.pi fun i => GVal.bin S ⁻¹' {t i} := by
    ext
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
    rfl
  rw [wordSel_apply, eq, arr_event,
    proj_power L (fun i => GVal.bin_measurable S (measurableSet_singleton (t i)))]
  rfl

lemma wordSel_unary (t : S) :
    (L.wordSel S Unit {(unaryLabel S).symm t}).arr = (L.gradeSel S {t}).arr := by
  rw [arr_wordSel_singleton, Finset.ten_univ_unique _ ()]
  rfl

lemma wordSel_wordRename (e : I ≃ J) (t) :
    W.wordRename e ⊚ (L.wordSel S J {t}).arr =
      (L.wordSel S I {renameLabel e S t}).arr ⊚ W.wordRename e := by
  rw [arr_wordSel_singleton, arr_wordSel_singleton]
  exact Ob.reTen_nat_on e (fun j => (L.gradeSel S {t j}).on)

lemma wordSel_wordSplit (e : I ⊕ J ≃ K) (t) :
    W.wordSplit e ⊚ (L.wordSel S K {t}).arr =
      ((L.wordSel S I {(splitLabel e S t).1}).arr *
        (L.wordSel S J {(splitLabel e S t).2}).arr) ⊚ W.wordSplit e := by
  rw [arr_wordSel_singleton, arr_wordSel_singleton, arr_wordSel_singleton]
  exact Ob.splitTen_nat_on e (fun k => (L.gradeSel S {t k}).on)

private lemma rev {C : Sheet} {X Y : C.Ob} {f a b : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hi : f.Iso)
    (ha : a :ₒ X ⟶ X) (hb : b :ₒ Y ⟶ Y) (e : f ⊚ a = b ⊚ f) :
    f.inv ⊚ b = a ⊚ f.inv := by
  have := congrArg (fun z => (f.inv ⊚ z) ⊚ f.inv) e.symm
  rw [Arr.comp_assoc, Arr.comp_assoc b, hi.comp_inv,
    ← Arr.comp_assoc _ f, hi.inv_comp, hf.src, hf.tgt] at this
  simpa [← ha.tgt, ← hb.src] using this

lemma wordSel_wordRename_inv (e : I ≃ J) (t) :
    (W.wordRename e).inv ⊚ (L.wordSel S I {t}).arr =
      (L.wordSel S J {(renameLabel e S).symm t}).arr ⊚ (W.wordRename e).inv := by
  apply rev (W.wordRename_on e) (Ob.iso_reTen ..) (Ob.Hom.on _) (Ob.Hom.on _)
  rw [wordSel_wordRename, Equiv.apply_symm_apply]

lemma wordSel_wordSplit_inv (e : I ⊕ J ≃ K) (t u) :
    (W.wordSplit e).inv ⊚ ((L.wordSel S I {t}).arr * (L.wordSel S J {u}).arr) =
      (L.wordSel S K {(splitLabel e S).symm (t,u)}).arr ⊚ (W.wordSplit e).inv := by
  apply rev (W.wordSplit_on e) (Ob.iso_splitTen ..) (Ob.Hom.on _) ((Ob.Hom.on _).mul (Ob.Hom.on _))
  rw [wordSel_wordSplit, Equiv.apply_symm_apply]

end Label

namespace C11
open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius ENNReal

private lemma meanSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : I → α → ℝ} {u : I → ℝ} (h : ∀ i, AtMean μ (f i) (u i)) :
    AtMean μ (fun x => ∑ i, f i x) (∑ i, u i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).integrable), by
    rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
    exact Finset.sum_congr rfl fun i _ => (h i).eq⟩

private lemma meanCross {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ]
    {f g : I → α → ℝ} {c : I → ℝ}
    (fm : ∀ i, Measurable (f i)) (gm : ∀ i, Measurable (g i))
    (fh : ∀ i, AtMean μ (f i) 0) (gh : ∀ i, AtMean μ (g i) 0)
    (hh : ∀ i, AtMean μ (fun y => f i y * g i y) (c i)) :
    AtMean (Measure.pi fun _ => μ)
      (fun y => (∑ i, f i (y i)) * (∑ i, g i (y i))) (∑ i, c i) := by
  classical
  have hi : iIndepFun (fun i y => y i) (Measure.pi (fun _ : I => μ)) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => measurable_id.aemeasurable
  have he := measurePreserving_eval (fun _ : I => μ)
  have h (i j : I) : AtMean (Measure.pi fun _ => μ)
      (fun y => f i (y i) * g j (y j)) (if i=j then c i else 0) := by
    split_ifs with e
    · subst j; exact (hh i).comp (he i)
    · exact (((fh i).comp (he i)).mul ((gh j).comp (he j))
        ((hi.indepFun e).comp (fm i) (gm j))).of_eq (mul_zero _)
  simpa [Finset.sum_mul_sum] using meanSum fun i => meanSum (h i)

namespace GradeLabel

variable {β : ℝ} {S : Finset TBin} {μ : Measure GVal} (h : GradeLabel β S μ)
include h

lemma q_sum (I : Type) [Fintype I] :
    ∫ y, GVal.q β (∑ i:I, (y i).g) ∂Measure.pi (fun _ => μ) =
      Fintype.card I * ∫ x, GVal.q β x.g ∂μ := by
  have := h.prob
  have entry i j : Measurable (fun x : GVal => x.g i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.measurable.comp measurable_fst
  have m i j k l : Integrable (fun x => x.g i j * x.g k l) μ :=
    (h.gradeLaw.entry_g_memLp i j).integrable_mul (h.gradeLaw.entry_g_memLp k l)
  have cross i j k l := meanCross (fun _ : I => entry i j) (fun _ => entry k l)
    (fun _ => h.gradeLaw.mean_entry_g i j) (fun _ => h.gradeLaw.mean_entry_g k l)
    (fun _ => .auto (m i j k l))
  simp only [GVal.q, sq, Matrix.sum_apply]
  rw [((cross 0 0 1 1).sub ((cross 0 1 0 1).const_mul β)).eq,
    integral_sub (m ..) ((m ..).const_mul β), integral_const_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma eval (i : I) : GradeLaw β⁻¹ (Measure.pi (fun _ => μ)) (fun y => y i) := by
  have := h.prob
  exact h.gradeLaw.comp (measurePreserving_eval (fun _ => μ) i)

variable [DecidableEq I]

lemma mean_quad_wordG (x : I × Fin 2 → ℝ) :
    AtMean (Measure.pi (fun _ => μ)) (fun y => quadM (GVal.wordG y) x) 0 := by
  simp only [GVal.wordG, quadM_blocks]
  exact (meanSum (fun i => (h.eval i).mean_quad_g _)).of_eq (by simp)

lemma memLp_quad_wordG (x : I × Fin 2 → ℝ) :
    MemLp (fun y => quadM (GVal.wordG y) x) 2 (Measure.pi (fun _ => μ)) := by
  simp only [GVal.wordG, quadM_blocks]
  exact memLp_finsetSum _ fun i _ => (h.eval i).quad_g_memLp _

lemma memLp_entry_wordG (p q : I × Fin 2) :
    MemLp (fun y => GVal.wordG y p q) 2 (Measure.pi (fun _ => μ)) := by
  simp only [GVal.wordG, blocks_apply]
  by_cases e : p.1 = q.1
  · simp only [ite_eq_left e]; exact (h.eval p.1).entry_g_memLp p.2 q.2
  · simp only [ite_eq_right e]; exact MemLp.zero

lemma mean_entry_wordG (p q : I × Fin 2) :
    ∫ y, GVal.wordG y p q ∂Measure.pi (fun _ => μ) = 0 := by
  simp only [GVal.wordG, blocks_apply]
  by_cases e : p.1 = q.1
  · simp only [ite_eq_left e]; exact (h.eval p.1).entry_mean_g p.2 q.2
  · simp only [ite_eq_right e]; exact integral_zero _ _

lemma mean_entry_wordT (p q : I × Fin 2) :
    ∫ y, (GVal.wordT y p q : ℝ) ∂Measure.pi (fun _ => μ) = 0 := by
  simp only [GVal.wordT, blocks_apply]
  by_cases e : p.1 = q.1
  · simp only [ite_eq_left e]; exact (h.eval p.1).entry_mean_r p.2 q.2
  · simp [e]

lemma mean_word_mixed (x z : I × Fin 2 → ℝ) :
    AtMean (Measure.pi (fun _ => μ))
      (fun y => quadM (GVal.wordG y) x * quadM (realM (GVal.wordT y)) z)
      (β⁻¹ * ∑ i, (∑ j, z (i,j) * x (i,j)) ^ 2) := by
  have := h.prob
  simp only [GVal.wordG, GVal.wordT, realM_blocks, quadM_blocks]
  rw [Finset.mul_sum (a := β⁻¹)]
  refine meanCross (μ := μ) (c := fun i => β⁻¹ * (∑ j, z (i,j) * x (i,j)) ^ 2)
    (f := fun i a => quadM a.g (fun j => x (i,j)))
    (g := fun i a => quadM (realM a.t) (fun j => z (i,j))) ?_ ?_
    (fun i => h.gradeLaw.mean_quad_g (fun j => x (i,j)))
    (fun i => h.gradeLaw.mean_quad_r (fun j => z (i,j))) (fun i => ?_)
  · exact fun i => (quadL (fun j => x (i,j))).toContinuousLinearMap.continuous.measurable.comp measurable_fst
  · exact fun i => (continuous_of_discreteTopology
      (f := fun t => quadM (realM t) (fun j => z (i,j)))).measurable.comp measurable_snd
  · exact (h.gradeLaw.mean_mixed (fun j => x (i,j)) (fun j => z (i,j))).of_eq (by rw [dotProduct_comm]; rfl)

variable [Nonempty S]

lemma ae_wordBin_bins :
    ∀ᵐ y ∂Measure.pi (fun _ : I => μ), wordBin (GVal.bins S y) = GVal.wordT y := by
  have := h.prob
  have hi : ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ∀ i, (y i).t ∈ S :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ => μ) i).quasiMeasurePreserving.ae h.t_mem
  exact hi.mono fun _ hy => congrArg blocks (funext fun i => GVal.bin_val S (hy i))

lemma mean_wordBin_mixed (x : I × Fin 2 → ℝ) (w : I × Fin 2 → ℤ) (d : ℤ) :
    ∫ y, quadM (GVal.wordG y) x *
      ((d + quadM (wordBin (GVal.bins S y)) w : ℤ) : ℝ) ∂Measure.pi (fun _ => μ) =
      β⁻¹ * ∑ i, (∑ j, (w (i,j) : ℝ) * x (i,j)) ^ 2 := by
  apply AtMean.eq
  refine (((h.mean_quad_wordG x).const_mul d).add
    (h.mean_word_mixed x (fun p => (w p : ℝ)))).congr ?_ (by rw [mul_zero, zero_add])
  filter_upwards [h.ae_wordBin_bins] with y hy
  rw [quadM_realM, Int.cast_add, hy, mul_add, mul_comm (d : ℝ)]

lemma mean_bin_mixed (x : Fin 2 → ℝ) (w : Fin 2 → ℤ) (d : ℤ) :
    ∫ y, quadM y.g x * ((d + quadM (y.bin S).val w : ℤ) : ℝ) ∂μ =
      β⁻¹ * (∑ j, (w j : ℝ) * x j) ^ 2 := by
  apply AtMean.eq
  refine (((h.gradeLaw.mean_quad_g x).const_mul d).add
    (h.gradeLaw.mean_mixed x (fun p => (w p : ℝ)))).congr ?_ ?_
  · filter_upwards [h.t_mem] with y hy
    simp only [id_eq, GVal.r]
    rw [quadM_realM, Int.cast_add, GVal.bin_val S hy, mul_add, mul_comm (d : ℝ)]
  · rw [mul_zero, zero_add, dotProduct_comm]; rfl

end GradeLabel

namespace CoupledPlane

variable [C.Reg] {β : Beta} {S : Finset TBin} [Nonempty S] [DecidableEq I]
variable {L : Label W.End GVal} {cen unc : Plane β W} (h : CoupledPlane S cen unc L)
include h

lemma wordSel_sum (u : Matrix (I × Fin 2) (I × Fin 2) ℤ → ℝ) :
    ∑ t, len ((L.wordSel S I).cut {t}) * u (wordBin t) =
      ∫ y, u (GVal.wordT y) ∂(L.power I).law := by
  refine ((L.power I).selOf_sum (GVal.bins_measurable S) (fun t => u (wordBin t))).trans
    (integral_congr_ae ?_)
  rw [Label.law_power]
  exact h.grade.ae_wordBin_bins.mono fun _ => congrArg u

lemma wordSel_entry (i j) :
    ∑ t, len ((L.wordSel S I).cut {t}) * (wordBin t i j : ℝ) = 0 := by
  rw [h.wordSel_sum (fun T => (T i j : ℝ)), Label.law_power]
  exact h.grade.mean_entry_wordT i j

end CoupledPlane
end C11
end OAI.NumberTheory.BSD.RADCOM
