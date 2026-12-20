module
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
public import Mathlib.Probability.Independence.Integration

/-!
# Independent sums and entries of grade laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.Frobenius ENNReal

attribute [local instance] binENorm

variable {α α' : Type*} [MeasurableSpace α] [MeasurableSpace α']
variable {μ : Measure α} {ν : Measure α'}

/-- Record expectation with integrability for scalar variables. -/
structure AtMean (μ : Measure α) (f : α → ℝ) (u : ℝ) : Prop where
  integrable : Integrable f μ
  eq : ∫ x, f x ∂μ = u


theorem integral_from_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : α → α'}
    (hk : MeasurePreserving k μ ν) {X : α' → E} (h : Integrable X ν) :
    ∫ x, X (k x) ∂μ = ∫ x, X x ∂ν := by
  cases hk
  subst ν
  exact (integral_map (by fun_prop) h.aestronglyMeasurable).symm

namespace AtMean

variable {f g : α → ℝ} {u v : ℝ}

theorem congr (h : AtMean μ f u) (he : f =ᵐ[μ] g) (he' : u = v) : AtMean μ g v :=
  ⟨h.integrable.congr he, (integral_congr_ae he.symm).trans (h.eq.trans he')⟩

theorem of_eq (h : AtMean μ f u) (he' : u = v) : AtMean μ f v := he' ▸ h

theorem add (h : AtMean μ f u) (k : AtMean μ g v) :
    AtMean μ (fun x => f x + g x) (u + v) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, h.eq, k.eq]⟩

theorem sub (h : AtMean μ f u) (k : AtMean μ g v) :
    AtMean μ (fun x => f x - g x) (u - v) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable, h.eq, k.eq]⟩

theorem const_mul (h : AtMean μ f u) (c : ℝ) :
    AtMean μ (fun x => c * f x) (c * u) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.eq]⟩

theorem mul (h : AtMean μ f u) (k : AtMean μ g v) (i : IndepFun f g μ) :
    AtMean μ (fun x => f x * g x) (u * v) :=
  ⟨i.integrable_mul h.integrable k.integrable,
    (i.integral_mul_eq_mul_integral h.integrable.1 k.integrable.1).trans
      (congrArg₂ _ h.eq k.eq)⟩

theorem prod [SFinite μ] [SFinite ν] {f' : α' → ℝ}
    (h : AtMean μ f u) (k : AtMean ν f' v) :
    AtMean (μ.prod ν) (fun x => f x.1 * f' x.2) (u * v) :=
  ⟨h.integrable.mul_prod k.integrable, by rw [integral_prod_mul, h.eq, k.eq]⟩

theorem auto (hf : Integrable f μ) : AtMean μ f (∫ x, f x ∂μ) := ⟨hf,rfl⟩

theorem comp {k : α' → α} (h : AtMean μ f u) (hk : MeasurePreserving k ν μ) :
    AtMean ν (fun x => f (k x)) u :=
  ⟨hk.integrable_comp_of_integrable h.integrable, (integral_from_law hk h.integrable).trans h.eq⟩

end AtMean

namespace GradeLaw

variable {u v : ℝ} {f g : α → GVal} (h : GradeLaw u μ f)

section
include h
theorem mean_det : AtMean μ (fun x => (f x).r.det) 0 := by
  have := h.prob
  exact ⟨(h.det_memLp 1).integrable le_rfl,h.det⟩

theorem mean_mixed (p q) :
    AtMean μ (fun x => quadM (f x).g p * quadM (f x).r q) (u * (p ⬝ᵥ q)^2) :=
  ⟨(h.quad_g_memLp p).integrable_mul (h.quad_r_memLp q 2),h.mixed p q⟩

theorem mean_entry_g (i j) : AtMean μ (fun x => (f x).g i j) 0 := by
  have := h.prob
  exact ⟨(h.entry_g_memLp i j).integrable (by norm_num), h.entry_mean_g i j⟩

theorem mean_quad_g (p) : AtMean μ (fun x => quadM (f x).g p) 0 := by
  have := h.prob
  exact ⟨(h.quad_g_memLp p).integrable (by norm_num), h.quad_mean_g p⟩

theorem mean_entry_r (i j) : AtMean μ (fun x => (f x).r i j) 0 := by
  have := h.prob
  exact ⟨(h.entry_r_memLp i j 2).integrable (by norm_num), h.entry_mean_r i j⟩

theorem mean_quad_r (p) : AtMean μ (fun x => quadM (f x).r p) 0 := by
  have := h.prob
  exact ⟨(h.quad_r_memLp p 2).integrable (by norm_num), h.quad_mean_r p⟩

theorem comp {k : α' → α} (hk : MeasurePreserving k ν μ) :
    GradeLaw u ν (fun x => f (k x)) where
  prob := ⟨by
    have := h.prob
    calc
      ν Set.univ = μ Set.univ := hk.measure_preimage MeasurableSet.univ.nullMeasurableSet
      _ = 1 := measure_univ⟩
  measurable := h.measurable.comp hk.measurable
  g_symm := hk.quasiMeasurePreserving.ae h.g_symm
  t_symm := hk.quasiMeasurePreserving.ae h.t_symm
  t_mem := h.t_mem.imp fun _ => hk.quasiMeasurePreserving.ae
  g_memLp := h.g_memLp.comp_measurePreserving hk
  mean_g := (integral_from_law hk h.integrable_g).trans h.mean_g
  mean_r := (integral_from_law hk h.integrable_r).trans h.mean_r
  det := (h.mean_det.comp hk).eq
  mixed p q := ((h.mean_mixed p q).comp hk).eq
end

local instance : Countable TBin := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))

private theorem add_mem {E : Type*} [NormedAddCommGroup E] {f g : α → E}
    (h : MemLp f 2 μ) (k : MemLp g 2 μ) : MemLp (f+g) 2 μ :=
  h.add k

theorem add (h : GradeLaw u μ f) (k : GradeLaw v μ g) (hi : IndepFun f g μ) :
    GradeLaw (u+v) μ (f+g) where
  prob := h.prob
  measurable := h.measurable.add k.measurable
  g_symm := (h.g_symm.and k.g_symm).mono fun _ he => he.1.add he.2
  t_symm := (h.t_symm.and k.t_symm).mono fun _ he => he.1.add he.2
  t_mem := by
    classical
    obtain ⟨S,hS⟩ := h.t_mem
    obtain ⟨T,hT⟩ := k.t_mem
    exact ⟨Finset.image₂ (·+·) S T, (hS.and hT).mono fun _ he =>
      Finset.mem_image₂_of_mem he.1 he.2⟩
  g_memLp := by
    have hh := add_mem h.g_memLp k.g_memLp
    exact hh
  mean_g := (integral_add h.integrable_g k.integrable_g).trans (by rw [h.mean_g,k.mean_g,zero_add])
  mean_r := by
    simp only [Pi.add_apply, GVal.add_r]
    rw [integral_add h.integrable_r k.integrable_r,h.mean_r,k.mean_r,zero_add]
  det := by
    have hm (a b) : Measurable (fun x : GVal => x.r a b) :=
      (measurable_of_countable (fun t : TBin => realM t a b)).comp measurable_snd
    have mix a b c d := (h.mean_entry_r a b).mul (k.mean_entry_r c d)
      (hi.comp (hm a b) (hm c d))
    have cross := ((mix 0 0 1 1).add (mix 1 1 0 0)).sub
      ((mix 0 1 1 0).add (mix 1 0 0 1))
    apply AtMean.eq
    refine ((h.mean_det.add k.mean_det).add cross).congr (Eventually.of_forall fun x => ?_) (by ring)
    simp only [Pi.add_apply, GVal.add_r, Matrix.det_fin_two, Matrix.add_apply]
    ring
  mixed p q := by
    have gm : Measurable (fun x : GVal => quadM x.g p) :=
      (quadL p).toContinuousLinearMap.continuous.measurable.comp measurable_fst
    have rm : Measurable (fun x : GVal => quadM x.r q) :=
      (measurable_of_countable (fun t : TBin => quadM (realM t) q)).comp measurable_snd
    have ml := (h.mean_quad_g p).mul (k.mean_quad_r q) (hi.comp gm rm)
    have mr := (k.mean_quad_g p).mul (h.mean_quad_r q) (hi.symm.comp gm rm)
    apply AtMean.eq
    refine (((h.mean_mixed p q).add (k.mean_mixed p q)).add (ml.add mr)).congr
      (Eventually.of_forall fun x => ?_) (by ring)
    simp only [Pi.add_apply, GVal.add_r, GVal.g, Prod.fst_add, ← quadL_apply, map_add]
    ring

theorem zero [IsProbabilityMeasure μ] : GradeLaw 0 μ 0 where
  prob := inferInstance
  measurable := measurable_const
  g_symm := Eventually.of_forall fun _ => Matrix.isSymm_zero
  t_symm := Eventually.of_forall fun _ => Matrix.isSymm_zero
  t_mem := ⟨{0},Eventually.of_forall fun _ => Finset.mem_singleton_self _⟩
  g_memLp := memLp_const (0 : GBin)
  mean_g := integral_zero _ _
  mean_r := by simp only [Pi.zero_apply, GVal.zero_r, integral_zero]
  det := by simp [GVal.zero_r]
  mixed _ _ := by simp [GVal.zero_r, ← quadL_apply]

theorem sum {ι : Type*} [IsProbabilityMeasure μ] {u : ι → ℝ} {f : ι → α → GVal}
    (h : ∀ i, GradeLaw (u i) μ (f i)) (hi : iIndepFun f μ) (s : Finset ι) :
    GradeLaw (∑ i ∈ s, u i) μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hni ih =>
    rw [Finset.sum_insert hni, Finset.sum_insert hni]
    exact (h i).add ih (hi.indepFun_finsetSum_of_notMem (fun j => (h j).measurable) hni).symm

theorem piSum (h : GradeLaw u μ f) (ι : Type*) [Fintype ι] :
    GradeLaw (Fintype.card ι * u) (Measure.pi (fun _ : ι => μ))
      (fun x => ∑ i : ι, f (x i)) := by
  have := h.prob
  have e : (fun x : ι → α => ∑ i : ι, f (x i)) =
      ∑ i : ι, (fun x => f (x i)) := funext fun _ => by rw [Finset.sum_apply]
  rw [e]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    sum (fun i => h.comp (measurePreserving_eval (fun _ : ι => μ) i))
      (iIndepFun_pi (X := fun _ => f) (fun _ => h.measurable.aemeasurable)) Finset.univ

private def single (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private theorem pol (i j : Fin 2) {M : GBin} (hM : M.IsSymm) :
    1/4 * (quadM M (single i + single j) - quadM M (single i - single j)) = M i j := by
  simp only [single, quadM, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    add_dotProduct, sub_dotProduct, single_dotProduct, Pi.add_apply, Pi.sub_apply,
    Matrix.col_apply, hM.apply i j]
  ring

include h

theorem mean_entry_quad (i j : Fin 2) (p) :
    AtMean μ (fun x => (f x).g i j * quadM (f x).r p) (u * (p i * p j)) := by
  refine (((h.mean_mixed (single i + single j) p).sub
    (h.mean_mixed (single i - single j) p)).const_mul (1/4)).congr ?_ ?_
  · filter_upwards [h.g_symm] with x hx
    rw [← sub_mul, ← mul_assoc, pol _ _ hx]
  · simp only [add_dotProduct, sub_dotProduct, single, single_dotProduct]
    ring

def crossCoeff (i j k l : Fin 2) (u : ℝ) : ℝ :=
  u / 2 *
    ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
     (if i = l then 1 else 0) * (if j = k then 1 else 0))

theorem mean_entry_mixed (i j k l : Fin 2) :
    AtMean μ (fun x => (f x).g i j * (f x).r k l) (crossCoeff i j k l u) := by
  refine (((h.mean_entry_quad i j (single k + single l)).sub
    (h.mean_entry_quad i j (single k - single l))).const_mul (1/4)).congr ?_ ?_
  · filter_upwards [h.r_symm] with x hx
    rw [← mul_sub, mul_left_comm, pol _ _ hx]
  · simp only [Pi.add_apply, Pi.sub_apply, single, Pi.single_apply, crossCoeff]
    ring

theorem entry_mixed (i j k l : Fin 2) :
    ∫ x, (f x).g i j * (f x).r k l ∂μ = crossCoeff i j k l u :=
  (h.mean_entry_mixed i j k l).eq

theorem mean_cash (β : ℝ) :
    AtMean μ (fun x => (f x).cash β) ((2 + β) * u) := by
  refine (((h.mean_entry_mixed 0 0 0 0).add (h.mean_entry_mixed 1 1 1 1)).add
    ((h.mean_entry_mixed 0 1 0 1).const_mul (2*β))).congr ?_ ?_
  · filter_upwards with x
    rw [GVal.cash, mul_assoc (2*β)]
  · simp [crossCoeff]
    ring

end GradeLaw
end OAI.NumberTheory.BSD.RADCOM.C11
