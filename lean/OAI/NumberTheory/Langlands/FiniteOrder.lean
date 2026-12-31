module

public import OAI.NumberTheory.Langlands.LocalChar.ArchClass
import OAI.NumberTheory.Langlands.LocalFieldReal
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.LocalChar.Conductor
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness

/-!
# Hecke characters of finite order
-/

public section
noncomputable section

open OAI.Analysis.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.NumberField Set

theorem _root_.OAI.NumberTheory.Langlands.ContinuousMonoidHom.finite_range_of_isOfFinOrder
    {G : Type*} [Monoid G] [TopologicalSpace G] {χ : G →ₜ* ℂˣ}
    (h : IsOfFinOrder χ) : (range χ).Finite := by
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have : NeZero n := ⟨hn.ne'⟩
  have hf : (rootsOfUnity n ℂ : Set ℂˣ).Finite := by
    rw [Set.finite_coe_iff.symm]; change Finite (rootsOfUnity n ℂ); infer_instance
  apply hf.subset
  rintro _ ⟨x, rfl⟩
  change χ x ^ n = 1
  rw [← ContinuousMonoidHom.pow_apply, he]; rfl

theorem _root_.OAI.NumberTheory.Langlands.ContinuousMonoidHom.isOpen_ker_of_isOfFinOrder
    {G : Type*} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℂˣ}
    (h : IsOfFinOrder χ) : IsOpen (χ.ker : Set G) := by
  have : (χ.ker : Set G) = χ ⁻¹' (range χ \ {1})ᶜ := by
    ext x; change χ x = 1 ↔ ¬(χ x ∈ range χ ∧ ¬χ x = 1)
    simp
  rw [this]
  exact (χ.finite_range_of_isOfFinOrder h).sdiff.isClosed.isOpen_compl.preimage χ.continuous

variable {F : Type} [Field F] [NumberField F]
variable (χ : HeckeChar F)

open scoped NNReal

theorem isOfFinOrder_iff_isOpen_ker : IsOfFinOrder χ ↔ IsOpen (χ.ker : Set (IdeleClass F)) := by
  refine ⟨ContinuousMonoidHom.isOpen_ker_of_isOfFinOrder, fun h ↦ ?_⟩
  have := QuotientGroup.discreteTopology_iff.mpr h
  let q := QuotientGroup.mk' χ.ker
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hs (t : ℝ≥0ˣ) : q (IdeleClass.split F t) = 1 := by
    have : PreconnectedSpace ℝ≥0ˣ := by
      have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
      constructor
      rw [← negLogEquiv.symm.surjective.range_eq]
      exact isPreconnected_range (map_continuous _)
    have hr := (isPreconnected_range (hq.comp (map_continuous (IdeleClass.split F)))).subsingleton
    refine (hr (mem_range_self t) (mem_range_self 1)).trans ?_
    rw [Function.comp_apply, map_one, q.map_one]
  have hu : q '' (IdeleClass.modOne F : Set (IdeleClass F)) = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨⟨u,t⟩, rfl⟩ := (IdeleClass.splitEquiv F).surjective x
    refine ⟨u, u.2, ?_⟩
    change q _ = q _
    rw [IdeleClass.splitEquiv_apply, q.map_mul, hs, mul_one]
  have hf := ((IdeleClass.isCompact_modOne F).image hq).finite_of_discrete
  rw [hu, finite_univ_iff] at hf
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨χ.ker.index, ?_, ContinuousMonoidHom.ext fun x ↦ ?_⟩
  · rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  · rw [ContinuousMonoidHom.pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem x

theorem isOfFinOrder_localComponent (h : IsOfFinOrder χ) (v : Place F) :
    IsOfFinOrder (χ.localComponent v) := by
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← localComponent_pow, he]; rfl⟩

theorem isOfFinOrder_iff_arch :
    IsOfFinOrder χ ↔ ∀ v : InfinitePlace F, IsOfFinOrder (χ.localComponent v.toPlace) := by
  refine ⟨fun h v ↦ isOfFinOrder_localComponent χ h _, fun h ↦ ?_⟩
  let U (v : Place F) := (v.ringUnits : Set v.Compˣ) ∩ ((χ.localComponent v).ker : Set v.Compˣ)
  have hU (v) : IsOpen (U v) := by
    refine v.isOpen_ringUnits.inter ?_
    cases v with
    | finite v => exact LocalChar.isOpen_ker (χ.localComponent v.toPlace)
    | infinite v => exact ContinuousMonoidHom.isOpen_ker_of_isOfFinOrder (h v)
  have hV := RestrictedProduct.isOpen_box Place.isOpen_ringUnits hU (by
    filter_upwards [χ.eventually_ringUnits_le_ker] with v hv
    exact inter_eq_left.mpr hv)
  have hW := hV.preimage (map_continuous (Idele.equiv F))
  have h1 := hW.mem_nhds (x := 1) (by
    rw [mem_preimage, map_one]
    intro v
    exact ⟨v.ringUnits.one_mem, (χ.localComponent v).ker.one_mem⟩)
  rw [isOfFinOrder_iff_isOpen_ker]
  apply χ.ker.isOpen_of_mem_nhds
  refine Filter.mem_of_superset ((IdeleClass.isOpenQuotientMap_mk F).isOpenMap.image_mem_nhds h1) ?_
  rintro _ ⟨x,hx,rfl⟩
  change χ.onIdele x = 1
  have hv (v : Place F) : χ.localComponent v (x v) = 1 := (hx v).2
  simp [onIdele_eq, hv]

end OAI.NumberTheory.Langlands.HeckeChar

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
variable (χ : LocalChar K)

@[simp] theorem param_pow (n : ℕ) : (χ ^ n).param = n * χ.param := by
  induction n with
  | zero => simp
  | succ n h => simp [pow_succ, h, add_mul]

theorem weight_pow (n : ℕ) :
    (χ ^ n).weight = if absDegree K = 1 then (n * χ.weight) % 2 else n * χ.weight := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ, weight_mul, h, Nat.cast_succ, add_mul, one_mul]
    split <;> omega

theorem isOfFinOrder_iff_arch :
    IsOfFinOrder χ ↔ χ.param = 0 ∧ (absDegree K = 1 ∨ χ.weight = 0) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  simp only [arch_ext_iff _ 1, weight_pow, param_pow, weight_one, param_one]
  constructor
  · rintro ⟨n, hn, hw, hp⟩
    simp [hn.ne'] at hp
    refine ⟨hp, ?_⟩
    by_cases hd : absDegree K = 1
    · exact .inl hd
    · right; simpa [hd, hn.ne'] using hw
  · rintro ⟨hp, hw⟩
    refine ⟨2, by decide, ?_⟩
    rcases hw with hw|hw <;> simp [hp, hw]

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.NumberField
open scoped NNReal

variable {F : Type} [Field F] [NumberField F]

theorem scalarAt_apply (v : InfinitePlace F) (χ : LocalChar v.Comp) (x : ℝ≥0ˣ) :
    (χ (Idele.scalarAt v x) : ℂ) =
      Complex.exp (χ.param * absDegree v.Comp * Real.log x) := by
  have hr : Idele.scalarAt v x =
      LocalChar.radial v.Comp (absDegree v.Comp * Real.log x) := by
    ext
    simp [LocalChar.radial, algebraMap_real, mul_div_cancel_left₀ (Real.log x)
      (Nat.cast_ne_zero.mpr (absDegree_pos v.Comp).ne'), Real.exp_log x.coe_nnreal_pos]
  rw [hr, LocalChar.param_radial, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem param_mul_finrank (χ : HeckeChar F) :
    χ.param * Module.finrank ℚ F =
      ∑ v : InfinitePlace F, (χ.localComponent v.toPlace).param * absDegree v.Comp := by
  apply cpowHom_injective
  ext x
  have h : (χ (IdeleClass.archScalar F x) : ℂ) =
      (cpowHom (χ.param * Module.finrank ℚ F) x : ℂ) := by
    rw [IdeleClass.archScalar_eq_split, apply_split, coe_cpowHom, coe_cpowHom]
    simp [Real.log_pow, mul_assoc]
  rw [← h, coe_cpowHom, ← IdeleClass.mk_archScalar, ← onIdele_apply, Idele.archScalar_apply,
    map_prod,
    Finset.sum_mul, Complex.exp_sum]
  refine (map_prod (Units.coeHom ℂ) _ _).trans ?_
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [onIdele_single]
  exact scalarAt_apply ..

private theorem absDegree_rat (v : InfinitePlace ℚ) : absDegree v.Comp = 1 := by
  have := Idele.archDegree_eq ℚ
  rw [Idele.archDegree, Fintype.sum_subsingleton _ v] at this
  simpa using this

theorem param_rat (χ : HeckeChar ℚ) (v : InfinitePlace ℚ) :
    χ.param = (χ.localComponent v.toPlace).param := by
  have := param_mul_finrank χ
  rw [Fintype.sum_subsingleton _ v] at this
  simpa [absDegree_rat] using this

theorem isOfFinOrder_iff_rat (χ : HeckeChar ℚ) :
    IsOfFinOrder χ ↔ χ.param = 0 := by
  refine ⟨param_eq_zero_of_isOfFinOrder, fun h ↦ (isOfFinOrder_iff_arch χ).mpr fun v ↦ ?_⟩
  exact (LocalChar.isOfFinOrder_iff_arch _).mpr ⟨(param_rat χ v).symm.trans h, .inl (absDegree_rat v)⟩

end OAI.NumberTheory.Langlands.HeckeChar
