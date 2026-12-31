module

public import OAI.LieTheory.Langlands.SubTor.Torus
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lattices and characters of tori

Proofs for the `TorusTheory` interface.
-/

open Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace Real
open Complex (I)

noncomputable section
namespace OAI.LieTheory.Langlands.SubTor

open MeasureTheory.Langlands NumberTheory.Langlands

public section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G] (T : SubTor G)

lemma aux_coe_exp (x : T.h) : (T.exp x : G) = LieAlg.exp x.val :=
  Classical.epsilon_spec (p := fun t : T.S ↦ t.val = LieAlg.exp x.val)
    ⟨⟨_, LieAlg.exp_mem x.prop⟩, rfl⟩

lemma aux_exp_zero : T.exp 0 = 1 :=
  Subtype.ext (by rw [T.aux_coe_exp]; exact LieAlg.exp_zero)

lemma aux_lie_zero {x y : LieAlg G} (hx : x ∈ T.h) (hy : y ∈ T.h) : ⁅x, y⁆ = 0 := by
  rw [LieAlg.lie_eq_zero_iff]
  intro t
  rw [LieAlg.Ad_eq_iff_commute]
  intro s
  let a : T.S := ⟨_, LieAlg.mem_tangent_iff.mp hx t⟩
  let b : T.S := ⟨_, LieAlg.mem_tangent_iff.mp hy s⟩
  exact congrArg Subtype.val (mul_comm a b)

lemma aux_exp_add (x y : T.h) : T.exp (x + y) = T.exp x * T.exp y := by
  apply Subtype.ext
  rw [T.aux_coe_exp, Subgroup.coe_mul, T.aux_coe_exp, T.aux_coe_exp]
  exact LieAlg.exp_add_of_commute (T.aux_lie_zero x.prop y.prop)

lemma aux_exp_neg (x : T.h) : T.exp (-x) = (T.exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← T.aux_exp_add, neg_add_cancel, T.aux_exp_zero])

lemma aux_continuous_exp : Continuous T.exp := by
  rw [continuous_induced_rng]
  simp_rw [Function.comp_def, T.aux_coe_exp]
  exact LieAlg.continuous_exp.comp continuous_subtype_val

private def expHom : Multiplicative T.h →ₜ* T.S where
  toFun x := T.exp x.toAdd
  map_one' := T.aux_exp_zero
  map_mul' _ _ := T.aux_exp_add _ _
  continuous_toFun := T.aux_continuous_exp

lemma aux_exp_tangent (x : LieAlg T.S) :
    T.exp (LieAlg.tangentEquiv T.S x) = LieAlg.exp x := by
  apply Subtype.ext
  erw [T.aux_coe_exp]
  exact LieAlg.exp_map T.S.subtypeₜ x

lemma aux_exp_surjective : Surjective T.exp := by
  have h : ⊤ ≤ T.expHom.range := by
    rw [← LieAlg.generated_exp_eq_top, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨.ofAdd _, T.aux_exp_tangent x⟩
  exact fun s ↦ h (show s ∈ (⊤ : Subgroup T.S) from trivial)
lemma aux_isOpenMap_exp : IsOpenMap T.exp :=
  T.expHom.toMonoidHom.isOpenMap_of_sigmaCompact T.aux_exp_surjective T.expHom.continuous

lemma aux_mem_Y {y : T.h} : y ∈ T.Y ↔ T.exp ((2 * π) • y) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => rw [smul_zero, T.aux_exp_zero]
  | add _ _ _ _ hx hy => rw [smul_add, T.aux_exp_add, hx, hy, mul_one]
  | smul n x _ hx =>
    rw [smul_comm]
    exact (map_zpow T.expHom (.ofAdd ((2 * π) • x)) n).trans (by
      change (T.exp ((2 * π) • x)) ^ n = 1
      rw [hx, one_zpow])

omit [IsCompactLie G] in
lemma aux_mem_X {m : T.h} :
    m ∈ T.X ↔ ∀ y ∈ T.Y, ∃ n : ℤ, ⟪m, y⟫ = n := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h y hy
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by rw [inner_add_left, hn, hk, Int.cast_add]⟩
  | smul n x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨n * k, by rw [← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left, hk, Int.cast_mul]⟩

lemma aux_discreteTopology_Y : DiscreteTopology T.Y := by
  refine discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.mpr ?_)
  rintro _ rfl
  have h : Tendsto (fun y : T.Y ↦ ((2 * π) • y.val).val) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun y : T.Y ↦ ((2 * π) • y.val).val) := by fun_prop
    simpa using c.tendsto (0 : T.Y)
  filter_upwards [h.eventually LieAlg.eventually_log_exp] with y hy
  rw [← T.aux_coe_exp, T.aux_mem_Y.mp y.prop, Subgroup.coe_one, LieAlg.log_one] at hy
  have : (2 * π) • y.val = 0 := Subtype.ext hy.symm
  exact Subtype.ext ((smul_eq_zero.mp this).resolve_left (by positivity))

private def phase (m x : T.h) := Complex.exp (⟪m, x⟫ * I)

omit [IsCompactLie G] in
private lemma phase_period (m y : T.h) :
    phase T m ((2 * π) • y) = 1 ↔ ∃ n : ℤ, ⟪m, y⟫ = n := by
  rw [phase, real_inner_smul_right, Complex.exp_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  rw [← mul_assoc, mul_left_inj' Complex.I_ne_zero, mul_comm (n : ℂ)]
  norm_cast
  exact mul_right_inj' (by positivity)

private lemma phase_eq {m : T.h} (hm : m ∈ T.X) {x y : T.h}
    (he : T.exp x = T.exp y) : phase T m x = phase T m y := by
  obtain ⟨z, hz⟩ : ∃ z : T.h, (2 * π) • z = x + -y :=
    ⟨_, smul_inv_smul₀ (by positivity) _⟩
  have hz' : z ∈ T.Y := T.aux_mem_Y.mpr (by
    rw [hz, T.aux_exp_add, T.aux_exp_neg, he, mul_inv_cancel])
  have h := (phase_period T m z).mpr (T.aux_mem_X.mp hm z hz')
  rw [hz, ← sub_eq_add_neg, phase, inner_sub_right, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact h

lemma aux_char_exp {m : T.h} (hm : m ∈ T.X) :
    ∀ x, T.char m (T.exp x) = Complex.exp (⟪m, x⟫ * I) := by
  choose j hj using T.aux_exp_surjective
  let f (s : T.S) := phase T m (j s)
  have hf x : f (T.exp x) = phase T m x := phase_eq T hm (hj _)
  have q := T.aux_isOpenMap_exp.isQuotientMap T.aux_continuous_exp T.aux_exp_surjective
  have hc : Continuous f := by
    rw [q.continuous_iff]
    simp_rw [comp_def, hf, phase]
    fun_prop
  have hm' (s t) : f (s * t) = f s * f t := by
    obtain ⟨x, rfl⟩ := T.aux_exp_surjective s
    obtain ⟨y, rfl⟩ := T.aux_exp_surjective t
    rw [← T.aux_exp_add, hf, hf, hf, phase, inner_add_right, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    rfl
  have ho : f 1 = 1 := by rw [← T.aux_exp_zero, hf]; simp [phase]
  exact Classical.epsilon_spec (p := fun χ : T.S →ₜ* ℂ ↦ ∀ x,
    χ (T.exp x) = phase T m x) ⟨⟨⟨⟨f, ho⟩, hm'⟩, hc⟩, hf⟩

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma exists_weight (f : T.S →ₜ* ℂ) :
    ∃ m : T.X, T.char m.val = f := by
  let f' : T.S →ₜ* ℂˣ :=
    ⟨f.toMonoidHom.toHomUnits,
      Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr f.continuous⟩
  let D : T.h →ₗ[ℝ] ℂ :=
    (LieAlg.equivUnits ℂ).toLinearEquiv.toLinearMap ∘ₗ (LieAlg.map f').toLinearMap ∘ₗ
      (LieAlg.tangentEquiv T.S).symm.toLinearEquiv.toLinearMap
  have hd (x) : f (T.exp x) = Complex.exp (D x) := by
    let y := (LieAlg.tangentEquiv T.S).symm x
    have he : T.exp x = LieAlg.exp y :=
      (congrArg T.exp ((LieAlg.tangentEquiv T.S).apply_symm_apply x).symm).trans
        (T.aux_exp_tangent y)
    rw [he]
    change (f' _).val = _
    rw [← LieAlg.exp_map, LieAlg.exp_units, Complex.exp_eq_exp_ℂ]
    rfl
  have hle x : (D x).re ≤ 0 := by
    obtain ⟨b, hb⟩ := (isCompact_range f.continuous.norm).bddAbove
    by_contra! hn
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (Real.one_lt_exp_iff.mpr hn)
    apply hn.not_ge
    simpa [hd, Complex.norm_exp] using hb (Set.mem_range_self ((T.exp x) ^ n))
  obtain ⟨m, hm⟩ := (InnerProductSpace.toDual ℝ T.h).surjective
    ((Complex.imLm.comp D).toContinuousLinearMap)
  have hf x : phase T m x = f (T.exp x) := by
    rw [hd, phase, ← InnerProductSpace.toDual_apply_apply, hm]
    have he : (D x).re = 0 := le_antisymm (hle x) (by simpa using hle (-x))
    apply congrArg Complex.exp
    simpa [he] using Complex.re_add_im (D x)
  have hm' : m ∈ T.X := T.aux_mem_X.mpr fun y hy ↦
    (phase_period T m y).mp (by rw [hf, T.aux_mem_Y.mp hy, map_one])
  refine ⟨⟨m, hm'⟩, ContinuousMonoidHom.ext fun t ↦ ?_⟩
  obtain ⟨x, rfl⟩ := T.aux_exp_surjective t
  exact (T.aux_char_exp hm' x).trans (hf x)

omit [IsCompactLie G] in
private lemma phase_minus_one {m : T.h} (hm : m ≠ 0) :
    ∃ x, ⟪m, x⟫ = π ∧ phase T m x = -1 := by
  have he : ⟪m, (π / ⟪m, m⟫) • m⟫ = π := by
    rw [real_inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.mpr hm).ne']
  exact ⟨_, he, by rw [phase, he, Complex.exp_pi_mul_I]⟩

lemma aux_bijective_char : Bijective (fun m : T.X ↦ T.char m.val) := by
  refine ⟨?_, exists_weight T⟩
  rintro ⟨m, hm⟩ ⟨n, hn⟩ (h : T.char _ = T.char _)
  apply Subtype.ext
  change m = n
  by_contra he
  obtain ⟨x, -, hx⟩ := phase_minus_one T (sub_ne_zero.mpr he)
  rw [phase, inner_sub_left, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    ← T.aux_char_exp hm, h, T.aux_char_exp hn, div_self (Complex.exp_ne_zero _)] at hx
  norm_num at hx

lemma aux_discreteTopology_X : DiscreteTopology T.X := by
  have hc : Continuous (fun p : T.X × T.S ↦ T.char p.1.val p.2) := by
    let F (p : T.X × T.h) := (p.1, T.exp p.2)
    have hf : IsQuotientMap F :=
      (IsOpenMap.id.prodMap T.aux_isOpenMap_exp).isQuotientMap
        (continuous_id.prodMap T.aux_continuous_exp)
        (surjective_id.prodMap T.aux_exp_surjective)
    rw [hf.continuous_iff]
    change Continuous (fun p : T.X × T.h ↦ T.char p.1.val (T.exp p.2))
    have e (p : T.X × T.h) := T.aux_char_exp p.1.prop p.2
    simp_rw [e]
    fun_prop
  have cs := isClosedMap_fst_of_compactSpace _ (isClosed_eq hc (continuous_const (y := -1)))
  have eq : Prod.fst '' {p : T.X × T.S | T.char p.1.val p.2 = -1} = {0}ᶜ := by
    ext m
    constructor
    · rintro ⟨⟨m, t⟩, (h : T.char _ _ = _), rfl⟩ (he : m = 0)
      subst m
      obtain ⟨x, rfl⟩ := T.aux_exp_surjective t
      change T.char 0 (T.exp x) = -1 at h
      rw [T.aux_char_exp T.X.zero_mem, inner_zero_left] at h
      norm_num at h
    · intro he
      obtain ⟨x, -, hx⟩ := phase_minus_one T (m := m.val) (fun h ↦ he (Subtype.ext h))
      exact ⟨(m, T.exp x), (T.aux_char_exp m.prop x).trans hx, rfl⟩
  rw [eq, isClosed_compl_iff] at cs
  exact discreteTopology_of_isOpen_singleton_zero cs

omit [IsCompactLie G] in
private lemma span_of_dual (A B : Submodule ℤ T.h) [DiscreteTopology B]
    (h : ∀ x : T.h, (∀ y ∈ A, ⟪y, x⟫ = 0) → x ∈ B) :
    Submodule.span ℝ (A : Set T.h) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine bot_unique fun x hx ↦ ?_
  have hm (t : ℝ) : t • x ∈ B :=
    h _ fun y hy ↦ by rw [real_inner_smul_right, hx y (Submodule.subset_span hy), mul_zero]
  have hc : Continuous (fun t ↦ (⟨_, hm t⟩ : B)) := by fun_prop
  simpa using congrArg Subtype.val ((isPreconnected_range hc).subsingleton
    (Set.mem_range_self 1) (Set.mem_range_self 0))

private lemma char_separate {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {x : K} (hx : x ≠ 1) : ∃ χ : K →ₜ* ℂ, χ x ≠ 1 := by
  obtain ⟨X, hX⟩ := exists_udual_separates hx
  let i : Fin X.dim := ⟨0, X.dim_pos⟩
  have h g : X.ρ g = X.ρ g i i • 1 := by
    obtain ⟨c, hc⟩ := X.scalar_of_commute (X.ρ g) fun g' ↦ by
      rw [← map_mul, ← map_mul, mul_comm g]
    rw [hc]; simp
  let χ : K →ₜ* ℂ :=
    { toFun g := X.ρ g i i
      map_one' := by simp
      map_mul' g g' := by rw [map_mul, h g, smul_mul_assoc, one_mul]; simp
      continuous_toFun := (X.coeff i i).continuous }
  refine ⟨χ, fun (e : X.ρ x i i = 1) ↦ hX ?_⟩
  rw [h x, e, one_smul, map_one]

lemma aux_mem_Y_dual {y : T.h} :
    y ∈ T.Y ↔ ∀ m ∈ T.X, ∃ n : ℤ, ⟪m, y⟫ = n := by
  refine ⟨fun hy m hm ↦ T.aux_mem_X.mp hm y hy, fun hy ↦ T.aux_mem_Y.mpr ?_⟩
  by_contra he
  obtain ⟨χ, hχ⟩ := char_separate he
  obtain ⟨m, rfl⟩ := T.aux_bijective_char.surjective χ
  exact hχ ((T.aux_char_exp m.prop _).trans ((phase_period T _ _).mpr (hy _ m.prop)))

lemma aux_span_X : Submodule.span ℝ (T.X : Set T.h) = ⊤ := by
  have := T.aux_discreteTopology_Y
  exact span_of_dual T T.X T.Y fun _ h ↦ T.aux_mem_Y_dual.mpr fun _ hm ↦
    ⟨0, by rw [h _ hm, Int.cast_zero]⟩

lemma aux_span_Y : Submodule.span ℝ (T.Y : Set T.h) = ⊤ := by
  have := T.aux_discreteTopology_X
  exact span_of_dual T T.Y T.X fun _ h ↦ T.aux_mem_X.mpr fun _ hy ↦
    ⟨0, by rw [real_inner_comm, h _ hy, Int.cast_zero]⟩

private lemma aux_char_zero (t : T.S) : T.char 0 t = 1 := by
  obtain ⟨x, rfl⟩ := T.aux_exp_surjective t
  rw [T.aux_char_exp T.X.zero_mem, inner_zero_left, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]

private lemma aux_char_nontrivial {m : T.h} (hm : m ∈ T.X) (h : ∀ t, T.char m t = 1) :
    m = 0 := congrArg Subtype.val (show (⟨m, hm⟩ : T.X) = 0 from
  T.aux_bijective_char.injective (ContinuousMonoidHom.ext fun t ↦
    (h t).trans (T.aux_char_zero t).symm))

lemma aux_dense_zpow_iff (t : T.S) :
    DenseRange (fun n : ℤ ↦ t ^ n) ↔ ∀ m ∈ T.X, m ≠ 0 → T.char m t ≠ 1 := by
  constructor
  · intro hd m hm hne he
    refine hne (aux_char_nontrivial T hm ?_)
    intro s
    exact hd.induction_on s (isClosed_eq (T.char m).continuous continuous_const)
      (fun n ↦ (T.char m).toMonoidHom.ker.zpow_mem he n)
  · intro h s
    let H := (Subgroup.zpowers t).topologicalClosure
    have hc : IsClosed (H : Set T.S) := isClosed_closure
    let q : T.S →ₜ* T.S ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    have he x : q x = 1 ↔ x ∈ H := QuotientGroup.eq_one_iff x
    change s ∈ H
    by_contra hn
    obtain ⟨χ, hχ⟩ := char_separate (mt (he _).mp hn)
    obtain ⟨⟨m, hm⟩, (e : T.char m = _)⟩ := T.aux_bijective_char.surjective (χ.comp q)
    have hqt := (he t).mpr (subset_closure (Subgroup.mem_zpowers t))
    apply h m hm
    · rintro rfl
      exact hχ (by change χ.comp q s = _; rw [← e, aux_char_zero])
    · rw [e]
      change χ (q t) = _
      rw [hqt, map_one]

open MeasureTheory.Measure

lemma aux_ae_dense_zpow [MeasurableSpace G] [BorelSpace G] :
    ∀ᵐ t ∂haarProb T.S, DenseRange (fun n : ℤ ↦ t ^ n) := by
  have := T.aux_discreteTopology_X
  have : Countable T.X := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  suffices ∀ᵐ t ∂haarProb T.S, ∀ m : T.X, m.val ≠ 0 → T.char m.val t ≠ 1 from
    this.mono fun t h ↦ (T.aux_dense_zpow_iff t).mpr fun m hm ↦ h ⟨m, hm⟩
  refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hm ↦ ?_
  simp only [ae_iff, not_not, ne_eq]
  let H := (T.char m.val).toMonoidHom.ker
  have hc : IsClosed (H : Set T.S) := isClosed_eq (T.char m.val).continuous continuous_const
  by_contra ne
  have ho : IsOpen (H : Set T.S) := by
    refine H.isOpen_of_mem_nhds (mem_of_superset (div_mem_nhds_one_of_haar_pos (haarProb T.S)
      _ hc.measurableSet (pos_iff_ne_zero.mpr ne)) ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact H.div_mem hx hy
  have hall := isPreconnected_univ.subset_isClopen ⟨hc, ho⟩ ⟨1, trivial, H.one_mem⟩
  exact hm (aux_char_nontrivial T m.prop fun t ↦ hall (Set.mem_univ t))

lemma aux_exists_dense_zpow : ∃ t : T.S, DenseRange (fun n : ℤ ↦ t ^ n) := by
  borelize G
  exact T.aux_ae_dense_zpow.exists

end
end OAI.LieTheory.Langlands.SubTor
