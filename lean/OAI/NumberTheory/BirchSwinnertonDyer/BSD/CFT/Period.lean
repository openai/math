module
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Haar measure on a covering group and periodization. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter MeasureTheory

private theorem exists_section_aux {A B : Type} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [Nonempty A] [SecondCountableTopology A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    {q : A → B} (h : Function.Surjective q) (o : IsOpenMap q)
    (loc : ∀ x, ∃ U ∈ 𝓝 x, Set.InjOn q U) :
    ∃ s, (∀ x, q (s x) = x) ∧ Measurable s := by
  classical
  choose U uh ui using loc
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (uh x)⟩)
  have cover (b : B) : ∃ n, b ∈ q '' interior (U (a n)) := by
    obtain ⟨x,rfl⟩ := h b
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ha (Set.mem_univ x))
    exact ⟨n,x,hn,rfl⟩
  let f := fun b => Nat.find (cover b)
  have fm : Measurable f := measurable_find cover fun _ => (o _ isOpen_interior).measurableSet
  choose s hs se using fun b => Nat.find_spec (cover b)
  refine ⟨s,se,measurable_of_isOpen fun V v => ?_⟩
  have : s ⁻¹' V = ⋃ n, (f ⁻¹' {n}) ∩ q '' (interior (U (a n)) ∩ V) := by
    ext b
    rw [Set.mem_iUnion]
    refine ⟨fun hb => ⟨_, rfl, s b, ⟨hs b,hb⟩, se b⟩, ?_⟩
    rintro ⟨n,e,x,⟨hx,hv⟩,xb⟩
    change f b = n at e
    subst n
    change s b ∈ V
    exact (ui _ (interior_subset hx) (interior_subset (hs b)) (xb.trans (se b).symm)) ▸ hv
  rw [this]
  exact MeasurableSet.iUnion fun _ => (fm (measurableSet_singleton _)).inter
    (o _ (isOpen_interior.inter v)).measurableSet

variable {A B K : Type}

@[expose] def Unfold [MeasurableSpace A] [MeasurableSpace B]
    (q : A → B) (act : A → K → A) (μ : Measure A) (ν : Measure B) : Prop :=
  ∀ f : A → ℂ, Integrable f μ →
    (∀ᵐ y ∂ν, ∀ x, q x = y → Summable (fun k => ‖f (act x k)‖)) ∧
    ∃ F : B → ℂ, Integrable F ν ∧ (∀ x, F (q x) = ∑' k, f (act x k)) ∧
      ∫ x, f x ∂μ = ∫ y, F y ∂ν

section
variable [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [LocallyCompactSpace B] [Countable K]

open scoped ENNReal

theorem exists_unfold_add [AddCommGroup A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [IsTopologicalAddGroup B] [AddCommGroup K]
    (ν : Measure B) [ν.IsAddHaarMeasure]
    (i : K →+ A) (q : A →+ B) (hq : IsOpenQuotientMap q)
    (hi : i.range = q.ker) (hd : ∃ U ∈ 𝓝 0, ∀ k, i k ∈ U → k = 0) :
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧ Unfold q (fun x k => x + i k) μ ν := by
  obtain ⟨U,hU,d⟩ := hd
  have loc (x : A) : ∃ V ∈ 𝓝 x, Set.InjOn q V := by
    have hv : (fun z : A × A => z.1-z.2) ⁻¹' U ∈ 𝓝 (x,x) :=
      (continuous_fst.sub continuous_snd).continuousAt (by simpa)
    rw [nhds_prod_eq] at hv
    obtain ⟨V,hV,v⟩ := mem_prod_same_iff.mp hv
    refine ⟨V,hV,fun a ha b hb e => ?_⟩
    have : a-b ∈ i.range := by rw [hi]; simp [e]
    obtain ⟨k,h⟩ := this
    rw [← sub_eq_zero, ← h, d k (h.symm ▸ show a-b ∈ U from v (a := (a,b)) ⟨ha,hb⟩), map_zero]
  obtain ⟨s,p,ms⟩ := exists_section_aux hq.surjective hq.isOpenMap loc
  have qi (k : K) : q (i k) = 0 :=
    show i k ∈ q.ker by rw [← hi]; exact ⟨k,rfl⟩
  have shift (x y : A) (e : q x = q y) :
      ∃ k, ∀ j, x + i j = y + i (k + j) := by
    have : x - y ∈ i.range := by rw [hi]; simp [e]
    obtain ⟨k,h⟩ := this
    exact ⟨k,fun j => by rw [map_add,h,← add_assoc,add_sub_cancel]⟩
  let : MeasurableSpace K := ⊤
  have : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  let r := fun z : B × K => s z.1 + i z.2
  have mr : Measurable r :=
    (ms.comp measurable_fst).add ((measurable_of_countable i).comp measurable_snd)
  let μ := (ν.prod Measure.count).map r
  have val (V : Set A) (hV : MeasurableSet V) : μ V =
      ∫⁻ y, ∑' k, V.indicator (fun _ => (1:ℝ≥0∞)) (s y + i k) ∂ν := by
    have h : Measurable (V.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hV
    unfold μ
    rw [← lintegral_indicator_one hV, lintegral_map h mr, lintegral_prod]
    swap; exact (h.comp mr).aemeasurable
    simp only [lintegral_count]
    rfl
  have : μ.IsAddLeftInvariant := by
    constructor; intro x; ext V hV
    have mx : Measurable (x + ·) := measurable_const.add measurable_id'
    rw [Measure.map_apply mx hV, val _ (mx hV), val _ hV]
    nth_rw 2 [← lintegral_add_left_eq_self _ (q x)]
    congr 1; funext y
    obtain ⟨k,h⟩ := shift (x + s y) (s (q x + y)) (by rw [p,map_add,p])
    rw [← Equiv.tsum_eq (Equiv.addLeft k) (fun j => V.indicator _ (s _ + i j))]
    refine tsum_congr fun j => ?_
    rw [← show x + (s y + i j) = s (q x + y) + i ((Equiv.addLeft k) j) by rw [← add_assoc,h]; rfl]
    rfl
  have sheet (V : Set A) (o : IsOpen V) (u : Set.InjOn q V) :
      μ V = ν (q '' V) := by
    rw [val V o.measurableSet, ← lintegral_indicator_one (hq.isOpenMap _ o).measurableSet]
    congr 1; funext y
    have l (j) : q (s y + i j) = y := by rw [map_add, p, qi, add_zero]
    by_cases h : y ∈ q '' V
    · rw [Set.indicator_of_mem h]
      obtain ⟨x,hx,e⟩ := h
      obtain ⟨k,hk⟩ := shift x (s y) (e.trans (p y).symm)
      have a : s y + i k ∈ V := by simpa [← show x = _ by simpa using hk 0] using hx
      rw [tsum_eq_single k, Set.indicator_of_mem a]; rfl
      intro j h
      apply Set.indicator_of_notMem
      intro b
      have eq := add_left_cancel (u b a ((l _).trans (l _).symm))
      apply h
      rw [← sub_eq_zero]
      apply d; simpa [eq] using mem_of_mem_nhds hU
    · rw [Set.indicator_of_notMem h]
      exact (tsum_congr (fun j => Set.indicator_of_notMem (fun hx => h ⟨_,hx,l j⟩) _)).trans
        tsum_zero
  have basis (x : A) {W} (hW : W ∈ 𝓝 x) :
      ∃ V ∈ 𝓝 x, V ⊆ W ∧ 0 < μ V ∧ μ V < ∞ := by
    obtain ⟨L,hL,v⟩ := loc x
    obtain ⟨K,c,k⟩ := exists_compact_mem_nhds (q x)
    obtain ⟨V,sub,o,h⟩ := mem_nhds_iff.mp (inter_mem hW
      (inter_mem hL (hq.continuous.continuousAt k)))
    refine ⟨V,o.mem_nhds h,fun y hy => (sub hy).1, ?_⟩
    rw [sheet V o (v.mono fun y hy => (sub hy).2.1)]
    exact ⟨ν.measure_pos_of_mem_nhds ((hq.isOpenMap V o).mem_nhds ⟨x,h,rfl⟩),
      (measure_mono (Set.image_subset_iff.mpr fun y hy => (sub hy).2.2)).trans_lt c.measure_lt_top⟩
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => by obtain ⟨V,hV,_,_,m⟩ := basis x univ_mem; exact ⟨V,hV,m⟩⟩
  have : μ.IsOpenPosMeasure := by
    constructor
    rintro W o ⟨x,h⟩
    obtain ⟨V,_,s,m,_⟩ := basis x (o.mem_nhds h)
    exact (m.trans_le (measure_mono s)).ne'
  refine ⟨μ, ⟨⟩, fun f hf => ?_⟩
  have g := (show Integrable f ((ν.prod Measure.count).map r) from hf).comp_measurable mr
  let F := fun y => ∑' k, f (s y + i k)
  have ae := g.prod_right_ae
  constructor
  · filter_upwards [ae] with y hy x hx
    obtain ⟨k,h⟩ := shift x (s y) (hx.trans (p y).symm)
    exact ((Equiv.addLeft k).summable_iff.mpr (integrable_count_iff.mp hy)).congr
      fun j => by rw [h]; rfl
  have eq : (fun y => ∫ k, f (r (y,k)) ∂Measure.count) =ᵐ[ν] F := by
    filter_upwards [ae] with y hy
    change ∫ k, f (s y + i k) ∂Measure.count = F y
    rw [integral_countable]
    · simp [F, Measure.real]
    · exact hy
  refine ⟨F, g.integral_prod_left.congr eq, fun x => ?_, ?_⟩
  · obtain ⟨k,h⟩ := shift x (s (q x)) (p _).symm
    exact ((Equiv.addLeft k).tsum_eq _).symm.trans
      (tsum_congr (fun j => congrArg f (h j).symm))
  · unfold μ
    rw [integral_map mr.aemeasurable hf.aestronglyMeasurable, integral_prod (fun x => f (r x)) g]
    exact integral_congr_ae eq

theorem exists_unfold_mul [CommGroup A] [IsTopologicalGroup A]
    [CommGroup B] [IsTopologicalGroup B] [CommGroup K]
    (ν : Measure B) [ν.IsHaarMeasure]
    (i : K →* A) (q : A →* B) (hq : IsOpenQuotientMap q)
    (hi : i.range = q.ker) (hd : ∃ U ∈ 𝓝 1, ∀ k, i k ∈ U → k = 1) :
    ∃ μ : Measure A, μ.IsHaarMeasure ∧ Unfold q (fun x k => x * i k) μ ν := by
  let _ : AddCommGroup A := inferInstanceAs (AddCommGroup (Additive A))
  let _ : AddCommGroup B := inferInstanceAs (AddCommGroup (Additive B))
  let _ : AddCommGroup K := inferInstanceAs (AddCommGroup (Additive K))
  have : IsTopologicalAddGroup A := inferInstanceAs (IsTopologicalAddGroup (Additive A))
  have : IsTopologicalAddGroup B := inferInstanceAs (IsTopologicalAddGroup (Additive B))
  have : ν.IsAddHaarMeasure := {
    map_add_left_eq_self := Measure.IsMulLeftInvariant.map_mul_left_eq_self }
  let ia : K →+ A := i.toAdditive
  let qa : A →+ B := q.toAdditive
  obtain ⟨μ,h,e⟩ := exists_unfold_add ν ia qa hq
    (SetLike.ext fun x => SetLike.ext_iff.mp hi x) hd
  exact ⟨μ, {map_mul_left_eq_self := Measure.IsAddLeftInvariant.map_add_left_eq_self}, e⟩

end

section Inversion

variable [AddCommGroup K] [AddCommGroup B] [TopologicalSpace B]

structure DualTable (K B : Type) [AddCommGroup K] [AddCommGroup B] [TopologicalSpace B] where
  χ : K → C(B, ℂ)
  norm : ∀ k x, ‖χ k x‖ = 1
  right : ∀ k x y, χ k (x + y) = χ k x * χ k y
  left : ∀ k l, χ (k+l) = χ k * χ l
  separates : ∀ x y, x ≠ y → ∃ k, χ k x ≠ χ k y
  inj : Function.Injective χ

namespace DualTable

variable (D : DualTable K B)

theorem ne (k : K) (x : B) : D.χ k x ≠ 0 := norm_pos_iff.mp (by rw [D.norm]; exact one_pos)
theorem at_zero (k : K) : D.χ k 0 = 1 := by
  apply mul_left_cancel₀ (D.ne k 0)
  rw [← D.right, zero_add, mul_one]
theorem zero : D.χ 0 = 1 := by
  ext x
  have := D.left 0 0
  apply mul_left_cancel₀ (D.ne 0 x)
  change (D.χ 0 * D.χ 0) x = D.χ 0 x * 1
  rw [← this, zero_add, mul_one]
theorem star_χ (k : K) : star (D.χ k) = D.χ (-k) := by
  ext x
  apply mul_left_cancel₀ (D.ne k x)
  rw [ContinuousMap.star_apply, Complex.star_def, Complex.mul_conj,
    ← ContinuousMap.mul_apply, ← D.left, add_neg_cancel, zero]
  simp [Complex.normSq_eq_norm_sq, D.norm]

variable [CompactSpace B]

open Algebra in
-- As in mathlib Analysis/Fourier/AddCircle.
private theorem dense : Dense (Submodule.span ℂ (Set.range D.χ) : Set C(B,ℂ)) := by
  let M : Submonoid C(B,ℂ) := {
    carrier := Set.range D.χ
    one_mem' := ⟨0,D.zero⟩
    mul_mem' := by rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩; exact ⟨_,D.left k l⟩ }
  let S : StarSubalgebra ℂ C(B,ℂ) := {
    adjoin ℂ (M : Set C(B,ℂ)) with
    star_mem' := by
      change adjoin ℂ (M : Set C(B,ℂ)) ≤ star (adjoin ℂ (M : Set C(B,ℂ)))
      refine adjoin_le ?_
      rintro _ ⟨k,rfl⟩
      exact subset_adjoin ⟨_,(D.star_χ k).symm⟩ }
  have sep : S.SeparatesPoints := by
    intro x y h
    obtain ⟨k,hk⟩ := D.separates x y h
    exact ⟨_, ⟨_, subset_adjoin ⟨k,rfl⟩, rfl⟩, hk⟩
  have e : S.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range D.χ) := by
    change (adjoin ℂ (M : Set C(B,ℂ))).toSubmodule = _
    rw [adjoin_eq_span, M.closure_eq]
    rfl
  rw [← e]
  intro x
  change x ∈ S.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S sep]
  trivial

theorem invert [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (F : C(B,ℂ)) (c : K → ℂ)
    (coef : ∀ k, c k = ∫ x, F x * D.χ k x ∂ν) (h : Summable fun k => ‖c k‖) :
    F 0 = ∑' k, c k := by
  have int (f : C(B,ℂ)) : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let i : C(B,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, f x ∂ν
    map_add' f g := integral_add (int f) (int g)
    map_smul' z f := integral_const_mul z f }
  let j := i.mkContinuous 1 (fun f => by
    change ‖∫ x, f x ∂ν‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (Eventually.of_forall f.norm_coe_le_norm))
  let p (f : C(B,ℂ)) := j.comp (ContinuousLinearMap.mul ℂ _ f)
  have lin (f g) : p f g = j (f*g) := rfl
  have sym (f g) : p f g = p g f := by rw [lin, lin, mul_comm]
  have ortho (k : K) (hk : k ≠ 0) : j (D.χ k) = 0 := by
    by_contra ne
    apply hk; apply D.inj; rw [D.zero]
    ext x
    apply mul_right_cancel₀ ne
    change D.χ k x * ∫ y, D.χ k y ∂ν = 1 * ∫ y, D.χ k y ∂ν
    rw [← integral_const_mul, one_mul]
    simp_rw [← D.right]
    exact integral_add_left_eq_self _ _
  let G := ∑' k, c k • D.χ (-k)
  have s : Summable (fun k => c k • D.χ (-k)) := by
    apply h.of_norm_bounded
    intro k
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((D.χ _).norm_le zero_le_one).mpr fun _ => (D.norm ..).le)
  have e : p (F - G) = 0 := ContinuousLinearMap.ext_on D.dense (by
    rintro _ ⟨k,rfl⟩
    rw [sym, map_sub, zero_apply, sub_eq_zero, sym _ F]
    change p F (D.χ k) = p (D.χ k) (∑' l, c l • D.χ (-l))
    rw [ContinuousLinearMap.map_tsum _ s, tsum_eq_single k]
    · rw [map_smul, lin (D.χ k), ← D.left, add_neg_cancel, D.zero,
        show j 1 = 1 from by change (∫ _ : B, (1:ℂ) ∂ν) = 1; simp]
      rw [smul_eq_mul, mul_one]
      exact (coef k).symm
    · intro l h
      rw [map_smul, lin, ← D.left, ← sub_eq_add_neg, ortho _ (sub_ne_zero.mpr (Ne.symm h)), smul_zero])
  let H := F-G
  have cn : Continuous (fun x => ‖H x‖^2) := by fun_prop
  have en : (fun x => ‖H x‖^2) = 0 := by
    rw [← cn.ae_eq_iff_eq ν (g := 0) continuous_const,
      ← integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖H x‖)
        (cn.integrable_of_hasCompactSupport (.of_compactSpace _))]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero]
    have eh : (∫ x, H x * star (H x) ∂ν) = 0 := DFunLike.congr_fun e (star H)
    simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using eh
  have h0 : F 0 = G 0 := by simpa [H,sub_eq_zero] using congrFun en 0
  rw [h0]
  change ContinuousMap.evalCLM ℂ 0 (∑' k, c k • D.χ (-k)) = _
  rw [ContinuousLinearMap.map_tsum _ s]
  refine tsum_congr fun k => ?_
  change c k • D.χ (-k) 0 = _
  rw [D.at_zero, smul_eq_mul, mul_one]

end DualTable
end Inversion

variable [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A]
  [AddCommGroup B] [TopologicalSpace B] [MeasurableSpace B]
  {q : A →+ B} {i : K → A}
  {μ : Measure A} {ν : Measure B}

/-- Domination of local translates by a fixed integrable function. -/
@[expose] def Majorized (f : A → ℂ) (μ : Measure A) : Prop :=
  Continuous f ∧ ∃ g : A → ℂ, Integrable g μ ∧ ∃ U ∈ 𝓝 (0 : A),
    ∀ x y : A, x - y ∈ U → ‖f x‖ ≤ ‖g y‖

theorem Unfold.tsum [ν.IsOpenPosMeasure]
    (h : Unfold q (fun x k => x + i k) μ ν)
    (hq : IsOpenQuotientMap q)
    {f : A → ℂ} (hf : Majorized f μ) :
    (∀ x, Summable (fun k => ‖f (x+i k)‖)) ∧
    Continuous (fun x => ∑' k, f (x+i k)) := by
  rw [continuous_iff_continuousAt, ← forall_and]
  intro x
  obtain ⟨cf,g,ig,U,o,dom⟩ := hf
  have hu : (fun z : A × A => z.1-z.2) ⁻¹' U ∈ 𝓝 (x,x) :=
    (continuous_fst.sub continuous_snd).continuousAt (by simpa)
  rw [nhds_prod_eq] at hu
  obtain ⟨V,hV,v⟩ := mem_prod_same_iff.mp hu
  have de := (Measure.dense_of_ae (h g ig).1).preimage hq.isOpenMap
  obtain ⟨y,hy,ey⟩ := mem_closure_iff_nhds.mp (de x) V hV
  have s : Summable (fun k => ‖g (y + i k)‖) := ey y rfl
  have le (k z) (hz : z ∈ V) : ‖f (z+i k)‖ ≤ ‖g (y+i k)‖ := by
    apply dom
    rw [add_sub_add_right_eq_sub]
    exact v (a := (z,y)) ⟨hz,hy⟩
  refine ⟨s.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => le k x (mem_of_mem_nhds hV)),
    (continuousOn_tsum (f := fun k z => f (z+i k)) (fun k => ?_) s le).continuousAt hV⟩
  exact (cf.comp (continuous_id.add continuous_const)).continuousOn

theorem Unfold.poisson [AddCommGroup K]
    [BorelSpace B] [CompactSpace B] [IsTopologicalAddGroup B]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] [BorelSpace A]
    (h : Unfold q (fun x k => x + i k) μ ν)
    (hq : IsOpenQuotientMap q)
    (hi : ∀ k, q (i k) = 0)
    (D : DualTable K B)
    {f : A → ℂ} (hf : Majorized f μ)
    (c : K → ℂ) (hs : Summable fun k => ‖c k‖)
    (hc : ∀ k, c k = ∫ x, f x * D.χ k (q x) ∂μ) :
    ∑' k, f (i k) = ∑' k, c k := by
  have int : Integrable f μ := by
    obtain ⟨cf,g,ig,U,o,dom⟩ := hf
    exact ig.mono cf.aestronglyMeasurable (.of_forall fun x => dom x x (by simpa using mem_of_mem_nhds o))
  obtain ⟨F,_,e,_⟩ := (h f int).2
  have cont : Continuous F :=
    hq.isQuotientMap.continuous_iff.mpr ((h.tsum hq hf).2.congr fun x => (e x).symm)
  rw [← show F 0 = ∑' k, f (i k) by simpa using e 0]
  refine D.invert ν ⟨F,cont⟩ c (fun k => ?_) hs
  let g x := f x * D.χ k (q x)
  have ig : Integrable g μ :=
    int.mono (hf.1.mul ((D.χ k).continuous.comp hq.continuous)).aestronglyMeasurable
      (.of_forall fun x => by simp [g,D.norm])
  obtain ⟨G,_,eg,l⟩ := (h g ig).2
  refine (hc k).trans (l.trans ?_)
  congr 1
  funext y
  obtain ⟨x,rfl⟩ := hq.surjective y
  change G (q x) = F (q x) * _
  rw [eg, e, ← tsum_mul_right]
  exact tsum_congr fun a => by simp [g,hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

/-
Credit

dense adapts fourierSubalgebra argument (with changes)
(Mathlib/Analysis/Fourier/AddCircle.lean).
Credit notice for that source only (not authors of this file);
license copy `LICENSE` at the repository root:

Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, David Loeffler
-/
