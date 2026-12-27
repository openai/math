module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Normed.Operator.Extend


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
open scoped CompactlySupported
open Filter Topology Set MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma represent [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (A : Subalgebra ℝ C(X, ℝ)) (sep : A.SeparatesPoints)
    (clip : ∀ f ∈ A, f ⊔ 0 ∈ A)
    (L : A.toSubmodule →ₗ[ℝ] ℝ) (M : ℝ)
    (bound : ∀ f, ‖L f‖ ≤ M * ‖f.1‖)
    (pos : ∀ f : A.toSubmodule, 0 ≤ f.1 → 0 ≤ L f) :
    ∃ μ : Measure X, μ.Regular ∧
      ∀ f : A.toSubmodule, (∫ x, f.1 x ∂μ) = L f := by
  -- Extend, using Stone-Weierstrass.
  have hd : Dense (A.toSubmodule : Set C(X, ℝ)) := fun f =>
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep f
  let e := A.toSubmodule.subtype
  let P := L.extendOfNorm e
  have h (f : C(X, ℝ)) (hf : f ∈ A) : P f = L ⟨f,hf⟩ :=
    LinearMap.extendOfNorm_eq (e := e) hd.denseRange_val ⟨M,bound⟩ ⟨f,hf⟩
  have hp (f) : 0 ≤ P (f ⊔ 0) := by
    induction f using hd.induction with
    | mem f hf =>
      rw [h _ (clip f hf)]
      exact pos _ le_sup_right
    | isClosed =>
      exact isClosed_le continuous_const (P.continuous.comp
        (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.sup continuous_const)))
  have pm : Monotone P := by
    intro f g le
    simpa [sup_eq_left.mpr (sub_nonneg.mpr le)] using hp (g-f)
  -- Riesz representation.
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => P f.toContinuousMap
      map_add' := fun f g => map_add P f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => map_smul P c f.toContinuousMap
      monotone' := fun _ _ le => pm le }
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun f => ?_⟩
  exact (RealRMK.integral_rieszMeasure Λ ⟨f.1, HasCompactSupport.of_compactSpace _⟩).trans (h f.1 f.2)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {T I : Type*}

/-- Joint Radon law: weak limit on the cylinder algebra. -/
public structure Joint (A : Subalgebra ℝ C(X, ℝ)) (r : T × I → X)
    (ω : Ultrafilter T) (J : T → Finset I) (σ : I → ℝ)
    (μ : Measure X) : Prop where
  sep : A.SeparatesPoints
  clip : ∀ f ∈ A, f ⊔ 0 ∈ A
  nonneg : ∀ i, 0 ≤ σ i
  regular : μ.Regular
  tendsto (f) : f ∈ A →
    Tendsto (fun n => ∑ i ∈ J n, σ i * f (r (n,i))) ω.toFilter (𝓝 (∫ x, f x ∂μ))

public lemma exists_joint (A : Subalgebra ℝ C(X, ℝ)) (sep : A.SeparatesPoints)
    (clip : ∀ f ∈ A, f ⊔ 0 ∈ A)
    (r : T × I → X) (ω : Ultrafilter T) (J : T → Finset I) (σ : I → ℝ)
    (nonneg : ∀ i, 0 ≤ σ i) (M : ℝ)
    (mass : Tendsto (fun n => ∑ i ∈ J n, σ i) ω.toFilter (𝓝 M)) :
    ∃ μ, Joint A r ω J σ μ := by
  let eval (f : A.toSubmodule) (n) := ∑ i ∈ J n, σ i * f.1 (r (n,i))
  have hb f n : |eval f n| ≤ (∑ i ∈ J n, σ i) * ‖f.1‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (nonneg i)]
    exact mul_le_mul_of_nonneg_left (f.1.norm_coe_le_norm _) (nonneg i)
  have lim f : ∃ z, Tendsto (eval f) ω.toFilter (𝓝 z) := by
    let B := M * ‖f.1‖ + 1
    have : Icc (-B) B ∈ ω.map (eval f) := by
      change ∀ᶠ n in ω.toFilter, eval f n ∈ _
      filter_upwards [(mass.mul_const ‖f.1‖).eventually
        (gt_mem_nhds (lt_add_one _))] with n hn
      exact abs_le.mp ((hb f n).trans hn.le)
    obtain ⟨z,-,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ this
    exact ⟨z,hz⟩
  choose l hl using lim
  let L : A.toSubmodule →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique (hl _) (by
        simpa [eval,mul_add,Finset.sum_add_distrib] using (hl f).add (hl g))
      map_smul' := fun c f => tendsto_nhds_unique (hl _) (by
        simpa [eval,mul_left_comm _ c,← Finset.mul_sum] using (hl f).const_mul c) }
  have bound f : ‖L f‖ ≤ M * ‖f.1‖ := le_of_tendsto_of_tendsto' (hl f).abs (mass.mul_const _) (hb f)
  have pos (f : A.toSubmodule) (hf : 0 ≤ f.1) : 0 ≤ L f :=
    ge_of_tendsto' (hl f) fun n => Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (hf _)
  obtain ⟨μ,reg,h⟩ := represent A sep clip L M bound pos
  refine ⟨μ,sep,clip,nonneg,reg,fun f hf => ?_⟩
  have he := h ⟨f,hf⟩
  rw [he]
  exact hl _

variable {A : Subalgebra ℝ C(X, ℝ)} {r : T × I → X}
    {ω : Ultrafilter T} {J : T → Finset I} {σ : I → ℝ} {μ : Measure X}

/-! ## Support points -/

namespace Joint

/-- Positive weight (uniform in n along ω) in every neighborhood
of a support point. -/
private lemma thick (h : Joint A r ω J σ μ)
    {x : X} (hx : x ∈ μ.support) {U : Set X} (hU : U ∈ 𝓝 x)
    [DecidablePred (· ∈ U)] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in ω.toFilter,
      ε ≤ ∑ i ∈ J n with r (n,i) ∈ U, σ i := by
  have := h.regular
  -- A cylinder test bounded by 1 and supported in U.
  obtain ⟨g,gx,-,supp,b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU))
  obtain ⟨⟨f,hf⟩,e⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A h.sep g g.continuous (1/3) (by norm_num)
  have near (y) : -(1/3) < f y - g y ∧ f y - g y < 1/3 := abs_lt.mp (e y)
  let test := (f - algebraMap ℝ _ (1/3)) ⊔ 0
  have tin : test ∈ A := h.clip _ (A.sub_mem hf (A.algebraMap_mem _))
  have tg (y) : test y ≤ g y :=
    max_le (show f y - 1/3 ≤ g y by linarith only [near y]) (b y).1
  have tp : 0 < test x := by
    have : g x = 1 := gx rfl
    exact lt_of_lt_of_le (show 0 < f x - 1/3 by linarith only [near x,this]) (le_max_left _ _)
  have pos : 0 < ∫ y, test y ∂μ :=
    (integral_pos_iff_support_of_nonneg (show 0 ≤ test from le_sup_right)
      (test.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr
      ((Measure.mem_support_iff_forall x).mp hx _
        (test.continuous.continuousAt (isOpen_ne.mem_nhds tp.ne')))
  obtain ⟨ε,hε,t⟩ := exists_between pos
  refine ⟨ε,hε,?_⟩
  filter_upwards [(h.tendsto test tin).eventually (lt_mem_nhds t)] with n hn
  rw [Finset.sum_filter]
  exact hn.le.trans (Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (tg _) (h.nonneg i)).trans (by
      split_ifs with u
      · exact mul_le_of_le_one_right (h.nonneg i) (b _).2
      · rw [image_eq_zero_of_notMem_tsupport
          (show r (n,i) ∉ tsupport g from fun hm => u (interior_subset (supp hm))),mul_zero]))

/-- Lift through **all** observables, while avoiding each exceptional set. -/
public lemma lift (h : Joint A r ω J σ μ) {x : X} (hx : x ∈ μ.support) :
    ∃ u : Ultrafilter (T × I), u.map Prod.fst = ω ∧
      (∀ᶠ i in u.toFilter, i.2 ∈ J i.1) ∧ Tendsto r u.toFilter (𝓝 x) ∧
      ∀ B : T → Finset I, Tendsto (fun n => ∑ i ∈ B n, σ i) ω.toFilter (𝓝 0) →
        ∀ᶠ i in u.toFilter, i.2 ∉ B i.1 := by
  classical
  -- Neighborhoods over ω, allowing deletion of vanishing-weight sets,
  -- form a filter base.
  let bad (B : T → Finset I) := Tendsto (fun n => ∑ i ∈ B n, σ i) ω.toFilter (𝓝 0)
  have emp : bad (fun _ => ∅) := by simp [bad]
  have union B D (hb : bad B) (hd : bad D) : bad (fun n => B n ∪ D n) := by
    have both := Tendsto.add hb hd
    rw [add_zero] at both
    refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ => h.nonneg i) (fun n => ?_) both
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h.nonneg i)
  let l : Filter (T × I) :=
    { sets := {S | ∃ U ∈ 𝓝 x, ∃ B, bad B ∧ ∀ᶠ n in ω.toFilter,
        ∀ i ∈ J n, i ∉ B n → r (n,i) ∈ U → (n,i) ∈ S}
      univ_sets := ⟨_,univ_mem,_,emp,Eventually.of_forall fun _ _ _ _ _ => trivial⟩
      sets_of_superset := by
        rintro _ _ ⟨U,hU,B,hB,g⟩ sub
        exact ⟨U,hU,B,hB,g.mono fun _ a _ j b w => sub (a _ j b w)⟩
      inter_sets := by
        rintro _ _ ⟨U,hU,B,hB,g⟩ ⟨V,hV,D,hD,f⟩
        refine ⟨_,inter_mem hU hV,_,union _ _ hB hD,?_⟩
        filter_upwards [g,f] with n a b i j m w
        rw [Finset.mem_union,not_or] at m
        exact ⟨a _ j m.1 w.1,b _ j m.2 w.2⟩ }
  have : l.NeBot := by
    rw [neBot_iff,Ne,← empty_mem_iff_bot]
    rintro ⟨U,hU,B,hB,g⟩
    obtain ⟨ε,hε,e⟩ := h.thick hx hU
    obtain ⟨n,⟨a,b⟩,c⟩ := ((g.and e).and (hB.eventually (gt_mem_nhds hε))).exists
    exact not_lt_of_ge (b.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show _ ⊆ B n from fun i m => by
        obtain ⟨j,w⟩ := Finset.mem_filter.mp m
        exact by_contra fun g => a i j g w)
      (fun i _ _ => h.nonneg i))) c
  refine ⟨Ultrafilter.of l,Ultrafilter.coe_le_coe.mp (fun S hs => ?_),?_,fun U hU => ?_,fun B hB => ?_⟩
  · exact Ultrafilter.of_le l (show Prod.fst ⁻¹' S ∈ l from
      ⟨_,univ_mem,_,emp,mem_of_superset hs fun _ a _ _ _ _ => a⟩)
  · apply Ultrafilter.of_le l
    exact ⟨_,univ_mem,_,emp,Eventually.of_forall fun _ _ j _ _ => j⟩
  · exact Ultrafilter.of_le l (show r ⁻¹' U ∈ l from
      ⟨U,hU,_,emp,Eventually.of_forall fun _ _ _ _ w => w⟩)
  · apply Ultrafilter.of_le l
    exact ⟨_,univ_mem,B,hB,Eventually.of_forall fun _ _ _ b _ => b⟩

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
public lemma support (h : Joint A r ω J σ μ) : μ.support ∈ ae μ := by
  have := h.regular
  change μ μ.supportᶜ = 0
  by_contra a
  obtain ⟨K,sub,hk,p⟩ := μ.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr a)
  refine p.ne' (hk.measure_zero_of_nhdsWithin fun x hx => ?_)
  obtain ⟨t,ht,b⟩ := Measure.notMem_support_iff_exists.mp (sub hx)
  exact ⟨t,nhdsWithin_le_nhds ht,b⟩

omit [T2Space X] in
public lemma marginal_support (h : Joint A r ω J σ μ)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {π : X → Y} (hp : Continuous π) :
    (μ.map π).support ⊆ π '' μ.support := by
  have c := (μ.isClosed_support.isCompact.image hp).isClosed
  apply Measure.support_subset_of_isClosed c
  rw [mem_ae_iff,Measure.map_apply hp.measurable c.measurableSet.compl,preimage_compl,
    ← mem_ae_iff]
  exact mem_of_superset h.support (subset_preimage_image π _)

end Joint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Air
