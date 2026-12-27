module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Coarse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting

/-!
# From scalar depths to random displacements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory H Realm Tape
open Filter Topology Set _root_.MeasureTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

universe u
variable {F L : Level}

open TopologicalSpace MeasurableSpace in
private lemma ae_block {p : Measure Sample} {μ ν : Sample → Measure F.Time}
    (h : ∀ I, Good I → ∀ᵐ ω ∂p, μ ω I = ν ω I ∧ μ ω I < ∞)
    {K : Set F.Time} (k : Good K) :
    ∀ᵐ ω ∂p, (μ ω).restrict K = (ν ω).restrict K := by
  classical
  obtain ⟨b,c,-,base⟩ := exists_countable_basis F.Time
  have := c.to_subtype
  let f (s : Finset b) := (⋃ i ∈ s, i.val)ᶜ
  have cl s : IsClosed (f s) :=
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => base.isOpen i.prop).isClosed_compl
  have gen : MeasurableSpace.generateFrom (range f) = inferInstanceAs (MeasurableSpace F.Time) := by
    apply le_antisymm
    · exact generateFrom_le (by rintro _ ⟨s,rfl⟩; exact (cl s).measurableSet)
    · refine le_trans (BorelSpace.measurable_eq.trans base.borel_eq_generateFrom).le
        (generateFrom_le fun U hu => ?_)
      rw [← compl_compl U]
      exact (measurableSet_generateFrom
        (show Uᶜ ∈ range f from ⟨{⟨U,hu⟩}, by
          simp only [f, Finset.mem_singleton,iUnion_iUnion_eq_left]⟩)).compl
  filter_upwards [h K k, ae_all_iff.mpr fun s =>
    h _ (k.mono (k.1.inter_left (cl s)) inter_subset_right)] with ω hk he
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    gen.symm ?_ (iUnion_const _) (fun _ => ⟨∅,by simp [f]⟩)
    (fun _ => by simpa using hk.2.ne) ?_
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    exact ⟨s ∪ t, by simp only [f,Finset.set_biUnion_union,compl_union]⟩
  · rintro _ ⟨s,rfl⟩
    rw [Measure.restrict_apply (cl s).measurableSet, Measure.restrict_apply (cl s).measurableSet]
    exact (he s).1

private lemma sig {U : Set F.Time} (o : IsOpen U) : IsSigmaCompact U := by
  have := o.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

private lemma ae_off {p : Measure Sample} {μ ν : Sample → Measure F.Time}
    (h : ∀ I, Good I → ∀ᵐ ω ∂p, μ ω I = ν ω I ∧ μ ω I < ∞) :
    ∀ᵐ ω ∂p, ∀ I, 1 ∉ I → μ ω I = ν ω I := by
  obtain ⟨K,k,e⟩ := sig (show IsOpen ({1}ᶜ : Set F.Time) from isOpen_compl_singleton)
  have good (n) : Good (K n) :=
    ⟨k n, subset_compl_singleton_iff.mp (e ▸ subset_iUnion K n)⟩
  filter_upwards [ae_all_iff.mpr fun n => ae_block h (good n)] with ω h I no
  have sub : I ⊆ ⋃ n, K n := e.symm ▸ subset_compl_singleton_iff.mpr no
  rw [← Measure.restrict_eq_self _ sub, Measure.restrict_iUnion_congr.mpr h,
    Measure.restrict_eq_self _ sub]

variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]

def scores : Scores (Ray A) where
  D F := (spectrum T F).D
  coin := coin A
  D_mono F _ _ le := by
    rw [← sub_nonneg, ← map_sub]
    exact (spectrum T F).positive _ (sub_nonneg.mpr le)
  D_cost F f := (spectrum T F).charge f |>.trans (by
    rw [integral_eq _ (L1.integrable_coeFn f), L1.integral_eq]
    simp)
  coin_nonneg := coin_nonneg A
  coin_cost := cost_coin A
  coin_disjoint := coin_inf A
  coin_below := coin_below A

variable {C : Casting}

abbrev Light (C : Casting) := Record (scores T) C

variable {T} (R : Light T C)

namespace Light

/-- A scalar ray shown by a random variable. -/
def Shows (s : Ray A) (f : Sample → ℝ) : Prop :=
  ∃ x, R.read x = s ∧ x =ᵐ[C.P] f

variable {s t : Ray A} {f g : Sample → ℝ}

lemma shows (i : Integrable f C.P) : R.Shows (R.read (i.toL1 _)) f :=
  ⟨_,rfl,i.coeFn_toL1⟩

lemma zero : R.Shows 0 (fun _ => 0) := ⟨0,map_zero _,Lp.coeFn_zero ..⟩

lemma show_e (F w) : R.Shows (coin A F w) (C.e F w) :=
  ⟨_,R.read_e F w,(C.e_integrable F w).coeFn_toL1⟩

lemma show_depth {k : F.Time → ℝ} (i : Integrable k (gammaTotal F)) :
    R.Shows (depth T k) (fun ω => ∫ x, k x ∂C.xi F ω) := by
  rw [depth_eq T i]
  exact ⟨_, R.read_xi i,(C.integrable_xi i).coeFn_toL1⟩

lemma show_xi {I : Set F.Time} (i : Good I) :
    R.Shows (xi T I) (fun ω => (C.xi F ω).real I) := by
  simpa [xi, integral_indicator i.meas] using R.show_depth (i.high zero_le_one).integrable

namespace Shows

variable {R}

lemma integrable (h : R.Shows s f) : Integrable f C.P :=
  let ⟨x,_,e⟩ := h; (L1.integrable_coeFn x).congr e

lemma cost_eq (h : R.Shows s f) : cost s = ∫ ω, f ω ∂C.P := by
  obtain ⟨x,rfl,e⟩ := h
  exact (R.read_cost x).trans (integral_congr_ae e)

lemma smul (h : R.Shows s f) (c : ℝ) : R.Shows (c • s) (fun ω => c * f ω) := by
  obtain ⟨x,rfl,e⟩ := h
  exact ⟨_,map_smul R.read c x, (Lp.coeFn_smul c x).trans (e.fun_comp (c * ·))⟩

lemma add (h : R.Shows s f) (k : R.Shows t g) :
    R.Shows (s + t) (fun ω => f ω + g ω) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,d⟩ := k
  exact ⟨_,map_add R.read x y, (Lp.coeFn_add x y).trans (e.add d)⟩

lemma sub (h : R.Shows s f) (k : R.Shows t g) :
    R.Shows (s - t) (fun ω => f ω - g ω) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,d⟩ := k
  exact ⟨_,map_sub R.read x y, (Lp.coeFn_sub x y).trans (e.sub d)⟩

lemma inf (h : R.Shows s f) (k : R.Shows t g) :
    R.Shows (s ⊓ t) (fun ω => f ω ⊓ g ω) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,d⟩ := k
  exact ⟨_,R.read_inf x y, (Lp.coeFn_inf x y).trans (e.inf d)⟩

lemma positive (h : R.Shows s f) : R.Shows s⁺ (fun ω => (f ω)⁺) := by
  obtain ⟨x,rfl,e⟩ := h
  refine ⟨_,R.read_pos _,?_⟩
  rw [posPart]
  filter_upwards [e,Lp.coeFn_sup x 0,Lp.coeFn_zero (α := Sample) (E := ℝ) (p := 1) (μ := C.P)]
    with ω e h z
  simp only [Pi.sup_apply,e,z] at h
  exact h

lemma order (h : R.Shows s f) (k : R.Shows t g) :
    s ≤ t ↔ f ≤ᵐ[C.P] g := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,d⟩ := k
  rw [R.read_le_iff, ← Lp.coeFn_le]
  exact ⟨fun le => e.ge.trans (le.trans d.le),fun le => e.le.trans (le.trans d.ge)⟩

lemma nn (h : R.Shows s f) : 0 ≤ s ↔ ∀ᵐ ω ∂C.P, 0 ≤ f ω :=
  R.zero.order h

lemma eq (h : R.Shows s f) (k : R.Shows t g) :
    s = t ↔ f =ᵐ[C.P] g := by
  rw [le_antisymm_iff,h.order k,k.order h]
  exact ⟨fun u => u.1.antisymm u.2,fun u => ⟨u.le,u.ge⟩⟩

lemma clean (h : R.Shows s f) : s = 0 ↔ ∀ᵐ ω ∂C.P, f ω = 0 :=
  h.eq R.zero

lemma selects (F : Level) (h : R.Shows s f) (nn : 0 ≤ f)
    {B : Set Sample} (me : MeasurableSet B) (ev : ∀ ω, ω ∈ B ↔ 0 < f ω) :
    Selects T s (C.xi F ∘ₘ C.P.restrict B) := by
  have part : C.xi F ∘ₘ C.P.restrict B ≤ gammaTotal F := by
    rw [← C.mean F]
    refine Measure.le_iff.mpr (fun I i => ?_)
    rw [Measure.bind_apply i (C.xi F).aemeasurable,Measure.bind_apply i (C.xi F).aemeasurable]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine ⟨h.nn.mpr (.of_forall nn),part,fun {k} hk => ?_⟩
  let g (ω) := ∫ x, k x ∂C.xi F ω
  have eq : (∫ x, k x ∂(C.xi F ∘ₘ C.P.restrict B)) = ∫ ω, B.indicator g ω ∂C.P := by
    have i := hk.integrable.mono_measure part
    rw [Measure.comp_eq_comp_const_apply] at i ⊢
    rw [integral_indicator me]
    exact Kernel.integral_comp i
  rw [eq]
  have d : R.Shows (depth T k) g := R.show_depth hk.integrable
  let fee (n : ℕ) (ω : Sample) := min (g ω) (n * f ω)
  have pr n : R.Shows (depth T k ⊓ n • s) (fee n) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact d.inf (h.smul _)
  have gn (ω) : 0 ≤ g ω := integral_nonneg hk.nonneg
  simp_rw [fun n => (pr n).cost_eq]
  refine tendsto_integral_of_dominated_convergence g
    (fun n => (pr n).integrable.aestronglyMeasurable) d.integrable ?_ (.of_forall fun ω => ?_)
  · exact fun n => .of_forall (fun ω => by
      rw [Real.norm_of_nonneg (show 0 ≤ fee n ω from
        le_min (gn ω) (mul_nonneg (Nat.cast_nonneg _) (nn ω)))]
      exact min_le_left ..)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ((ev ω).mp hb)).eventually
        (eventually_ge_atTop (g ω))] with n hn using (min_eq_left hn).symm
    rw [indicator_of_notMem hb]
    have z : f ω = 0 := (nn ω).antisymm' (not_lt.mp (hb ∘ (ev ω).mpr))
    exact .of_forall fun n => by simp [fee,z,gn]

end Shows

include R

lemma mean_inversion (F : Level) {B : Set Sample} (me : MeasurableSet B) :
    (C.xi F ∘ₘ C.P.restrict B).map (·⁻¹) =
    (C.xi F ∘ₘ C.P.restrict B).withDensity (fun x => ENNReal.ofReal x⁻¹.R) := by
  let f : Sample → ℝ := B.indicator (fun _ => 1)
  have i : Integrable f C.P := (integrable_const 1).indicator me
  have eq := ((R.shows i).selects F (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    me (fun ω => by by_cases hb : ω ∈ B <;> simp [f,hb])).inv
  conv_lhs => rw [← eq]
  simp [reverse,Measure.map_map measurable_inv measurable_inv]

lemma inversion (F : Level) :
    ∀ᵐ ω ∂C.P, (C.xi F ω).map (·⁻¹) =
      (C.xi F ω).withDensity (fun x => ENNReal.ofReal x⁻¹.R) := by
  let weight (x : F.Time) := ENNReal.ofReal x⁻¹.R
  let μ (ω) := (C.xi F ω).map (·⁻¹)
  let ν (ω) := (C.xi F ω).withDensity weight
  have off : ∀ᵐ ω ∂C.P, ∀ I, 1 ∉ I → μ ω I = ν ω I := by
    refine ae_off fun I i => ?_
    let g := I.indicator weight
    have mg : Measurable g := (by unfold weight; fun_prop : Measurable weight).indicator i.meas
    have h : (fun ω => C.xi F ω I⁻¹) =ᵐ[C.P] (fun ω => ∫⁻ x, g x ∂C.xi F ω) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((C.xi F).measurable_coe i.inv.meas) mg.lintegral_kernel (fun B b _ => ?_)
      rw [← Measure.bind_apply i.inv.meas (C.xi F).aemeasurable]
      change (C.xi F ∘ₘ C.P.restrict B) ((·⁻¹) ⁻¹' I) = _
      rw [← Measure.map_apply measurable_inv i.meas, R.mean_inversion F b, withDensity_apply _ i.meas,
        ← lintegral_indicator i.meas, Measure.comp_eq_comp_const_apply]
      exact Kernel.lintegral_comp _ _ _ mg
    filter_upwards [h] with ω hw
    unfold μ ν
    rw [Measure.map_apply measurable_inv i.meas,withDensity_apply _ i.meas,
      ← lintegral_indicator i.meas]
    exact ⟨hw,C.xi_finite ω i.inv⟩
  filter_upwards [off] with ω eq
  have a : μ ω {1} = 0 := by
    unfold μ
    rw [Measure.map_apply measurable_inv (measurableSet_singleton _)]
    simp [C.xi_one]
  have b : ν ω {1} = 0 := withDensity_absolutelyContinuous _ _ (C.xi_one ..)
  change μ ω = ν ω
  ext I
  rw [← measure_sdiff_null a,← measure_sdiff_null b]
  exact eq _ (by simp)

lemma project (h : F ≤ L) :
    ∀ᵐ ω ∂C.P, ∀ I, MeasurableSet I → 1 ∉ I →
      C.xi L ω (Level.restrTime h ⁻¹' I) = C.xi F ω I := by
  have ms := (Level.continuous_restrTime h).measurable
  have off : ∀ᵐ ω ∂C.P, ∀ I, 1 ∉ I →
      C.xi F ω I = (C.xi L ω).map (Level.restrTime h) I := by
    refine ae_off fun I i => ?_
    have j := i.preimage h
    filter_upwards [((R.show_xi j).eq (R.show_xi i)).mp (xi_preimage T h i)] with ω eq
    rw [Measure.map_apply ms i.meas]
    have k := C.xi_finite ω i
    exact ⟨(ENNReal.toReal_eq_toReal_iff' k.ne (C.xi_finite ω j).ne).mp eq.symm, k⟩
  filter_upwards [off] with ω he I i no
  rw [he I no,Measure.map_apply ms i]

lemma compose (I J : Set F.Time) (r : ℝ) (i : Good I) (j : Good J) (k : Good (I*J))
    (_ : Disjoint I (I*J)) (hr : 0 < r) (lo : ∀ x ∈ I, r ≤ x.R) :
    ∀ᵐ ω ∂C.P,
      min ((C.xi F ω).real I) (r * (C.xi F ω).real J) ≤ (C.xi F ω).real (I * J) := by
  apply (((R.show_xi i).inf ((R.show_xi j).smul r)).order (R.show_xi k)).mp
  rw [← Real.exp_log hr]
  exact xi_comp T i j k (fun x hx => (Real.log_le_iff_le_exp hr).mpr (lo x hx))

lemma support (F : Level) (w : Place F) :
    ∀ᵐ ω ∂C.P, ω ∈ C.event F w → ∀ᵐ x ∂(C.xi F ω), x.g • w = w := by
  let S : Set F.Time := {x | x.g • w ≠ w}
  have o : IsOpen S :=
    (isOpen_discrete {g : F.G | g • w ≠ w}).preimage TimeType.continuous_g
  obtain ⟨K,cov,e⟩ := sig o
  have z (n) : ∀ᵐ ω ∂C.P, ω ∈ C.event F w → C.xi F ω (K n) = 0 := by
    have mv : K n ⊆ S := e ▸ subset_iUnion K n
    have k : Good (K n) := ⟨cov n,fun h => mv h (one_smul ..)⟩
    have x := xi_moving T w k mv
    filter_upwards [((R.show_xi k).inf (R.show_e F w)).clean.mp x] with ω eq pos
    rw [← measureReal_eq_zero_iff (C.xi_finite ω k).ne]
    by_contra h
    exact (lt_min (lt_of_le_of_ne measureReal_nonneg (Ne.symm h)) pos).ne' eq
  filter_upwards [ae_all_iff.mpr z] with ω hw pos
  change C.xi F ω S = 0
  rw [← e]
  exact measure_iUnion_null fun n => hw n pos

end Light

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
