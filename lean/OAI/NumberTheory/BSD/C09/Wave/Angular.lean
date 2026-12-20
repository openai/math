module
public import OAI.NumberTheory.BSD.C09.Wave.Budget
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Inverting angular convolution

We model angular numerators by bilinear forms, on which convolution
by an appropriately normalized tiny profile acts near the identity.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.WaveBudget
open MeasureTheory Filter Set Profile
open scoped Quaternion RealInnerProductSpace

variable {G : PhaseGroup}

open Topology

variable {C : Cost G}

private theorem narrow_profile (g : C.Good) {s : Set (Z G)} (hs : s ∈ 𝓝 1) :
    ∃ U : Profile G, Valid C U ∧ U.comass = 1 ∧ U.On s := by
  have hn : ambient G ∈ 𝓝 1 :=
    Z.continuous_t.continuousAt (Icc_mem_nhds (by simp) (by simp))
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hn hs)
  obtain ⟨P,hP,ht,hpos⟩ := g.thin ε hε
  have hon : (P * P).On (ambient G ∩ s) :=
    fun _ hz => hsub (ht.on (left_ne_zero_of_mul hz))
  have hv : Valid C (P * P) :=
    ⟨hon.subset inter_subset_left, by rwa [rootOf_sq]⟩
  have hp : 0 < (P*P).comass := hv.lsc.comass_pos (by
    intro e
    rw [← rootOf_sq P, e, rootOf_zero, mass_zero] at hpos
    exact lt_irrefl _ hpos)
  refine ⟨_, hv.smul g (inv_nonneg.mpr hp.le), ?_,
    (hon.subset inter_subset_right).smul _⟩
  rw [comass_smul]
  cash only [hp]

/-- The narrow region for the profile. -/
private def narrow (G : PhaseGroup) : Set (Z G) :=
  Z.t ⁻¹' Icc (-1/4) (1/4)

section inversion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem near_preimage (T : F →L[ℝ] F)
    (h : ‖T - ContinuousLinearMap.id ℝ F‖ ≤ 1/64) (x : F) :
    ∃ y, ‖y - x‖ ≤ ‖x‖ / 32 ∧ T y = x := by
  have bound (y : F) : ‖y - T y‖ ≤ ‖T y‖ / 32 := by
    have m := (T - ContinuousLinearMap.id ℝ F).le_opNorm y
    change ‖T y - y‖ ≤ _ at m
    rw [norm_sub_rev] at m
    cash [norm_nonneg y, abs_norm_sub_norm_le y (T y)]
  have hi : Function.Injective T := (injective_iff_map_eq_zero T).mpr (by
    intro y hy
    have := bound y
    rw [hy] at this
    simpa using this)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (f := T.toLinearMap) hi x
  subst x
  exact ⟨y,bound y,rfl⟩

private theorem invertCLM (g : C.Good)
    (R : Z G → (F →L[ℝ] F)) (hR : Continuous R)
    (h1 : R 1 = ContinuousLinearMap.id ℝ F) :
    ∃ U : Profile G, Valid C U ∧ U.On (narrow G) ∧
      ∀ x : F, ∃ y : F, ‖y - x‖ ≤ ‖x‖ / 32 ∧
        ∀ ℓ : F →L[ℝ] ℝ, (∫ v, v.freq * U v * ℓ (R v y) ∂κ G) = ℓ x := by
  let I := ContinuousLinearMap.id ℝ F
  have hn : narrow G ∈ 𝓝 1 :=
    Z.continuous_t.continuousAt (Icc_mem_nhds (by rw [Z.t_one]; cash) (by rw [Z.t_one]; cash))
  have hm : {v | ‖R v - I‖ ≤ 1/64} ∈ 𝓝 1 :=
    (hR.sub continuous_const).norm.continuousAt (ge_mem_nhds (by rw [Pi.sub_apply,h1, sub_self, norm_zero]; cash))
  obtain ⟨U,hU,hc,hs⟩ := narrow_profile g (inter_mem hn hm)
  let w (v : Z G) := v.freq * U v
  have hw : Integrable w (κ G) := U.integrable_freq
  have hd (v : Z G) : ‖w v • (R v - I)‖ ≤ w v * (1/64) := by
    by_cases h : U v = 0
    · simp [w,h]
    have h0 : 0 ≤ w v := mul_nonneg v.freq_nonneg (U.nonneg v)
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hs h).2 h0
  have hb := hw.mul_const (1/64)
  have hd' := Eventually.of_forall (f := ae (κ G)) hd
  have hD : Integrable (fun v => w v • (R v - I)) (κ G) :=
    hb.mono' (hw.1.smul (hR.sub continuous_const).aestronglyMeasurable) hd'
  have hI := hw.smul_const I
  have hfull : Integrable (fun v => w v • R v) (κ G) := by
    simpa only [Pi.add_def, ← smul_add, sub_add_cancel] using hD.add hI
  let : CompleteSpace F := FiniteDimensional.complete ℝ _
  let T := ∫ v, w v • R v ∂κ G
  have ht : ‖T - I‖ ≤ 1/64 := by
    change (∫ v, w v ∂κ G) = 1 at hc
    have h := norm_integral_le_of_norm_le hb hd'
    simp only [smul_sub] at h
    rw [integral_sub hfull hI, integral_smul_const, integral_mul_const, hc, one_smul, one_mul] at h
    exact h
  refine ⟨U,hU,hs.subset inter_subset_left, fun x => ?_⟩
  obtain ⟨y,hy,rfl⟩ := near_preimage T ht x
  refine ⟨y,hy,fun ℓ => ?_⟩
  let ev := ℓ.comp (ContinuousLinearMap.apply ℝ F y)
  have p := ev.integral_comp_comm hfull
  simp only [map_smul] at p
  exact p

private theorem invert (g : C.Good)
    (R : Z G → (F →ₗ[ℝ] F)) (hR : ∀ y, Continuous (fun v => R v y))
    (h1 : ∀ y, R 1 y = y) :
    ∃ U : Profile G, Valid C U ∧ U.On (narrow G) ∧
      ∀ x : F, ∃ y : F, ‖y - x‖ ≤ ‖x‖ / 32 ∧
        ∀ ℓ : F →L[ℝ] ℝ, (∫ v, v.freq * U v * ℓ (R v y) ∂κ G) = ℓ x :=
  invertCLM g (fun v => (R v).toContinuousLinearMap)
    (continuous_clm_apply.mpr hR) (ContinuousLinearMap.ext h1)

end inversion

set_option maxSynthPendingDepth 2
open ContinuousLinearMap WaveSum

private abbrev E := ℝ × ℍ
private abbrev B := E →L[ℝ] E →L[ℝ] ℝ

private def turn (v : Z G) : E →L[ℝ] E where
  toFun x := (x.1,(v⁻¹.g : ℍ) * x.2)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

private def action (v : Z G) : B →ₗ[ℝ] B where
  toFun F := F.bilinearComp (turn v) (turn v)
  map_add' _ _ := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl

private theorem action_one (F : B) : action (1 : Z G) F = F := by
  have e (x : E) : turn (1 : Z G) x = x := Prod.ext rfl (by
    change ((1 : Z G)⁻¹.g : ℍ) * _ = _
    rw [inv_one]; exact one_mul _)
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  change F (turn (1 : Z G) x) (turn (1 : Z G) y) = F x y
  rw [e,e]

private theorem continuous_action (F : B) : Continuous (fun v : Z G => action v F) := by
  refine continuous_clm_apply.mpr fun x =>
    continuous_clm_apply.mpr fun y => ?_
  have t (u : E) : Continuous (fun v : Z G => turn v u) := by
    change Continuous (fun v : Z G => (u.1,(v⁻¹.g : ℍ) * u.2))
    fun_prop
  exact (F.continuous.comp (t x)).clm_apply (t y)

private def peg (z : Z G) : E := (1,z.g)

private theorem norm_peg (z : Z G) : ‖peg z‖ = 1 := by
  simp [peg, Prod.norm_def]

private def readout (z : Z G) : B →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (peg z)).comp
    (ContinuousLinearMap.apply ℝ _ (peg z))

private theorem readout_action (v z : Z G) (F : B) :
    readout z (action v F) = readout (v⁻¹ * z) F := rfl

private theorem readout_bound (z : Z G) (F : B) :
    |readout z F| ≤ ‖F‖ := by
  exact (F.le_opNorm₂ (peg z) (peg z)).trans (by rw [norm_peg,mul_one,mul_one])

private theorem continuous_readout (F : B) : Continuous (fun z : Z G => readout z F) := by
  have hp : Continuous (peg (G := G)) := by unfold peg; fun_prop
  exact (F.continuous.comp hp).clm_apply hp

private def line (q : ℍ) : E →L[ℝ] ℝ :=
  (8 * ‖q‖) • fst ℝ _ _ + (4:ℝ) • (innerSL ℝ q).comp (snd ℝ _ _)

private theorem line_apply (q : ℍ) (x : E) :
    line q x = 8 * ‖q‖ * x.1 + 4 * ⟪x.2, q⟫ := by
  rw [real_inner_comm]; rfl

private theorem line_peg (q : ℍ) (z : Z G) : line q (peg z) = harm q z.g := by
  simp [line_apply,peg,harm]

private theorem line_bound (q : ℍ) (x : E) :
    |line q x| ≤ 12 * ‖q‖ * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  rw [line_apply]
  cash only [h1,h2, abs_real_inner_le_norm x.2 q, norm_nonneg q]

private def template (q r : ℍ) : B := (line q).smulRight (line r)

private theorem norm_template (q r : ℍ) : ‖template q r‖ ≤ 144 * (‖q‖ * ‖r‖) := by
  refine opNorm_le_bound₂ _ (by positivity) ?_
  intro x y
  change |line q x * line r y| ≤ _
  rw [abs_mul]
  calc
    _ ≤ _ := mul_le_mul (line_bound q x) (line_bound r y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem readout_template (q r : ℍ) (z : Z G) :
    readout z (template q r) = harm q z.g * harm r z.g := by
  rw [← line_peg, ← line_peg]; rfl

private theorem harm_span (q r : ℍ) (u : UQuat) :
    16 * (‖q‖ * ‖r‖) ≤ harm q u * harm r u ∧
    harm q u * harm r u ≤ 144 * (‖q‖ * ‖r‖) := by
  constructor <;> cash only [le_harm q u, le_harm r u, harm_le q u, harm_le r u,
    norm_nonneg q, norm_nonneg r]

private theorem undo (g : C.Good) :
    ∃ U : Profile G, Valid C U ∧ U.On (narrow G) ∧
      ∀ q r : ℍ, ∃ f : Z G → ℝ, Continuous f ∧
        (∀ y, f y ∈ Icc 0 (200 * (‖q‖ * ‖r‖))) ∧
        ∀ z, (∫ v, v.freq * U v * f (v⁻¹ * z) ∂κ G) = harm q z.g * harm r z.g := by
  obtain ⟨U,hU,hs,hi⟩ := invert (F := B) g action continuous_action action_one
  refine ⟨U,hU,hs,fun q r => ?_⟩
  obtain ⟨F,hF,hread⟩ := hi (template q r)
  refine ⟨_,continuous_readout F,fun y => ?_,fun z => ?_⟩
  · have hb := (readout_bound y _).trans hF
    rw [map_sub,readout_template] at hb
    have h := harm_span q r y.g
    constructor <;> cash only [hb,h.1,h.2,norm_template q r]
  · simpa only [readout_action,readout_template] using hread (readout z)

/-- The compact region over which we average translates. -/
private def region (G : PhaseGroup) : Set (Z G) :=
  Z.t ⁻¹' Icc (-1/2) (1/2)

private theorem compact_region : IsCompact (region G) :=
  Z.isCompact_preimage_t isCompact_Icc

private theorem volume_region : (κ G).real (region G) = 1 := by
  unfold Measure.real region
  rw [Z.measure_preimage_t,Real.volume_Icc,ENNReal.toReal_ofReal (by cash)]
  cash

private theorem region_tr {U : Profile G} (hs : U.On (narrow G)) {y : Z G}
    (hy : y ∈ region G) : Local (U.tr y) := by
  intro z hz
  have h : (z*y⁻¹).t ∈ Icc (-1/4) (1/4) := hs hz
  rw [Z.t_mul,Z.t_inv] at h
  change z.t ∈ Icc (-1) 1
  constructor <;> cash only [hy.1,hy.2,h.1,h.2]

/-- Realize the desired angular product (times inverse frequency)
on the cell as a positive weighted average of translates. -/
private theorem deconvolve (g : C.Good) :
    ∃ U : Profile G, Valid C U ∧ U.On (narrow G) ∧
      ∀ q r : ℍ, ∃ w : Z G → ℝ, Continuous w ∧ (∀ y, 0 ≤ w y) ∧
        (∀ y, w y * y.freq ≤ 200 * (‖q‖ * ‖r‖)) ∧
        ∀ z : Z G, z.t ∈ Ioo 0 (1/64) →
          (∫ y in region G, w y * U.tr y z ∂κ G) = harm q z.g * harm r z.g / z.freq := by
  obtain ⟨U,hU,hs,hi⟩ := undo g
  refine ⟨U,hU,hs,fun q r => ?_⟩
  obtain ⟨f,hf,hb,hf'⟩ := hi q r
  refine ⟨fun y => f y / y.freq, hf.div Z.continuous_freq Z.freq_ne,
    fun y => div_nonneg (hb y).1 y.freq_nonneg, fun y => ?_, fun z hz => ?_⟩
  · rw [div_mul_cancel₀ _ y.freq_ne]
    exact (hb y).2
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← integral_mul_right_eq_self _ z, ← integral_inv_eq_self,
        ← hf' z, ← integral_div]
      apply integral_congr_ae
      refine .of_forall fun v => ?_
      dsimp only
      rw [Profile.tr_apply,mul_inv_rev,inv_inv,mul_inv_cancel_left,
        Z.freq_mul,Z.freq_inv]
      field_simp [v.freq_ne,z.freq_ne]
    · intro y hy
      have hv : (z*y⁻¹) ∉ narrow G := by
        intro h
        change (z*y⁻¹).t ∈ Icc (-1/4) (1/4) at h
        rw [Z.t_mul,Z.t_inv] at h
        apply hy
        change y.t ∈ Icc (-1/2) (1/2)
        constructor <;> cash only [h.1,h.2,hz.1,hz.2]
      rw [Profile.tr_apply,hs.eq_zero hv,mul_zero]

end OAI.NumberTheory.BSD.WaveBudget
end

/-!
## Clipping an average

On `region G` (compact of volume one), approximate a continuous
family by simple families. If each profile in the family is cheap
with budget b, this yields approximate averages that are cheap with
the same budget, by subadditivity. Therefore we can bound the cost
of any l.s.c. profile obtained by clipping the average (minimum
with a cheap profile).

We apply this to the family of translates constructed above.
For clipping we use a multiple of a subinterval indicator, which
has uniformly bounded cost since it is a minimum of translates of
a fixed band.
-/
noncomputable section

namespace OAI.NumberTheory.BSD.WaveBudget
open MeasureTheory Filter Set Profile Topology
open scoped Quaternion

variable {G : PhaseGroup} {C : Cost G}

private theorem piece_induction {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {K : Set X} (hk : IsCompact K) (hm : MeasurableSet K)
    (p : Set X → Prop) (hempty : p ∅)
    (join : ∀ S T, S ⊆ K → T ⊆ K → MeasurableSet T → Disjoint S T → p S → p T → p (S ∪ T))
    (small : ∀ x ∈ K, ∃ A ∈ 𝓝 x, MeasurableSet A ∧ ∀ S ⊆ A, S ⊆ K → p S) :
    p K := by
  have cover : ∃ A, K ⊆ A ∧ MeasurableSet A ∧ ∀ S ⊆ A, S ⊆ K → MeasurableSet S → p S := by
    refine hk.induction_on (p := fun D => ∃ A, D ⊆ A ∧ MeasurableSet A ∧
      ∀ S ⊆ A, S ⊆ K → MeasurableSet S → p S) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,.empty,fun _ hs _ _ => subset_empty_iff.mp hs ▸ hempty⟩
    · rintro _ _ h ⟨A,ha,ma,pa⟩
      exact ⟨A,h.trans ha,ma,pa⟩
    · rintro _ _ ⟨A,ha,ma,pa⟩ ⟨B,hb,mb,pb⟩
      refine ⟨A ∪ B, union_subset_union ha hb, ma.union mb, ?_⟩
      intro S hs hsk ms
      have h₁ : S ∩ A ⊆ K := inter_subset_left.trans hsk
      have h₂ : S \ A ⊆ K := sdiff_subset.trans hsk
      rw [← inter_union_sdiff S A]
      exact join _ _ h₁ h₂ (ms.diff ma) (by exact disjoint_left.mpr fun _ h g => g.2 h.2)
        (pa _ inter_subset_right h₁ (ms.inter ma))
        (pb _ (fun _ h => (hs h.1).resolve_left h.2) h₂ (ms.diff ma))
    · intro x hx
      obtain ⟨A,ha,ma,pa⟩ := small x hx
      exact ⟨A,mem_nhdsWithin_of_mem_nhds ha,A,Subset.rfl,ma,fun S hs hsk _ => pa S hs hsk⟩
  obtain ⟨_,ha,_,pa⟩ := cover
  exact pa K ha Subset.rfl hm

section approximation

variable (g : C.Good) {f : Z G → Profile G} (hf : Continuous f)
  (hm : Measurable (fun p : Z G × Z G => f p.1 p.2))
  (hi : ∀ z, IntegrableOn (fun y => f y z) (region G) (κ G))
  {b : ℝ} (hb : ∀ y ∈ region G, Cheap C (f y) b)

include g hf hm hi hb

private theorem approx {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Profile G, Cheap C P b ∧
    ∃ err : Z G → ℝ, Integrable err (κ G) ∧ (∫ z, err z ∂κ G) ≤ ε ∧
      ∀ z, |P z - ∫ y in region G, f y z ∂κ G| ≤ err z := by
  suffices aux : (fun S => ∃ P : Profile G, Cheap C P ((κ G).real S * b) ∧
      ∃ err : Z G → ℝ, Integrable err (κ G) ∧ (∫ z, err z ∂κ G) ≤ ε * (κ G).real S ∧
      ∀ z, |P z - ∫ y in S, f y z ∂κ G| ≤ err z) (region G) by
    simpa only [volume_region, one_mul, mul_one] using aux
  have hfin {S} (hs : S ⊆ region G) : κ G S < ⊤ :=
    (measure_mono hs).trans_lt compact_region.measure_lt_top
  apply piece_induction compact_region compact_region.measurableSet
  · exact ⟨0,by simpa using cheap_zero g,fun _ => 0,integrable_zero ..,by simp,by simp⟩
  · rintro S T hs ht mt hd ⟨P,hp,d,id,bd,ed⟩ ⟨Q,hq,e,ie,be,ee⟩
    rw [measureReal_union hd mt (hfin hs).ne (hfin ht).ne,add_mul,mul_add]
    refine ⟨P+Q,hp.add g hq,_,id.add ie,?_,fun z => ?_⟩
    · rw [integral_add' id ie]; exact add_le_add bd be
    · rw [setIntegral_union hd mt ((hi z).mono_set hs) ((hi z).mono_set ht),
        add_apply,Pi.add_apply]
      cash only [ed z,ee z]
  · intro x hx
    have op : IsOpen {y | dist (f x) (f y) < ε} :=
      isOpen_lt (continuous_const.dist hf) continuous_const
    refine ⟨_,op.mem_nhds (by simpa),op.measurableSet,?_⟩
    intro S hs hsk
    let D (y z : Z G) := |f x z - f y z|
    have hD : Integrable (Function.uncurry D) (((κ G).restrict S).prod (κ G)) := by
      have md : Measurable (Function.uncurry D) :=
        (((f x).measurable.comp measurable_snd).sub hm).norm
      refine (integrable_prod_iff md.aestronglyMeasurable).mpr
        ⟨.of_forall fun y => ((f x).integrable.sub (f y).integrable).norm, ?_⟩
      simp only [Function.uncurry_apply_pair,D,Real.norm_eq_abs,abs_abs,← dist_eq]
      exact ((continuous_const.dist hf).continuousOn.integrableOn_compact
        compact_region).mono_set hsk
    refine ⟨_,(hb x hx).smul g measureReal_nonneg,
      fun z => ∫ y in S, D y z ∂κ G,hD.integral_prod_right,?_,?_⟩
    · rw [← integral_integral_swap hD]
      refine le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const (hfin hsk) ?_)
      intro y hy
      change ‖dist (f x) (f y)‖ ≤ ε
      rw [Real.norm_of_nonneg dist_nonneg]
      exact le_of_lt (hs hy)
    · intro z
      have hz : Integrable (fun _ => f x z) ((κ G).restrict S) :=
        (integrableOn_const (C := f x z) (hfin hsk).ne).integrable
      rw [smul_apply_of_nonneg _ _ measureReal_nonneg,← smul_eq_mul,← setIntegral_const,
        ← integral_sub hz ((hi z).mono_set hsk)]
      exact norm_integral_le_integral_norm (μ := (κ G).restrict S) (fun y => f x z - f y z)

private theorem clip {d : ℝ} {V Q : Profile G} (hv : Cheap C V d) (hl : Q.Lsc)
    (he : ∀ z, Q z = min (∫ y in region G, f y z ∂κ G) (V z)) :
    Cheap C Q (b+d) := by
  have step (n : ℕ) : ∃ W, Cheap C W (b+d) ∧ dist W Q ≤ 1 / (n+1 : ℝ) := by
    obtain ⟨P,hp,e,ie,be,h⟩ := approx g hf hm hi hb (ε := 1 / (n+1 : ℝ)) (by cash)
    refine ⟨_, hp.inf g hv,le_trans ?_ be⟩
    rw [← mass_absDiff]
    apply integral_mono (integrable _) ie
    intro z
    rw [absDiff_apply,inf_apply,he]
    cash only [h z]
  choose W hw hd using step
  refine cheap_limit g hw (hv.valid.support.mono ?_) hl ?_ tendsto_const_nhds
  · intro z; rw [he]; exact min_le_right _ _
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hd tendsto_one_div_add_atTop_nhds_zero_nat

end approximation

private theorem windows (g : C.Good) (hb : C.Bands) :
    ∃ D, 0 ≤ D ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1/64 →
    ∃ V, Cheap C V D ∧ ∀ z, V z = if z.t ∈ Ioo a b then 1 else 0 := by
  let s : Set (Z G) := Z.t ⁻¹' Ioo 0 (1/8)
  have sm : MeasurableSet s := measurableSet_Ioo.preimage Z.continuous_t.measurable
  have sub : s ⊆ ambient G := by
    intro z hz
    exact ⟨(show -1 ≤ (0:ℝ) by cash).trans hz.1.le, hz.2.le.trans (by cash)⟩
  let V := box s 1
  have hon : V.On s := box_on _ _
  have app (z : Z G) : V z = if z.t ∈ Ioo 0 (1/8) then 1 else 0 := by
    rw [show V z = _ from box_apply _ _ sm (compact_ambient.isBounded.subset sub)]
    split
    · rename_i hz; rw [indicator_of_mem (show z ∈ s from hz)]; simp
    · rename_i hz; rw [indicator_of_notMem (show z ∉ s from hz)]
  have hv : Valid C V := by
    have he : rootOf V = V := by
      ext z; rw [rootOf_apply,app]; split <;> simp
    exact ⟨hon.subset sub,he.symm ▸ (show C.Regular V from hb)⟩
  have hn := hv.nonneg g
  have shift (x : ℝ) (hx : |x| ≤ 1/4) :
      Cheap C (V.tr (Z.e x)) (3 * A C V) := by
    have hl : Local (V.tr (Z.e x)) := by
      intro z hz
      have h : (z * (Z.e x)⁻¹).t ∈ Ioo 0 (1/8) := hon hz
      rw [Z.t_mul,Z.t_inv,Z.t_e] at h
      change z.t ∈ Icc (-1) 1
      constructor <;> cash only [hx,h.1,h.2]
    have ht : Z.e x ∈ ambient G := by
      change x ∈ Icc (-1) 1
      constructor <;> cash only [hx]
    exact (hv.cheap.tr g hl).mono (mul_le_mul_of_nonneg_right (freq_le ht) hn)
  refine ⟨3 * A C V + 3 * A C V,by cash only [hn],fun a b ha hab hb => ?_⟩
  refine ⟨_,(shift a (by cash)).inf g (shift (b-1/8) (by cash)),fun z => ?_⟩
  simp only [inf_apply,tr_apply,app,Z.t_mul,Z.t_inv,Z.t_e,mem_Ioo]
  split_ifs <;> grind

private theorem clip_shift (g : C.Good)
    {U : Profile G} (hU : Valid C U) (hs : U.On (narrow G))
    {w : Z G → ℝ} (hw : Continuous w) (hn : ∀ y, 0 ≤ w y)
    {b : ℝ} (hb : ∀ y, w y * y.freq ≤ b)
    {d : ℝ} {V Q : Profile G} (hv : Cheap C V d) (hl : Q.Lsc)
    (he : ∀ z, Q z = min (∫ y in region G, w y * U.tr y z ∂κ G) (V z)) :
    Cheap C Q (b * A C U + d) := by
  let f (y : Z G) := w y • U.tr y
  have hf : Continuous f := hw.smul (by fun_prop)
  have eq (y z) : f y z = w y * U.tr y z :=
    smul_apply_of_nonneg _ _ (hn y)
  have hm : Measurable (fun p : Z G × Z G => f p.1 p.2) := by
    simp only [eq,tr_apply]
    exact (hw.measurable.comp measurable_fst).mul (U.measurable.comp (by fun_prop))
  refine clip g hf hm ?_ ?_ hv hl ?_
  · intro z
    have mz : Measurable (fun y => f y z) := hm.comp (measurable_id'.prodMk measurable_const)
    have hi : IntegrableOn (fun y => w y * U.height) (region G) (κ G) :=
      (hw.mul continuous_const).continuousOn.integrableOn_compact compact_region
    refine hi.integrable.mono' mz.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg ((f y).nonneg z),eq]
    exact mul_le_mul_of_nonneg_left (U.le_height _) (hn y)
  · intro y hy
    refine ((hU.cheap.tr g (region_tr hs hy)).smul g (hn y)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb y) (hU.nonneg g)
  · intro z; simp only [eq]; exact he z

open WaveSum

/-- Uniform budget for a pair of strips in a subinterval of the first cell. -/
public theorem cheap_strip (g : C.Good) (hb : C.Bands) :
    ∃ K, 0 ≤ K ∧ ∀ (q r : ℍ) (a b : ℝ), 0 ≤ a → b ≤ 1/64 →
      Cheap C (strip G q a b * strip G r a b) (K * (‖q‖ * ‖r‖)) := by
  obtain ⟨D,hD,hwin⟩ := windows g hb
  obtain ⟨U,hU,hs,hdec⟩ := deconvolve g
  have hk : 0 ≤ 200 * A C U + 144 * D := by cash only [hD,hU.nonneg g]
  refine ⟨_,hk,fun q r a b ha hb => ?_⟩
  have hm : 0 ≤ ‖q‖ * ‖r‖ := by positivity
  rcases le_or_gt b a with h|h
  · have e : strip G q a b * strip G r a b = 0 := by
      rw [strip_short _ _ _ _ h]
      ext; simp
    rw [e]
    exact (cheap_zero g).mono (mul_nonneg hk hm)
  obtain ⟨V,hv,hev⟩ := hwin a b ha h hb
  obtain ⟨w,hw,hn,hb',he⟩ := hdec q r
  have hc : 0 ≤ 144 * (‖q‖ * ‖r‖) := by positivity
  refine Cheap.mono (clip_shift g hU hs hw hn hb' (hv.smul g hc)
    ((lsc_strip _ _ _ _).mul (lsc_strip _ _ _ _)) ?_) (by cash only)
  intro z
  rw [mul_apply,strip_apply,strip_apply,smul_apply_of_nonneg _ _ hc,hev]
  split
  · rename_i hz
    have h0 := ha.trans_lt hz.1
    rw [he z ⟨h0,hz.2.trans_le hb⟩,mul_one,div_mul_div_comm,← sq,z.rho_sq]
    have hf : 1 ≤ z.freq := Real.one_le_exp_iff.mpr h0.le
    cash only [hf,hc,(harm_span q r z.g).2]
  · rw [mul_zero,mul_zero,min_eq_right]
    exact integral_nonneg (fun y => mul_nonneg (hn y) ((U.tr y).nonneg z))

end OAI.NumberTheory.BSD.WaveBudget
