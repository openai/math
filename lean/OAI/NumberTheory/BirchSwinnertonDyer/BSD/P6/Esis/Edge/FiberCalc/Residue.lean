module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Operator

/-!
# Residue integral

If $F,G$ integrable on the torus and $D F = G$ off a finite set,
and $F$ has at worst simple poles, we compute $\int G$
as $2\pi i$ times the sum of the residues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc

open Filter Set MeasureTheory Complex
open scoped Real
open scoped Topology ComplexConjugate


variable {z : ℂ} {K : Set (Row ℝ)} {F G : Row ℝ → ℂ} {a : Row ℝ}

private lemma dust_value (hz : 0 < z.im) (ha : K ∈ 𝓝 a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∫ x in K, dust z a r x = z.im⁻¹ * -π := by
  filter_upwards [self_mem_nhdsWithin,cut_support hz a ha] with r hr hs
  rw [← dust_integral hz a hr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => (hs x hx).2

private lemma imul (hi : IntegrableOn F K) {g : Row ℝ → ℝ}
    (h : Continuous g) (hK : IsCompact K) :
    Integrable (fun x => F x * g x) (volume.restrict K) :=
  hi.mul_continuousOn (by fun_prop) hK

lemma tends_dust (hz : 0 < z.im) (hK : IsCompact K) (ha : K ∈ 𝓝 a)
    (hi : IntegrableOn F K) {c : ℂ} (hc : Tendsto F (𝓝[≠] a) (𝓝 c)) :
    Tendsto (fun r => ∫ x in K, F x * dust z a r x)
      (𝓝[>] 0) (𝓝 (c * ((z.im⁻¹ * -π : ℝ) : ℂ))) := by
  let C := z.im⁻¹ * π
  have hp : 0 < C := by unfold C; positivity
  intro U hU
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  let δ := ε / 2 / C
  have hd : 0 < δ := by unfold δ; positivity
  have hv : {x | x ≠ a → dist (F x) c < δ} ∈ 𝓝 a :=
    eventually_nhdsWithin_iff.mp (hc.eventually (Metric.ball_mem_nhds c hd))
  rw [mem_map]
  filter_upwards [dust_value hz ha,cut_support hz a hv] with r hr h
  have cont := (dust_cont (z:=z) a r).continuousOn (s:=K)
  have di := cont.integrableOn_compact (μ:=volume) hK
  rw [mem_preimage]
  apply hs
  rw [Metric.mem_ball,dist_eq_norm,← hr,← integral_complex_ofReal,
      ← integral_const_mul,
      ← integral_sub]
  rotate_left
  · exact imul hi (dust_cont _ _) hK
  · exact di.integrable.ofReal.const_mul c
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le
    (di.integrable.const_mul (-δ)) _)
  · rw [integral_const_mul,hr,mul_neg, neg_mul_neg]
    change δ * C < ε
    rw [show δ*C=ε/2 from div_mul_cancel₀ _ hp.ne']
    linarith
  · have e : ∀ᵐ x ∂(volume.restrict K), x ≠ a := by simp [ae_iff]
    filter_upwards [e] with x hx
    by_cases u : x ∈ {x | x ≠ a → dist (F x) c < δ}
    · rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (dust_nonpos ..), neg_mul, ← mul_neg, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (u hx).le (neg_nonneg.mpr (dust_nonpos ..))
    · simp [(h x u).2]

def flux (z : ℂ) (F G : Row ℝ → ℂ) (a : Row ℝ) (r : ℝ) (x : Row ℝ) : ℂ :=
  G x * cut z a r x +
    (conj z-z) * ((F x * coord z (x-a)) * dust z a r x)

private lemma reg_int (hK : IsCompact K) (hi : IntegrableOn F K) :
    IntegrableOn (fun x => F x * coord z (x-a)) K :=
  hi.mul_continuousOn (by fun_prop) hK

lemma flux_int (hK : IsCompact K) (hi : IntegrableOn F K) (hj : IntegrableOn G K)
    (r : ℝ) : IntegrableOn (flux z F G a r) K :=
  (imul hj (cut_cont _ _) hK).add
    ((imul (reg_int hK hi) (dust_cont _ _) hK).const_mul _)

private lemma cut_zero (hz : 0 < z.im) (hK : IsCompact K) (hj : IntegrableOn G K) :
    Tendsto (fun r => ∫ x in K, G x * cut z a r x) (𝓝[>] 0) (𝓝 0) := by
  rw [← show ∫ _ : Row ℝ in K, (0:ℂ) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ =>
    (imul hj (cut_cont _ _) hK).aestronglyMeasurable) (.of_forall fun _ =>
      .of_forall fun x => ?_) hj.integrable.norm ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (cut_norm ..)
  · have e : ∀ᵐ x ∂(volume.restrict K), x ≠ a := by simp [ae_iff]
    filter_upwards [e] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_support hz a ((isOpen_ne_fun continuous_id
      (continuous_const (y := x))).mem_nhds (Ne.symm hx))] with r h
    simp [(h x (by simp)).1]

lemma tends_flux (hz : 0 < z.im) (hK : IsCompact K) (ha : K ∈ 𝓝 a)
    (hi : IntegrableOn F K) (hj : IntegrableOn G K)
    {c : ℂ} (hc : Tendsto (fun x => F x * coord z (x-a)) (𝓝[≠] a) (𝓝 c)) :
    Tendsto (fun r => ∫ x in K, flux z F G a r x)
      (𝓝[>] 0) (𝓝 (2*π*I*c)) := by
  have t := (cut_zero (a:=a) hz hK hj).add
    ((tends_dust hz hK ha (reg_int hK hi) hc).const_mul (conj z-z))
  convert! t using 2
  · rename_i r
    unfold flux
    rw [integral_add,integral_const_mul]
    · exact imul hj (cut_cont _ _) hK
    · exact (imul (reg_int hK hi) (dust_cont _ _) hK).const_mul _
  · have : conj z-z = -2*I*z.im := by apply Complex.ext <;> simp; ring
    push_cast
    rw [this]
    rw [zero_add]
    field_simp [show (z.im : ℂ) ≠ 0 by exact_mod_cast hz.ne']

def Agrees (a b : Row ℝ) (F : Row ℝ → ℂ) : Prop :=
  ∀ (i : Fin 2) (x : Fin 1 → ℝ),
    F (i.insertNth (b i) x) = F (i.insertNth (a i) x)

lemma integral_zero {b : Row ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasD z F x (G x))
    (hp : Agrees a b F) (hi : IntegrableOn G (Icc a b)) :
    ∫ x in Icc a b, G x = 0 := by
  let c : Fin 2 → ℂ := ![1,-z]
  let f (i : Fin 2) (x) := c i * F x
  let f' (i : Fin 2) x := c i • fderiv ℝ F x
  have h : EqOn (fun x => ∑ i, f' i x (Pi.single i 1)) G (Icc a b) := by
    intro x hx
    simp [f',c,Fin.sum_univ_two,← sub_eq_add_neg]
    exact (hd x hx).eqn
  rw [← setIntegral_congr_fun measurableSet_Icc h,
      integral_divergence_of_hasFDerivAt_off_countable' (n:=1) a b hab f f'
        ∅ countable_empty]
  · refine Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_
    simp_rw [f,hp i]
  · exact fun i => continuousOn_const.mul fun x hx =>
      (hd x hx).diff.continuousAt.continuousWithinAt
  · intro x hx i
    exact (hd x ⟨fun _ => (hx.1 _ (mem_univ _)).1.le,
      fun _ => (hx.1 _ (mem_univ _)).2.le⟩).diff.hasFDerivAt.const_mul _
  · exact hi.congr_fun h.symm measurableSet_Icc

lemma residue_box (hz : 0 < z.im) {b : Row ℝ} (hab : a ≤ b)
    {s : Finset (Row ℝ)} (hs : ∀ p ∈ s, ∀ i, p i ∈ Ioo (a i) (b i))
    (hi : IntegrableOn F (Icc a b)) (hj : IntegrableOn G (Icc a b))
    (hp : Agrees a b F)
    (hd : ∀ x ∈ Icc a b, x ∉ s → HasD z F x (G x))
    {R : Row ℝ → ℂ}
    (hR : ∀ p ∈ s, Tendsto (fun x => F x * coord z (x-p)) (𝓝[≠] p) (𝓝 (R p))) :
    ∫ x in Icc a b, G x = 2*π*I * ∑ p ∈ s, R p := by
  classical
  induction s using Finset.induction_on generalizing F G with
  | empty => simpa using integral_zero hab (fun x hx => hd x hx (by simp)) hp hj
  | @insert p s hps ih =>
    let U := univ.pi fun i => Ioo (a i) (b i)
    have hun : U ∈ 𝓝 p := by
      apply set_pi_mem_nhds finite_univ
      intro i _
      exact isOpen_Ioo.mem_nhds (hs p (by simp) i)
    have hn : Icc a b ∈ 𝓝 p := mem_of_superset hun fun x hx =>
      ⟨fun _ => (hx _ (mem_univ _)).1.le, fun _ => (hx _ (mem_univ _)).2.le⟩
    have hn' : U \ ↑s ∈ 𝓝 p :=
      inter_mem hun (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hps)
    rw [Finset.sum_insert hps, mul_add, ← sub_eq_iff_eq_add']
    refine tendsto_nhds_unique
      ((tends_flux hz isCompact_Icc hn hi hj (hR p (by simp))).const_sub _)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,cut_support hz p hn'] with r hr hc
    have fi := flux_int (z:=z) (a:=p) isCompact_Icc hi hj r
    rw [← integral_sub hj fi]
    refine (ih (F:=fun x => F x - F x * cut z p r x)
      (fun x hx => hs x (by simp [hx]))
      (hi.integrable.sub (imul hi (cut_cont ..) isCompact_Icc))
      (hj.integrable.sub fi) ?_ ?_ ?_).symm
    · intro i x
      dsimp only
      rw [(hc (i.insertNth (b i) x) (fun h => (by
        have e := (h.1 i (mem_univ _)).2; simp at e))).1,
        (hc (i.insertNth (a i) x) (fun h => (by
        have e := (h.1 i (mem_univ _)).1; simp at e))).1, hp i x]
    · intro x hx hs
      simp only [Pi.sub_apply, flux]
      by_cases xp : x = p
      · subst x
        have e := cut_center (z:=z) p hr
        simp only [sub_self,map_zero,mul_zero,zero_mul,add_zero,e.eq_of_nhds,ofReal_one,mul_one]
        apply (HasD.const 0).congr
        filter_upwards [e] with x hx
        simp [hx]
      · have dx := hd x hx (by simp [xp,hs])
        convert dx.sub (dx.mul (cut_hasD p r x)) using 1
        ring
    · intro q hq
      have hzero := (hc q (fun h => h.2 hq)).1
      have hh : Tendsto (fun x => 1 - (cut z p r x : ℂ)) (𝓝[≠] q) (𝓝 1) := by
        simpa [ContinuousWithinAt,hzero] using
          (show Continuous fun x => 1 - (cut z p r x : ℂ) from
            continuous_const.sub (continuous_ofReal.comp (cut_cont ..))).continuousWithinAt
            (x:=q) (s:=({q}ᶜ))
      rw [← mul_one (R q)]
      apply ((hR q (by simp [hq])).mul hh).congr
      intro
      ring

lemma proj_meas (a : Row ℝ) :
    MeasurePreserving proj (volume.restrict (Icc a (a+1))) := by
  rw [volume_pi,← Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc,
      Measure.restrict_pi_pi]
  exact measurePreserving_pi _ (fun _ => (volume : Measure UnitAddCircle)) fun i => AddCircle.measurePreserving_mk 1 (a i)

lemma proj_agrees (a : Row ℝ) (f : Tor → ℂ) : Agrees a (a+1) (f ∘ proj) := by
  intro i x
  simp only [Function.comp_apply,Pi.add_apply,Pi.one_apply]
  apply congrArg f
  ext j
  induction j using Fin.succAboveCases i <;> simp [proj_apply]

private def lift (a : Row ℝ) (p : Tor) : Row ℝ :=
  fun i => (AddCircle.equivIco 1 (a i) (p i)).val

private lemma proj_lift (a : Row ℝ) : Function.LeftInverse proj (lift a) := by
  intro p
  ext i
  exact (AddCircle.equivIco 1 (a i)).symm_apply_apply (p i)

lemma infinite_circle : Infinite UnitAddCircle := by
  have : Infinite (Ico (0:ℝ) (0+1)) := (Ico_infinite (by norm_num)).to_subtype
  exact Infinite.of_surjective _ (AddCircle.equivIco (1:ℝ) 0).surjective

private lemma avoid (s : Finset Tor) :
    ∃ a : Row ℝ, ∀ p ∈ s, ∀ i, proj a i ≠ p i := by
  have := infinite_circle
  choose p hp using fun i => (s.finite_toSet.image (fun p => p i)).exists_notMem
  obtain ⟨a,rfl⟩ := proj_surjective p
  exact ⟨a,fun p h i he => hp i ⟨p,h,he.symm⟩⟩

private lemma lift_inside {p : Tor} (hp : ∀ i, proj a i ≠ p i) (i) :
    lift a p i ∈ Ioo (a i) ((a+1) i) := by
  have h : lift a p i ∈ Ico (a i) (a i+1) := (AddCircle.equivIco 1 (a i) (p i)).property
  exact ⟨h.1.lt_of_ne (fun e => hp i (by
    conv_rhs => rw [← proj_lift a p]
    rw [proj_apply,proj_apply,e])),h.2⟩

private lemma lift_proj {x} (hx : x ∈ Icc a (a+1)) (hp : ∀ i, proj a i ≠ proj x i) :
    lift a (proj x) = x := by
  ext i
  have h : x i ∈ Ico (a i) (a i+1) :=
    ⟨hx.1 i,(hx.2 i).lt_of_ne (fun e => hp i (by simp [proj_apply,e]))⟩
  exact congrArg Subtype.val ((AddCircle.equivIco 1 (a i)).apply_symm_apply ⟨_,h⟩)

lemma residue (hz : 0 < z.im) (s : Finset Tor) {f g : Tor → ℂ}
    (hi : Integrable f) (hj : Integrable g)
    (hd : ∀ x, proj x ∉ s → HasD z (f ∘ proj) x (g (proj x)))
    (R : Tor → ℂ)
    (hR : ∀ x, proj x ∈ s →
      Tendsto (fun y => f (proj y) * coord z (y-x)) (𝓝[≠] x) (𝓝 (R (proj x)))) :
    ∫ p, g p = 2*π*I * ∑ p ∈ s, R p := by
  classical
  obtain ⟨a,ha⟩ := avoid s
  have μ := proj_meas a
  have e : ∫ p, g p = ∫ x in Icc a (a+1), (g ∘ proj) x := by
    rw [← μ.map_eq,integral_map μ.measurable.aemeasurable (by
      rw [μ.map_eq]; exact hj.aestronglyMeasurable)]
    rfl
  rw [e,residue_box (R := R ∘ proj) (s := s.image (lift a)) hz
    (by intro i; simp) _
    ((μ.integrable_comp hi.aestronglyMeasurable).mpr hi)
    ((μ.integrable_comp hj.aestronglyMeasurable).mpr hj) (proj_agrees a f) _ _,
    Finset.sum_image (proj_lift a).injective.injOn]
  · simp only [Function.comp_apply, proj_lift a _]
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact lift_inside (ha _ hp)
  · exact fun x hx hn => hd x fun h =>
      hn (Finset.mem_image.mpr ⟨_,h,lift_proj hx (ha _ h)⟩)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hR _ (by rwa [proj_lift a p])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc
