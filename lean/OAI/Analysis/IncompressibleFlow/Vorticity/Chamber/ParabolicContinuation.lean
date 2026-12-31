module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicSystem
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicSmoothing
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Fourier.RectangularTorus.Integral

/-! # Positive-viscosity chamber: wellposedness

We complete the local theory by showing continuation given sup bounds,
consistency of real and complex solutions, and preservation of the closed
two-forms with mean-zero constraint.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber

open scoped FastVorticity
open RCLike (re)

/-! ## Sup-norm criterion -/

section
variable {𝕜 : Type} [RCLike 𝕜] {a b t L : ℝ} {k n : ℕ}
  {ν σ : ℝ → 𝕜} {H F w : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}

variable [KernelTheory]

theorem Admissible.regular (h : Admissible k L a b ν σ H F) (hf : SpatiallyPeriodic k L f)
    (B : ℝ) (ha : ∀ t ∈ Ico a b, MildSpeedRegular k L ν σ H F a f t →
      ∀ x, ‖chamberSpeed L ν σ H F a f t x‖ ≤ B) :
    MildSpeedRegular k L ν σ H F a f b := by
  obtain ⟨K₀, hl⟩ := h.visc.exists_lower
  obtain ⟨M, hM⟩ := h.speed.bdd
  obtain ⟨N, hN⟩ := h.hH.bdd
  obtain ⟨P, hP⟩ := h.hF.bdd
  obtain ⟨c, _, hc⟩ := bootstrap_high 𝕜 k
  obtain ⟨K, hK, hK₀, hKM, hKN, hKP, hKB, hKf⟩ :
      ∃ K : ℝ, 2 ≤ K ∧ K₀ ≤ K ∧ M * L ≤ K ∧ N ≤ K ∧ P ≤ K ∧ B ≤ K ∧ bcNorm k f ≤ K := by
    apply Eventually.exists (f := atTop)
    simp only [eventually_and, eventually_ge_atTop, and_self]
  cases k with
  | zero => exact False.elim (by simpa using h.hk)
  | succ n =>
    have hs := h.setup
    suffices hp : ∀ t ∈ Ico a b, ∀ u,
        CxPer (n+1 : ℕ) L u (Icc a t) →
        MildVorticityEquation ν (inducedSpeed L σ H u) F u (Icc a t) → u a = f →
        bcNorm (n+1) (u t) ≤ K ^ c by
      obtain ⟨u, hu, he, hi⟩ := hs.exists_of_prior hf ⟨_, hp⟩
      exact (h.success hu he hi).1
    intro t ht u hu he hi
    have h' := h.mono (Ico_subset_Icc_self ht)
    have hs := Icc_subset_Icc (le_refl a) ht.2.le
    obtain ⟨hr, eq⟩ := h'.success hu he hi
    exact hc hK h.hL h'.speed
      (fun s h => (mul_le_mul_of_nonneg_right (hM _ (hs h)) h'.hL.le).trans hKM)
      ht.1 h'.visc ((hl.weaken hK₀).mono hs) h'.hH h'.hF hu he (by rwa [hi])
      (fun s h => (hN _ (hs h)).trans hKN)
      (fun s h => (hP _ (hs h)).trans hKP)
      (fun s h x => by
        rw [eq h]
        exact (ha s ⟨h.1, h.2.trans_lt ht.2⟩ (hr.mono h.2) x).trans hKB)
      t (right_mem_Icc.mpr ht.1)

theorem Admissible.upgrade (h : Admissible k L a b ν σ H F) (hf : SpatiallyPeriodic k L f)
    (hr : MildSpeedRegular 2 L ν σ H F a f b) :
    MildSpeedRegular k L ν σ H F a f b := by
  obtain ⟨B, hb⟩ := CxPer.bdd (k := 2) hr.cx h.hL isCompact_Icc
  refine h.regular hf B (fun t ht _ x => ?_)
  have ht' := Ico_subset_Icc_self ht
  exact (SpatiallyPeriodic.norm_le (k := 2) (hr.cx.slice t ht') h.hL x).trans (hb _ ht')

theorem Visc.active_iff (h : Visc ν (Icc a b)) (hL : 0 < L)
    (hs : BRCOn σ (Icc a b)) (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) :
    VorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b) ↔
      MildVorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b) :=
  h.vorts_iff hL
    ((hH.inducedSpeed (hw.cxRPer hL isCompact_Icc) hL hs).of_le (by decide))
    (hF.of_le (by decide)) hw

theorem Visc.speed_iff {k : ℕ∞ω} (h : Visc ν (Icc a b)) (hk : 2 ≤ k) (hL : 0 < L)
    (hs : BRCOn σ (Icc a b)) (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b)) :
    SpeedRegular k L ν σ H F a f b ↔ MildSpeedRegular k L ν σ H F a f b :=
  ⟨fun hr => ⟨hr.cx, (h.active_iff hL hs hH hF (hr.cx.of_le hk)).mp hr.eqn⟩,
    fun hr => ⟨hr.cx, (h.active_iff hL hs hH hF (hr.cx.of_le hk)).mpr hr.eqn⟩⟩

theorem parabolicSpeed : SpeedTheory where
  eq_chamber_mild_speed hL hab hn hs hH hF :=
    Admissible.eq ⟨le_rfl, hL, hab, hn.diffusive, hs, hH, hF⟩
  mild_regular_of_bound_speed hk hL hab hn hs hH hF :=
    Admissible.regular ⟨hk, hL, hab, hn.diffusive, hs, hH, hF⟩
  eq_chamber_speed hL hab hn hs hH hF hw he :=
    Admissible.eq ⟨le_rfl, hL, hab, hn.diffusive, hs.histOn measurableSet_Icc,
      CxRPer.measPer hH hL measurableSet_Icc, CxRPer.measPer hF hL measurableSet_Icc⟩ hw
      ((hn.active_iff hL hs hH hF hw).mp he)
  regular_of_bound_speed {𝕜} _ {a b L ν σ H F f k} hk hk' hL hab hn hs hH hF hf B ha := by
    have adm (m : ℕ) (hm : 2 ≤ m) (hle : m ≤ k) : Admissible m L a b ν σ H F :=
      ⟨hm, hL, hab, hn.diffusive, hs.histOn measurableSet_Icc,
        (hH.of_le hle).measPer hL measurableSet_Icc,
        (hF.of_le hle).measPer hL measurableSet_Icc⟩
    have up (t) (ht : t ∈ Icc a b) (hr : MildSpeedRegular 2 L ν σ H F a f t) :
        SpeedRegular k L ν σ H F a f t := by
      have hsub := Icc_subset_Icc (le_refl a) ht.2
      refine ⟨cxPer_of_ge (n := 2) hk hk' (fun m hm hle => ?_),
        ((hn.mono hsub).active_iff hL (hs.mono hsub)
          ((hH.of_le hk).mono hsub) ((hF.of_le hk).mono hsub) hr.cx).mpr hr.eqn⟩
      exact (((adm m hm hle).mono ht).upgrade (hf.of_le hle) hr).cx
    exact up b (right_mem_Icc.mpr hab) ((adm 2 le_rfl hk).regular (hf.of_le hk) B
      (fun t ht hr => ha t ht (up t (Ico_subset_Icc_self ht) hr)))
end

/-! ## Comparing real and complex equations

Forward implication by the mild equation; reverse by a sup-norm continuation
argument, using that every real solution on a prefix agrees with the restriction
of the given complex solution. Thus real inputs can be analyzed interchangeably
over either field.
-/

section
variable {a b L : ℝ} {ν σ : ℝ → ℝ} {k : ℕ∞ω}
  {H F v w : ℝ → R3 → R3} {f : R3 → R3}

theorem Diffusive.ofReal (h : Diffusive ν (Icc a b)) :
    Diffusive (Complex.ofReal ∘ ν) (Icc a b) where
  toHistOn := h.toHistOn.map Complex.ofRealCLM
  pos := h.pos
  sector t ht := by simpa using h.sector t ht

theorem Visc.ofReal (h : Visc ν (Icc a b)) : Visc (Complex.ofReal ∘ ν) (Icc a b) where
  cont := fun t ht => Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (h.cont t ht)
  bdd := h.bdd.imp fun _ hb t ht => by simpa using hb t ht
  pos := h.pos
  sector t ht := by simpa using h.sector t ht

theorem inducedSpeed_complexify :
    inducedSpeed L (Complex.ofReal ∘ σ) (complexify ∘ H) (complexify ∘ w) =
      complexify ∘ inducedSpeed L σ H w := by
  funext t x
  simp only [inducedSpeed, complexify, Function.comp_apply, Function.comp_def, biotSavart_ofRealVec,
    Pi.add_apply, Pi.smul_apply, map_add, Complex.coe_smul, map_smul]

theorem Diffusive.heat_complexify (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (x : R3) :
    heat (elapsed (Complex.ofReal ∘ ν) b a) (complexify f) x =
      ofRealVec ℂ (heat (elapsed ν b a) f x) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [complexify]
  have hz : 0 < elapsed ν b a := h.pos_elapsed hab
  have he : elapsed (Complex.ofReal ∘ ν) b a = RCLike.ofReal (elapsed ν b a) := by
    exact Complex.ofRealLI.intervalIntegral_comp_comm _
  rw [he, heat_ofReal hz, heat, heat, ite_eq_right hz.ne',
    ite_eq_right hz.ne', convolution, convolution]
  refine Eq.trans ?_ ((ofRealVecLI ℂ).integral_comp_comm _)
  exact integral_congr_ae (Eventually.of_forall fun y => ((ofRealVecLI ℂ).map_smul _ _).symm)

theorem Diffusive.mild_complexify (h : Diffusive ν (Icc a b))
    (he : MildVorticityEquation ν v F w (Icc a b)) :
    MildVorticityEquation (Complex.ofReal ∘ ν) (complexify ∘ v) (complexify ∘ F) (complexify ∘ w)
      (Icc a b) := by
  intro s hs t ht hst x
  change ofRealVec ℂ (w t x) =
    heat (elapsed _ t s) (complexify (w s)) x + _
  rw [he s hs t ht hst, map_add, (h.restrict hs.1 ht.2).heat_complexify hst]
  congr 1
  refine ((ofRealVecLI ℂ).intervalIntegral_comp_comm _).symm.trans ?_
  refine Volterra.integral_congr_Ioo hst (fun r hr => ?_)
  have heq : -lieTwo ((complexify ∘ v) r) ((complexify ∘ w) r) + (complexify ∘ F) r =
      complexify (-lieTwo (v r) (w r) + F r) := by
    funext x
    change -lieTwo (fun y => ofRealVec ℂ (v r y)) (fun y => ofRealVec ℂ (w r y)) x + _ =
      ofRealVec ℂ (-lieTwo (v r) (w r) x + F r x)
    rw [lieTwo_ofRealVec, map_add, map_neg]
    rfl
  rw [heq]
  exact ((h.restrict (hs.1.trans hr.1.le) ht.2).heat_complexify hr.2.le x).symm

theorem cxPer_complexify_iff (hL : 0 < L) (hk : k ≤ ∞) :
    CxPer k L (complexify ∘ w) (Icc a b) ↔ CxPer k L w (Icc a b) := by
  refine ⟨fun hc => ?_, fun hc => hc.lin0 hL (.map (ofRealVec ℂ)) hk⟩
  refine (hc.lin0 hL (.map (reVec ℂ)) hk).congr (fun t _ => ?_)
  exact funext (fun _ => (reVec_ofRealVec _).symm)

theorem Admissible.complex_admissible (h : Admissible 2 L a b ν σ H F) :
    Admissible 2 L a b (Complex.ofReal ∘ ν) (Complex.ofReal ∘ σ)
      (complexify ∘ H) (complexify ∘ F) :=
  ⟨le_rfl, h.hL, h.hab, h.visc.ofReal, h.speed.map Complex.ofRealCLM,
    h.hH.lin h.hL measurableSet_Icc (.map (ofRealVec ℂ)) le_rfl,
    h.hF.lin h.hL measurableSet_Icc (.map (ofRealVec ℂ)) le_rfl⟩

variable [KernelTheory]

private theorem mild_forward (h : Admissible 2 L a b ν σ H F)
    (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (hr : MildSpeedRegular k L ν σ H F a f b) :
    MildSpeedRegular k L (Complex.ofReal ∘ ν) (Complex.ofReal ∘ σ)
        (complexify ∘ H) (complexify ∘ F) a (complexify f) b ∧
    EqOn (complexify ∘ chamberSpeed L ν σ H F a f)
      (chamberSpeed L (Complex.ofReal ∘ ν) (Complex.ofReal ∘ σ)
        (complexify ∘ H) (complexify ∘ F) a (complexify f)) (Icc a b) := by
  have hc := (cxPer_complexify_iff h.hL hk').mpr hr.cx
  have he := h.visc.mild_complexify hr.eqn
  rw [← inducedSpeed_complexify] at he
  obtain ⟨hr', e⟩ := h.complex_admissible.success (hc.of_le hk) he
    (show _ = complexify f by simp)
  exact ⟨⟨hc.congr e.symm, hr'.eqn⟩, e⟩

theorem Admissible.mild_complex (h : Admissible 2 L a b ν σ H F)
    (hk : 2 ≤ k) (hk' : k ≤ ∞) :
    (MildSpeedRegular k L ν σ H F a f b ↔
      MildSpeedRegular k L (Complex.ofReal ∘ ν) (Complex.ofReal ∘ σ)
        (complexify ∘ H) (complexify ∘ F) a (complexify f) b) ∧
    (MildSpeedRegular k L ν σ H F a f b →
      EqOn (complexify ∘ chamberSpeed L ν σ H F a f)
        (chamberSpeed L (Complex.ofReal ∘ ν) (Complex.ofReal ∘ σ)
          (complexify ∘ H) (complexify ∘ F) a (complexify f)) (Icc a b)) := by
  refine ⟨⟨fun hr => (mild_forward h hk hk' hr).1, fun hc => ?_⟩,
    fun hr => (mild_forward h hk hk' hr).2⟩
  have hc₂ := hc.cx.of_le hk
  obtain ⟨B, hb⟩ := CxPer.bdd (k := 2) hc₂ h.hL isCompact_Icc
  have hf : SpatiallyPeriodic 2 L f := by
    have hi := hc₂.slice a (left_mem_Icc.mpr h.hab)
    rw [chamberSpeed_initial] at hi
    simpa only [complexify, Function.comp_def, reVec_ofRealVec] using
      hi.lin0 h.hL (.map (reVec ℂ))
  have hr := h.regular hf B (by
    intro t ht hr x
    have ht' := Ico_subset_Icc_self ht
    have he := (mild_forward (h.mono ht') le_rfl (by decide) hr).2 (right_mem_Icc.mpr ht.1)
    rw [← norm_ofRealVec (𝕜 := ℂ)]
    exact (congrArg norm (congrFun he x)).trans_le
      ((SpatiallyPeriodic.norm_le (k := 2) (hc₂.slice t ht') h.hL x).trans (hb _ ht')))
  have e := (mild_forward h le_rfl (by decide) hr).2
  exact ⟨(cxPer_complexify_iff h.hL hk').mp (hc.cx.congr e), hr.eqn⟩

theorem parabolicExist [SpeedTheory] : ExistCore where
  vorts_iff_mild hL _ hn := hn.vorts_iff hL
  solve_vorts hk hk' hL hab hn := hn.solve_tr .lieTwo hL hab hk hk'
  eq_vorts hL _ hn := hn.eq_trSelect .lieTwo hL
  solve_impulse hk hk' hL hab hn := hn.solve_tr .lieOne hL hab hk hk'
  eq_impulse hL _ hn := hn.eq_trSelect .lieOne hL
  solve_passive hk hk' hL hab hn := hn.solve_tr .advect hL hab hk hk'
  eq_passive hL _ hn := hn.eq_trSelect .advect hL
  chamber_complex {a b L ν H F f k} hk hk' hL hab hn hH hF := by
    have hH' : CxRPer 2 L (complexify ∘ H) (Icc a b) := hH.lin0 hL (.map (ofRealVec ℂ))
    have hF' : CxRPer 2 L (complexify ∘ F) (Icc a b) := hF.lin0 hL (.map (ofRealVec ℂ))
    simp only [← speedRegular_one, ← chamberSpeed_one,
      hn.speed_iff (σ := 1) hk hL (.const 1) hH hF,
      hn.ofReal.speed_iff (σ := 1) hk hL (.const 1) hH' hF']
    have e : Complex.ofReal ∘ (1 : ℝ → ℝ) = 1 := by ext; simp
    rw [← e]
    exact Admissible.mild_complex ⟨le_rfl, hL, hab, hn.diffusive, .const 1,
      CxRPer.measPer hH hL measurableSet_Icc, CxRPer.measPer hF hL measurableSet_Icc⟩ hk hk'
end

/-! ## Linear observations -/

section
variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {a b s t : ℝ}
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
variable {k : ℕ} {L : ℝ}

variable [SecondCountableTopology E] {u S : ℝ → V d → E}

theorem Duhamel.observe (he : Duhamel ν S u (Icc a b)) (hL : 0 < L) (hab : a < b)
    (h : Diffusive ν (Icc a b)) (hu : CxPer k L u (Icc a b)) (hS : MeasPer k L S (Icc a b))
    (T : (V d → E) → F) (A : BUC k (V d) E →L[𝕜] F) (hT : ∀ f : BUC k (V d) E, T f = A f)
    (G : 𝕜 → (V d → E) → F)
    (hG : ∀ z : 𝕜, 0 < re z → ∀ f, IsPer L f →
      (∫ y, gaussianKernel z y • T (fun x => f (-y+x))) = G z f) :
    T (u b) = G (elapsed ν b a) (u a) + ∫ r in a..b, G (elapsed ν b r) (S r) := by
  have step {r} (hr : r ∈ Ico a b) (f : V d → E) (hp : IsPer L f) (g : BUC k (V d) E)
      (hf : ⇑g = f) :
      A (prop ν k k b r g) = G (elapsed ν b r) f := by
    subst f
    have hz := (h.restrict hr.1 le_rfl).pos_elapsed hr.2
    have hi := integrable_gaussianKernel (d := d) hz
    have hi' : Integrable (fun y => gaussianKernel (elapsed ν b r) y • g.shift (-y)) :=
      hi.smul_bdd ‖g‖ (g.continuous_shift.comp continuous_neg).aestronglyMeasurable
        (Eventually.of_forall (fun _ => (g.norm_shift _).le))
    rw [prop, KernelOperators.heatBUC_eq _ hz,
      KernelOperators.convBUC_apply (memLp_one_iff_integrable.mpr hi),
      ← A.integral_comp_comm hi', ← hG _ hz _ hp]
    refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
    change A (_ • _) = _ • T (g.shift (-y))
    rw [map_smul, hT]
  obtain ⟨U, _, eu⟩ := hu.exists_buc hL
  obtain ⟨S', hm, es⟩ := hS.exists_buc hL measurableSet_Icc
  have ea := left_mem_Icc.mpr hab.le
  have eq := (he.congr es eu).buc h hab.le (.inl rfl) hm
  rw [← eu b (right_mem_Icc.mpr hab.le), hT, eq, map_add,
    step ⟨le_rfl, hab⟩ (u a) (hu.per a ea) (U a) (eu a ea),
    response, ← A.intervalIntegral_comp_comm (h.integrable_prop hab.le (.inl rfl) hm)]
  congr 1
  refine Volterra.integral_congr_Ioo hab.le (fun r hr => ?_)
  have hr' := Ioo_subset_Icc_self hr
  exact step ⟨hr.1.le, hr.2⟩ _ (hS.per r hr') _ (es r hr')

theorem Duhamel.lin (he : Duhamel ν S u (Icc a b)) (hL : 0 < L)
    (h : Diffusive ν (Icc a b)) (hu : CxPer k L u (Icc a b)) (hS : MeasPer k L S (Icc a b))
    {D : (V d → E) → V d → F} (hD : BUCLin 𝕜 k D) :
    Duhamel ν (fun t => D (S t)) (fun t => D (u t)) (Icc a b) := by
  intro s hs t ht hst x
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have sub := Icc_subset_Icc hs.1 ht.2
  refine (he.mono sub).observe hL hst (h.mono sub) (hu.mono sub) (hS.mono sub)
    (fun f => D f x) ((BUC.evalCLM 𝕜 x).comp ((hD.lift 0).comp (BUC.orderCLM 𝕜 (by simp))))
    (fun _ => rfl) (fun z f => heat z (D f) x) ?_
  intro z hz f _
  have hne : z ≠ 0 := by rintro rfl; simp at hz
  rw [heat, ite_eq_right hne, convolution]
  simp_rw [hD.shift, add_comm _ x]
  simp only [sub_eq_add_neg]
  rfl

theorem Duhamel.perAvg_eq (he : Duhamel ν S u (Icc a b)) (hL : 0 < L) (hab : a ≤ b)
    (h : Diffusive ν (Icc a b)) (hu : CxPer k L u (Icc a b)) (hS : MeasPer k L S (Icc a b)) :
    perAvg L (u b) = perAvg L (u a) + ∫ r in a..b, perAvg L (S r) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  refine he.observe hL hab h hu hS (perAvg L) (BUC.perAvgCLM 𝕜 hL)
    (fun _ => rfl) (fun _ => perAvg L) ?_
  intro z hz f hp
  simp only [perAvg_comp_add_left hL hp, integral_smul_const, integral_gaussianKernel hz, one_smul]

end

/-! ## Exterior calculus in the chamber

Exterior derivative intertwines Lie transport. In particular the divergence
of the two-form solves scalar density transport; we make this argument
directly at the mild level to minimize regularity requirements.
-/

section
variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {a b s t : ℝ}
variable {L : ℝ} {v w F : ℝ → R3 → V 3 𝕜}
/-! ## Density -/

def density (v : R3 → V 3 𝕜) (f : R3 → 𝕜) (x : R3) : 𝕜 :=
  advect v f x + coordDivergence v x * f x

theorem transport_density : IsTransport (density (𝕜 := 𝕜)) := by
  refine ⟨(ContinuousLinearMap.mul 𝕜 𝕜).comp (mtraceCLM 𝕜), ⟨?_⟩⟩
  funext v f x
  change density v f x = advect v f x + mtrace (jacobian v x) * f x
  have ht : mtrace (jacobian v x) = coordDivergence v x := by simp [mtrace, coordDivergence]
  rw [density, ht]

theorem coordDivergence_source {v w F : R3 → V 3 𝕜}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 1 F)
    (hd : coordDivergence F = 0) :
    coordDivergence (-lieTwo v w + F) = -density v (coordDivergence w) := by
  funext x
  have hl := (contDiff_trAdv (hu := hv) lieTwo_op hw (k := 1) le_rfl).differentiable one_ne_zero x
  change coordDivergence (fun y => -lieTwo v w y + F y) x = -density v (coordDivergence w) x
  rw [coordDivergence_op.add hl.fun_neg (hf.differentiable one_ne_zero x), coordDivergence_op.neg,
    hd, Pi.zero_apply, add_zero, coordDivergence_lieTwo hv.contDiffAt hw.contDiffAt]
  rfl

theorem density_zero (hL : 0 < L) (hab : a ≤ b) (h : Diffusive ν (Icc a b))
    {d : ℝ → R3 → 𝕜} (hv : MeasPer 1 L v (Icc a b)) (hd : CxPer 1 L d (Icc a b))
    (he : Duhamel ν (fun t => -density (v t) (d t)) d (Icc a b)) (hi : d a = 0) :
    EqOn d 0 (Icc a b) := by
  obtain ⟨hs, _⟩ := h.tr_setup (n := 0) (F := 0) transport_density hL hab hv .zero
  refine hs.unique hd .zero ?_ ?_ hi
  · simpa only [Pi.zero_apply, add_zero] using he
  · obtain ⟨_, hb⟩ := transport_density (𝕜 := 𝕜)
    simp only [Pi.zero_apply, hb.zero_right, neg_zero, add_zero]
    have hz (z : 𝕜) : heat z (0 : R3 → 𝕜) = 0 := by
      funext x
      unfold heat
      split
      · rfl
      · simp [convolution]
    intro s _ t _ _ x
    simp [hz]

theorem mean_source {v w F : R3 → V 3 𝕜} (hL : 0 < L)
    (hv : SpatiallyPeriodic 1 L v) (hw : SpatiallyPeriodic 1 L w) (hf : Continuous F)
    (hd : coordDivergence w = 0) :
    perAvg L (-lieTwo v w + F) = perAvg L F := by
  have he : -lieTwo v w = curl (fun x => cross (v x) (w x)) :=
    funext (fun x => neg_lieTwo_of_coordDivergence_zero (hv.smooth.differentiable one_ne_zero x)
      (hw.smooth.differentiable one_ne_zero x) (congrFun hd x))
  have hc := hv.bil0 hw hL .cross
  have ha : perAvg L (curl (fun x => cross (v x) (w x))) = 0 := by
    rw [perAvg, IsDiffOp.integral_perBox curl_op hL hc.smooth hc.per, smul_zero]
  have hi := continuous_integrableOn_perBox
    (hf := (contDiff_curl hc.smooth (k := 0) le_rfl).continuous) L
  rw [he]
  exact (perAvg_add hi (continuous_integrableOn_perBox (hf := hf) L)).trans (by rw [ha, zero_add])

/-! ## Preservation -/

theorem exterior (hL : 0 < L) (hab : a ≤ b) (h : Diffusive ν (Icc a b))
    (hv : MeasPer 2 L v (Icc a b)) (hF : MeasPer 1 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) (he : MildVorticityEquation ν v F w (Icc a b))
    (hi : coordDivergence (w a) = 0) (hd : ∀ t ∈ Icc a b, coordDivergence (F t) = 0) :
    (∀ t ∈ Icc a b, coordDivergence (w t) = 0) ∧
    ((∀ t ∈ Icc a b, perAvg L (F t) = 0) →
      ∀ t ∈ Icc a b, perAvg L (w t) = perAvg L (w a)) := by
  have hv' := hv.of_le hL (Nat.le_succ 1)
  have hw' : CxPer (1 : ℕ) L w (Icc a b) := hw.of_le (by decide)
  have hS := forcing_measPer (k := 1) .lieTwo hL measurableSet_Icc hv hF
    (CxRPer.measPer (hw.cxRPer hL isCompact_Icc) hL measurableSet_Icc)
  change Duhamel ν (forcing lieTwo v F w) w (Icc a b) at he
  have hz : EqOn (fun t => coordDivergence (w t)) 0 (Icc a b) := by
    refine density_zero hL hab h hv' (hw.lin hL .coordDivergence le_rfl) ?_ hi
    refine (he.lin hL h hw' hS .coordDivergence).congr ?_ (eqOn_refl ..)
    exact fun t ht => (coordDivergence_source (hv.slice t ht).smooth (hw.slice t ht).smooth
      (hF.slice t ht).smooth (hd t ht)).symm
  refine ⟨hz, fun hFz t ht => ?_⟩
  have hs := Icc_subset_Icc (le_refl a) ht.2
  rw [(he.mono hs).perAvg_eq hL ht.1 (h.mono hs) (hw'.mono hs) (hS.mono hs)]
  refine (add_eq_left).mpr ?_
  refine (Volterra.integral_congr_Ioo ht.1 (v := fun _ => 0) (fun r hr => ?_)).trans (by simp)
  have hr' := hs (Ioo_subset_Icc_self hr)
  exact (mean_source hL (hv'.slice r hr') (hw'.slice r hr') (hF.slice r hr').continuous
    (hz hr')).trans (hFz r hr')

theorem parabolicPreserve : PreserveCore where
  preserve_mild hL hab hn hv hF := exterior hL hab hn.diffusive hv (hF.of_le hL (by decide))
  preserve hL hab hn hv hF hw he hi hd := by
    have he' := (hn.vorts_iff hL (hv.of_le (by decide)) (hF.of_le (by decide)) hw).mp he
    exact exterior hL hab hn.diffusive (CxRPer.measPer hv hL measurableSet_Icc)
      ((hF.of_le (by decide)).measPer hL measurableSet_Icc) hw he' hi hd

end

theorem viscousTheory [SmoothCore] [ExistCore] [PreserveCore] : ViscousTheory where

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
