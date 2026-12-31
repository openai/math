module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
import all OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Velocity

/-!
# L⁴ regular evolution, I

* Local existence and continuation
* Lifting analyticity (closed subspaces / paths)
* Analytic regularity
-/

open OAI.Analysis
open HeatKernel VectorCalculus OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation
open scoped NormEstimates

/-!
## Local existence and continuation in L⁴

First local results towards Lemma 7.1: maximal solution, stability, restart, symmetries.
This is the Volterra theory with the L² flux and kernel
of order `-7/8`.
-/

public noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology NNReal

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4

open Analysis.Volterra hiding Solves life
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

section
variable [SpaceTheory] {f : E} {T s t : ℝ}

theorem kernelOn (T : ℝ) : ∃ M, Volterra.KernelOn 0 T M (-7/8) kernel := by
  obtain ⟨M, hM, h⟩ := SpaceTheory.stokesE_bound
  refine ⟨M, hM.le, by norm_num, fun t s _ hs _ => ?_, fun y => ?_⟩
  · simpa [kernel] using h (t-s) (sub_pos.mpr hs)
  · exact (SpaceTheory.continuousOn_stokesE.comp
      (continuousOn_fst.sub continuousOn_snd)
      (fun _ h => sub_pos.mpr h.2.1)).neg.clm_apply continuousOn_const

omit [SpaceTheory] in
theorem nonlinOn (T : ℝ) : Volterra.NonlinOn 0 T flux := Volterra.quadraticOn 0 T outerE

/-- Integrability in `Solves` follows from the trajectory condition. -/
theorem intervalIntegrable_kernel_flux {u : ℝ → E} (hu : Volterra.Traj 0 T u)
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => kernel t s (flux s (u s))) volume 0 t := by
  obtain ⟨_, hK⟩ := kernelOn T
  exact hK.integrable_nonlin (nonlinOn T) hu ht

theorem continuousOn_free (f : E) (T) : ContinuousOn (free f) (Icc 0 T) :=
  (SpaceTheory.continuousOn_heatE_apply f).mono Icc_subset_Ici_self

theorem localTheory (f : E) : Volterra.Local 0 kernel flux (free f) where
  kernel T := (kernelOn T).imp fun _ h => ⟨_, h⟩
  nonlin := nonlinOn
  traj T := .of_continuousOn (continuousOn_free f T)

theorem life_pos (f : E) : 0 < life f := (localTheory f).start_lt_lifespan

omit [SpaceTheory] in
theorem S_eq (ht : 0 ≤ t) (f : E) : S t f = Volterra.sol 0 kernel flux (free f) t := by
  rw [S, max_eq_left ht]

theorem solves (h : T < life f) : Solves f T (fun t => S t f) :=
  ((localTheory f).solves h).congr fun _ ht => S_eq ht.1 f

theorem maximal {u : ℝ → E} (hu : Solves f T u) :
    T < life f ∧ EqOn u (fun t => S t f) (Icc 0 T) :=
  ⟨(localTheory f).lt_lifespan hu, ((localTheory f).eq_solution hu).trans (fun _ ht => (S_eq ht.1 f).symm)⟩

theorem formula (h : T < life f) :
    Volterra.Formula T (fun t => S t f) (free f)
      (fun t s => kernel t s (flux s (S s f))) := by
  obtain ⟨_, hK⟩ := kernelOn T
  exact (solves h).formula hK (nonlinOn T)

theorem S_zero (f : E) : S 0 f = f := by
  rw [S_eq le_rfl, (localTheory f).initial, free, SpaceTheory.heatE_zero]

theorem S_of_nonpos (ht : t ≤ 0) (f : E) : S t f = f := by
  rw [S, max_eq_right ht, ← S_eq le_rfl, S_zero]

theorem S_of_late (h : ¬ t < life f) : S t f = 0 := by
  have ht : (0 : ℝ) < t := EReal.coe_lt_coe_iff.mp ((life_pos f).trans_le (not_lt.mp h))
  rw [S_eq ht.le, Volterra.sol, dite_eq_right]
  rintro ⟨_, hu⟩
  exact h (maximal hu).1

omit [SpaceTheory] in
theorem life_ext {a b : EReal} (h : ∀ t : ℝ, t < a ↔ t < b) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h'|h' <;>
    obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real h'
  · exact ht.not_gt ((h t).mpr ht')
  · exact ht.not_gt ((h t).mp ht')

omit [SpaceTheory] in
private theorem solves_zero (T : ℝ) : Solves 0 T (fun _ => 0) :=
  ⟨.of_continuousOn continuousOn_const,
    fun t _ => by simp [Volterra.pic, free, Volterra.duhamel, flux]⟩

theorem life_zero : life 0 = ⊤ :=
  life_ext fun t => iff_of_true (maximal (solves_zero t)).1 (EReal.coe_lt_top t)

theorem S_zero_data (t : ℝ) : S t 0 = 0 := by
  rcases le_total t 0 with ht | ht
  · exact S_of_nonpos ht _
  · exact ((maximal (solves_zero t)).2 ⟨ht, le_rfl⟩).symm

private theorem canRestart (hs : 0 ≤ s) (f : E) (t) :
    Volterra.CanRestart s t kernel (free f) flux flux heatE where
  free r hr := by simpa [free, add_comm] using SpaceTheory.heatE_heatE hr hs f
  kernel r q hr hq y := by
    simp [kernel, SpaceTheory.heatE_stokesE hr (sub_pos.mpr hq), show r + (s-q) = s+r-q by ring]
  shift _ _ _ := by simp [kernel]
  nonlin _ _ := rfl

theorem lt_life_S_iff (hs : 0 ≤ s) (h : s < life f) :
    t < life (S s f) ↔ ((s + t : ℝ) : EReal) < life f := by
  rw [S_eq hs]
  exact ((localTheory f).restart (localTheory _) hs h (canRestart hs f t)).1.symm

theorem life_S (hs : 0 ≤ s) (h : s < life f) :
    life (S s f) = life f - s :=
  life_ext fun t => by
    rw [lt_life_S_iff hs h, EReal.lt_sub_iff_add_lt (by simp) (by simp), EReal.coe_add, add_comm]

theorem S_add (f : E) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S (s + t) f = S t (S s f) := by
  by_cases h : s < life f
  · by_cases hl : ((s + t : ℝ) : EReal) < life f
    · rw [S_eq (add_nonneg hs ht), S_eq ht, S_eq hs]
      exact ((localTheory f).restart (localTheory _) hs h (canRestart hs f t)).2 ht hl
    · rw [S_of_late hl, S_of_late (mt (lt_life_S_iff hs h).mp hl)]
  · rw [S_of_late h, S_zero_data]
    exact S_of_late fun hl =>
      h ((EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right ht)).trans_lt hl)

/-! ### Stability -/

private theorem residual (h : T < life f) (g : E) :
    Volterra.Bound 0 T (dist f g)
      ((fun t => S t f) - Volterra.pic 0 kernel flux (free g) (fun t => S t f)) := by
  intro t ht
  rw [Pi.sub_apply]
  rw [show S t f = _ from (solves h).eqn ht]
  rw [Volterra.pic, Volterra.pic, add_sub_add_right_eq_sub, free, free, ← map_sub, dist_eq_norm]
  exact (heatE t).le_of_opNorm_le_of_le (SpaceTheory.norm_heatE_le_one ht.1) le_rfl |>.trans_eq (one_mul _)

theorem eventually_lt_life (h : T < life f) : ∀ᶠ g in 𝓝 f, T < life g := by
  obtain ⟨M, hK⟩ := kernelOn T
  obtain ⟨B, hb⟩ := (solves h).bdd
  obtain ⟨L, hL⟩ := nonlinOn T (max B 0 + 1) (by positivity)
  have he : ∀ᶠ g in 𝓝 f, Volterra.gain (M * L) (-7/8) (T-0) * dist f g < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  exact he.mono fun g hg => ((localTheory g).near hK hL (solves h).toTraj
    (hb.weaken (le_max_left ..)) (residual h g) hg.le le_rfl).1

theorem isOpen_lt_life : IsOpen {p : ℝ × E | p.1 < life p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t, f⟩ h
  obtain ⟨T, ht, hT⟩ := EReal.exists_between_coe_real h
  filter_upwards [continuousAt_snd.eventually (eventually_lt_life hT),
    continuousAt_fst (gt_mem_nhds (EReal.coe_lt_coe_iff.mp ht))]
    with p hp hq using (EReal.coe_lt_coe_iff.mpr hq).trans hp

/-! ### Space and time covariance -/

open Sim3

private theorem transforms {p : Sim3} (hp : 0 < p.1) {f : E} {t : ℝ}
    (h : (↑(p.1^2*t) : EReal) < life f) :
    t < life (action p f) ∧ S t (action p f) = action p (S (p.1^2*t) f) := by
  have ha := pow_pos hp 2
  have hu : Solves (action p f) t (fun r => action p (S (p.1^2*r) f)) := by
    obtain ⟨_, hK⟩ := kernelOn t
    apply Volterra.Formula.solves _ hK (nonlinOn t) ((localTheory _).traj _)
    refine (((formula h).scale ha).map _).congr (fun r hr => (SpaceTheory.heatE_action hr.1 hp f).symm) ?_
    intro r _ s hs
    simp [kernel, flux, SpaceTheory.stokesE_action (sub_pos.mpr hs.2) hp, mul_sub]
  refine ⟨(maximal hu).1, ?_⟩
  rcases le_total t 0 with ht|ht
  · rw [S_of_nonpos ht, S_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le ht)]
  · exact ((maximal hu).2 ⟨ht, le_rfl⟩).symm

private theorem symmetry {p : Sim3} (hp : 0 < p.1) (t : ℝ) (f : E) :
    (t < life (action p f) ↔ (↑(p.1^2*t) : EReal) < life f) ∧
    S t (action p f) = action p (S (p.1^2*t) f) := by
  have fw : t < life (action p f) → (↑(p.1^2*t) : EReal) < life f := by
    intro hl
    have h : 0 < p.reverse.1 := inv_pos_of_pos hp
    rw [← SpaceTheory.action_inv p hp.ne' f]
    exact (transforms h (by simpa [reverse, hp.ne'])).1
  refine ⟨⟨fw, fun hl => (transforms hp hl).1⟩, ?_⟩
  by_cases hl : (↑(p.1^2*t) : EReal) < life f
  · exact (transforms hp hl).2
  · rw [S_of_late (mt fw hl), S_of_late hl, map_zero]

private theorem unit (p : Sim3) (hp : p.1 = 1) (f : E) :
    life (action p f) = life f ∧ ∀ t, S t (action p f) = action p (S t f) := by
  have h : 0 < p.1 := hp.symm ▸ one_pos
  exact ⟨life_ext fun t => by simpa [hp] using (symmetry h t f).1,
    fun t => by simpa [hp] using (symmetry h t f).2⟩

theorem translates (z : R3) (f : E) :
    life (translate z f) = life f ∧ ∀ t, S t (translate z f) = translate z (S t f) :=
  unit (1, 1, z) rfl f

theorem rotates (Q : O3) (f : E) :
    life (rotate Q f) = life f ∧ ∀ t, S t (rotate Q f) = rotate Q (S t f) :=
  unit (1, Q, 0) rfl f

theorem dilates {r : ℝ} (hr : 0 < r) (t : ℝ) (f : E) :
    (t < life (dilate r f) ↔ (↑(r^2 * t) : EReal) < life f) ∧
      S t (dilate r f) = dilate r (S (r^2 * t) f) :=
  symmetry (p := (r, 1, 0)) hr t f

end

/-!
## Lifting analyticity along a linear isometry

For reading the mild solution in closed subspaces.
-/

section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {x : X}

omit [CompleteSpace Z] in
theorem iteratedFDeriv_mem_closed {s : Submodule ℝ Z} (hs : IsClosed (s : Set Z))
    {n : ℕ} {f : X → Z} (hf : ContDiffAt ℝ n f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ s) (v : Fin n → X) : iteratedFDeriv ℝ n f x v ∈ s := by
  -- Modulo the subspace, f is zero.
  have hz : s.mkQL ∘ f =ᶠ[𝓝 x] 0 :=
    h.mono fun _ hy => (Submodule.Quotient.mk_eq_zero s).mpr hy
  refine (Submodule.Quotient.mk_eq_zero s).mp ?_
  change (s.mkQL.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)) v = 0
  rw [← s.mkQL.iteratedFDeriv_comp_left hf le_rfl,
    (hz.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_zero]
  rfl

theorem analyticAt_of_coe {s : Submodule ℝ Z} (hs : IsClosed (s : Set Z))
    {f : X → s} (h : AnalyticAt ℝ (fun y => (f y : Z)) x) :
    AnalyticAt ℝ f x := by
  -- Replace coefficients by Taylor coefficients: symmetrization.
  let g y := (f y : Z)
  obtain ⟨p, r, hp⟩ := h
  have hm (n) (v : Fin n → X) : iteratedFDeriv ℝ n g x v ∈ s := by
    exact iteratedFDeriv_mem_closed hs hp.analyticAt.contDiffAt
      (.of_forall fun y => (f y).2) v
  let q : FormalMultilinearSeries ℝ X s :=
    fun n => (n.factorial : ℝ)⁻¹ • (iteratedFDeriv ℝ n g x).codRestrict s (hm n)
  have eq (n) (v : Fin n → X) : (q n v : Z) =
      (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i)) :=
    congrArg _ (hp.iteratedFDeriv_eq_sum_of_completeSpace v)
  refine ⟨q, r, hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_), hp.r_pos, ?_⟩
  · intro n
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    change ‖(q n v : Z)‖ ≤ _
    rw [eq, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le _ (n := fun _ => ‖p n‖ * ∏ i, ‖v i‖) ?_).trans_eq ?_
    · intro σ _
      exact ((p n).le_opNorm _).trans_eq (congrArg _ (Equiv.prod_comp σ (fun i => ‖v i‖)))
    · simp [Fintype.card_perm]
  · intro y hy
    apply (s.subtypeₗᵢ.isometry.isEmbedding.isInducing.hasSum_iff ..).mp
    have hd (n) : (q n (fun _ => y) : Z) = p n (fun _ => y) := by
      rw [eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
    exact (hp.hasSum hy).congr_fun hd

theorem analyticAt_of_isometry (ι : Y →ₗᵢ[ℝ] Z)
    {f : X → Y} (h : AnalyticAt ℝ (fun y => ι (f y)) x) :
    AnalyticAt ℝ f x := by
  have h' : AnalyticAt ℝ (fun y => ι.equivRange (f y)) x :=
    analyticAt_of_coe ι.isometry.isClosedEmbedding.isClosed_range h
  simpa [Function.comp_def] using (ι.equivRange.symm.analyticAt _).comp h'

/-- Read analyticity of continuous paths in Y via analyticity
into bounded paths in an ambient space Z. -/
private theorem analyticAt_paths {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (ι : Y →ₗᵢ[ℝ] Z) {G : X → lp (fun _ : I => Z) ⊤} {f : X → I → Y}
    (ha : AnalyticAt ℝ G x)
    (h : ∀ᶠ y in 𝓝 x, Continuous (f y) ∧ ∀ t, G y t = ι (f y t)) :
    ∃ F : X → C(I, Y), AnalyticAt ℝ F x ∧ ∀ᶠ y in 𝓝 x, ∀ t, F y t = f y t := by
  let V := ↥(lp (fun _ : I => Z) ⊤)
  let L (F : C(I, Y)) : V :=
    ⟨fun t => ι (F t), memℓp_infty ⟨‖F‖, forall_mem_range.mpr fun t =>
      (ι.norm_map _).trans_le (F.norm_coe_le_norm t)⟩⟩
  let J : C(I, Y) →ₗᵢ[ℝ] V :=
    { toFun := L
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add ι _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul ι _ _)
      norm_map' := fun F =>
        le_antisymm
          (lp.norm_le_of_forall_le (norm_nonneg F) fun t =>
            (ι.norm_map _).trans_le (F.norm_coe_le_norm t))
          ((F.norm_le (norm_nonneg _)).mpr fun t =>
            (ι.norm_map _).symm.trans_le (lp.norm_apply_le_norm (by simp) (L F) t)) }
  have hf : ∀ᶠ y in 𝓝 x, ∃ F : C(I, Y), ∀ t, F t = f y t :=
    h.mono fun _ hy => ⟨⟨_, hy.1⟩, fun _ => rfl⟩
  obtain ⟨F, hF⟩ := Filter.skolem.mp hf
  refine ⟨F, analyticAt_of_isometry J (ha.congr ?_), hF⟩
  filter_upwards [h, hF] with y hy eq
  exact Subtype.ext (funext fun t => (hy.2 t).trans (congrArg ι (eq t)).symm)

end

/-!
## Analytic regularity of the L⁴ evolution

As in the bounded velocity theory, shift the space variable linearly
in time *inside the kernels*, then use joint holomorphy in the clock
dilation, amount of translation and data.

We obtain path-valued analyticity. In particular we have analytic
dependence in `C([0,T];E)` on the datum, and after positive time
even jointly with time and the space shifts.
-/

open AnalyticTranslation.Shift hiding free
open BoundedMild.Mixed (embed embed_ae LpSolves)

theorem holder : (4 : ENNReal)⁻¹ + 4⁻¹ = 2⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add]

theorem exponents : (2 : ENNReal) ≤ 4 := by norm_num

theorem power_mem : BoundedMild.Mixed.power 2 4 ∈ Ioc (-1) 0 := by
  constructor <;> norm_num [BoundedMild.Mixed.power, heatGain]

variable [SpaceTheory] {f : E} {T s t : ℝ}

private theorem embed_translate (z : R3) (f : E) :
    BoundedMild.Mixed.embed (translate z f).val = translateLp ℂ z (BoundedMild.Mixed.embed f.val) := by
  apply Lp.ext
  refine (BoundedMild.Mixed.embed_ae _).trans (EventuallyEq.trans ?_ (translateLp_ae ..).symm)
  exact ((translate_rep z (f := f) .rfl).fun_comp _).trans ((BoundedMild.Mixed.embed_ae _).comp_tendsto (Shift.tendsto_add z)).symm

/-- Read the solution in the full L⁴ space. -/
theorem full (h : T < life f) : BoundedMild.Mixed.LpSolves 2 1 f.val T (fun t => (S t f).val) := by
  obtain ⟨_, hK⟩ := kernelOn T
  refine (solves h).map hK (nonlinOn T) Esub.subtypeL (fun t ht => ?_) (fun t _ s hs => ?_)
  · rw [BoundedMild.Mixed.free, one_mul]; exact SpaceTheory.heatE_val ht.1 f
  · rw [kernel, BoundedMild.Mixed.kernel, one_mul, neg_apply, map_neg]
    exact congrArg Neg.neg (SpaceTheory.stokesE_val (sub_pos.mpr hs.2) (flux s (S s f)))

/-- Small affine shifts of time and space, including data dependence, on a fixed
regular interval. This is the main application of complex shifts. -/
private theorem shifted (hT : 0 < T) (h : T < life f) :
    ∃ F : ℝ × E × R3 → C(Icc 0 T, E), AnalyticAt ℝ F (T, f, 0) ∧
      ∀ᶠ y in 𝓝 (T, f, 0), ∀ t : Icc 0 T,
        F y t = translate (Shift.displ T y.2.2 t) (S (y.1/T * t) y.2.1) := by
  obtain ⟨_, ha, he⟩ := BoundedMild.Mixed.affine zero_lt_one holder exponents
    power_mem.1 power_mem.2 hT (full h)
  let x : ℝ × E × R3 := (T, f, 0)
  have hp : AnalyticAt ℝ (fun y => (y.1, y.2.2, y.2.1.val)) x :=
    analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod
      ((Esub.subtypeL.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)))
  refine analyticAt_paths (BoundedMild.Mixed.embed.comp Esub.subtypeₗᵢ) (ha.comp_of_eq hp rfl) ?_
  have hl : ∀ᶠ y in 𝓝 x, y.1 < life y.2.1 :=
    (isOpen_lt_life.preimage (continuous_fst.prodMk continuous_snd.fst)).mem_nhds h
  filter_upwards [hl, (continuous_fst.tendsto x) (lt_mem_nhds hT),
    hp.continuousAt.eventually he] with y hy hpos eq
  refine ⟨?_, fun t => (eq (full hy) t).trans (embed_translate _ _).symm⟩
  obtain ⟨_, hK⟩ := kernelOn y.1
  have hc := (solves hy).continuousOn hK (nonlinOn _) (continuousOn_free _ _)
  refine continuous_translate.comp
    (f := fun t : Icc 0 T => (Shift.displ T y.2.2 t, S (y.1/T * t) y.2.1))
    (Continuous.prodMk (by unfold Shift.displ; fun_prop) (hc.comp_continuous (by fun_prop) ?_))
  have hq := (div_pos hpos hT).le
  exact fun t => ⟨mul_nonneg hq t.property.1,
    (mul_le_mul_of_nonneg_left t.property.2 hq).trans_eq (div_mul_cancel₀ _ hT.ne')⟩

/-- Analytic dependence of the path (including time zero) on the datum. -/
theorem analytic_path (hT : 0 < T) (h : T < life f) :
    ∃ F : E → C(Icc 0 T, E), AnalyticAt ℝ F f ∧
      ∀ᶠ g in 𝓝 f, ∀ t : Icc 0 T, F g t = S t g := by
  obtain ⟨_, ha, he⟩ := shifted hT h
  have hp : AnalyticAt ℝ (fun g => (T, g, (0 : R3))) f :=
    analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
  refine ⟨_, ha.comp_of_eq hp rfl, (hp.continuousAt.eventually he).mono fun g hg t => ?_⟩
  simpa [Shift.displ, hT.ne'] using hg t

private theorem endpoint (ht : 0 < t) (h : t < life f) :
    AnalyticAt ℝ (fun p : ℝ × E × R3 => translate p.2.2 (S p.1 p.2.1)) (t, f, 0) := by
  obtain ⟨_, ha, he⟩ := shifted ht h
  let T : Icc 0 t := ⟨t, ht.le, le_rfl⟩
  refine (((ContinuousMap.evalCLM ℝ T).analyticAt _).comp ha).congr ?_
  filter_upwards [he] with p hp
  simpa [Shift.displ, T, ht.ne'] using hp T

theorem analytic_translate (ht : 0 < t) (h : t < life f) (x : R3) :
    AnalyticAt ℝ (fun p : ℝ × E × R3 => translate p.2.2 (S p.1 p.2.1)) (t, f, x) := by
  have hp : AnalyticAt ℝ (fun p : ℝ × E × R3 => (p.1, p.2.1, p.2.2 - x)) (t, f, x) :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      ((analyticAt_snd.comp analyticAt_snd).sub analyticAt_const))
  have ha := (endpoint ht h).comp_of_eq hp (by simp)
  simpa [Function.comp_def, translate_translate] using ((translate x).analyticAt _).comp ha

theorem analytic_joint (ht : 0 < t) (h : t < life f) :
    AnalyticAt ℝ (fun p : ℝ × E => S p.1 p.2) (t, f) := by
  have hp : AnalyticAt ℝ (fun p : ℝ × E => (p.1, p.2, (0 : R3))) (t, f) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  simpa [Function.comp_def] using (endpoint ht h).comp_of_eq hp rfl

theorem analytic_S (h : t < life f) : AnalyticAt ℝ (S t) f := by
  rcases le_or_gt t 0 with ht|ht
  · rw [show S t = id from funext (S_of_nonpos ht)]; exact analyticAt_id
  · exact (analytic_joint ht h).comp (analyticAt_const.prod analyticAt_id)

theorem stability (h : t < life f) :
    ContinuousAt (fun p : ℝ × E => S p.1 p.2) (t, f) ∧
    (∃ K : ℝ≥0, ∃ s ∈ 𝓝 f, ∀ r ≤ t, LipschitzOnWith K (S r) s) ∧
    (∃ B, 0 ≤ B ∧ ∀ᶠ g in 𝓝 f, t < life g ∧ Volterra.Bound 0 t B (S · g)) := by
  obtain ⟨T, ht, hT⟩ := EReal.exists_between_coe_real (max_lt h (life_pos f))
  have htT := EReal.coe_lt_coe_iff.mp (max_lt_iff.mp ht).1
  have hpos := EReal.coe_pos.mp (max_lt_iff.mp ht).2
  obtain ⟨F, ha, he⟩ := analytic_path hpos hT
  let q := projIcc 0 T hpos.le
  have eq : ∀ᶠ g in 𝓝 f, ∀ r ≤ T, F g (q r) = S r g := by
    filter_upwards [he] with g hg r hr
    rw [hg, coe_projIcc, min_eq_right hr, max_comm]
    simp [S]
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun p : ℝ × E => F p.2 (q p.1)) (t, f) :=
      (ha.continuousAt.comp continuousAt_snd).eval (continuous_projIcc.continuousAt.comp continuousAt_fst)
    refine hc.congr ?_
    filter_upwards [continuousAt_snd.eventually eq, continuousAt_fst (Iic_mem_nhds htT)]
      with p hp ht using hp _ ht
  · obtain ⟨K, U, hU, hK⟩ := ha.contDiffAt.exists_lipschitzOnWith
    refine ⟨K, _, inter_mem hU eq, fun r hr => LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [← hx.2 _ (hr.trans htT.le), ← hy.2 _ (hr.trans htT.le)]
    exact (ContinuousMap.dist_apply_le_dist ..).trans (hK.dist_le_mul x hx.1 y hy.1)
  · refine ⟨‖F f‖ + 1, by positivity, ?_⟩
    filter_upwards [ha.continuousAt.norm (gt_mem_nhds (lt_add_one ‖F f‖)), eq,
      eventually_lt_life h] with g hg eq hl
    refine ⟨hl, fun r hr => ?_⟩
    change ‖S r g‖ ≤ _
    rw [← eq _ (hr.2.trans htT.le)]
    exact ((F g).norm_coe_le_norm _).trans (show ‖F g‖ ≤ _ from le_of_lt hg)

theorem backward_unique {g : E} (hf : t < life f) (hg : t < life g)
    (he : S t f = S t g) : f = g := by
  rcases le_or_gt t 0 with ht|ht
  · rwa [S_of_nonpos ht, S_of_nonpos ht] at he
  obtain ⟨T, ht', h⟩ := EReal.exists_between_coe_real (lt_min hf hg)
  have hl := EReal.coe_lt_coe_iff.mp ht'
  have a (u) (hu : T < life u) : AnalyticOnNhd ℝ (S · u) (Ioo 0 T) := by
    intro s hs
    have hp : AnalyticAt ℝ (fun s => (s, u)) s := analyticAt_id.prod analyticAt_const
    exact (analytic_joint hs.1 ((EReal.coe_lt_coe_iff.mpr hs.2).trans hu)).comp_of_eq hp rfl
  obtain ⟨s, hs, hs'⟩ := exists_between hl
  have ee : EqOn (S · f) (S · g) (Ioo 0 T) := by
    refine (a f (lt_min_iff.mp h).1).eqOn_of_preconnected_of_eventuallyEq (z₀ := s)
      (a g (lt_min_iff.mp h).2) isPreconnected_Ioo ⟨ht.trans hs, hs'⟩ ?_
    filter_upwards [le_mem_nhds hs] with r hr
    obtain ⟨_, hw, rfl⟩ := exists_nonneg_add_of_le hr
    rw [S_add _ ht.le hw, S_add _ ht.le hw, he]
  have c (u : E) : Tendsto (S · u) (𝓝[>] 0) (𝓝 u) := by
    have hp : Tendsto (fun s : ℝ => (s, u)) (𝓝[>] 0) (𝓝 (0, u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk continuous_const |>.tendsto _)
    simpa [Function.comp_def, S_zero] using (stability (t := 0) (life_pos u)).1.tendsto.comp hp
  exact tendsto_nhds_unique ((c f).congr' (ee.eventuallyEq_of_mem
    (Ioo_mem_nhdsGT (ht.trans hl)))) (c g)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4
