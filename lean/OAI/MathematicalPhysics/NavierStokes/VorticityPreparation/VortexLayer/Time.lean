module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.IncompressibleFlow.Vorticity.Limit.RescaledLimit
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
import OAI.Analysis.Calculus.JetBounds.Pointwise
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates

/-!
# Passing to measurable inputs

Compactness at fixed parameters. Use the sampling filter of
`Base.Limit` to approximate time dependence; use a common
filter for all runs (particularly convenient for the variation).

1. Limit of physical equations and graphing: `Ready.evolves`.
2. Passage for variations: `Tracks`.
3. Passage for comparisons including local spectral bounds:
   `Allow.moments`, `Allow.readings`.

Finally `finishAPI`. This lets `Main` conclude the layer theorem.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexLayer.Temporal

open Set Filter Limit _root_.MeasureTheory
open scoped Topology ContDiff FastVector FastVorticity

abbrev J := Icc (0 : ℝ) 1

abbrev U := samples J

/-! ## Hold the environment, keeping the budgets -/

/-- At a typical sample, K is compact, of large measure; inputs at time t
are taken from the last time ≤ t in K. -/
def holdEnv (e : Env) (K : Set ℝ) : Env where
  w := e.w ∘ peg K
  defV := e.defV ∘ peg K
  src := e.src ∘ peg K

/-- Typical samples work for each given measurable input: the histories
will be continuous restricted to K. Also the budgets still
fit because the allowed sizes grow with time. -/
lemma good {e : Env} {p : Param} {s : Schedule} {h : ℕ} {σ : ℝ}
    (he : e.Good p s h σ MeasPer) (hL : 0 < s.L) :
    ∀ᶠ K in U, (holdEnv e K).Good p s h σ RightReg := by
  filter_upwards [sample_of zero_le_one, sample_cxRPer zero_le_one hL he.w_reg,
    sample_cxRPer zero_le_one hL he.defV_reg, sample_cxRPer zero_le_one hL he.src_reg]
    with K hk hw hv hs
  have budget t (ht : t ∈ J) : p.P * p.R (peg K t) ^ (-1.3 : ℝ) ≤ p.P * p.R t ^ (-1.3 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (p.R_pos _)
      (p.strictAnti_R.antitone (hk.le ht)) (by norm_num)) p.P_pos.le

  exact ⟨hw,
    fun _ ht => he.w_div _ (hk.time ht),
    fun t ht => (he.w_global _ (hk.time ht)).weaken (budget t ht),
    fun _ ht => he.w_crude _ (hk.time ht),
    fun t ht j => (he.w_local _ (hk.time ht) j).weaken (budget t ht), hv,
    fun _ ht => he.defV_div _ (hk.time ht),
    fun _ ht => he.defV_tiny _ (hk.time ht), hs,
    fun _ ht => he.src_tiny _ (hk.time ht)⟩

def hold (r : Run) (K : Set ℝ) := { r with env := holdEnv r.env K }

def holdLine (l : Line) (K : Set ℝ) :=
  { l with toRun := hold l.toRun K, denv := holdEnv l.denv K }

/-- Candidate dynamics: pointwise limits along the sampling filter.
We use that holding the entire line gives the same dynamics as holding
each input, definitionally: `(holdLine l K).atPar a = hold (l.atPar a) K`. -/
def D : Dynamics where
  «ω» r f := still J fun K => (hold r K).ω f
  m r f := still J fun K => (hold r K).m f
  δ r f := still J fun K => (hold r K).δ f
  θ r f := still J fun K => (hold r K).θ f

private lemma source (r : Run) (f : Fluid) (K : Set ℝ) :
    (hold r K).source f = r.source f ∘ peg K := by cases f <;> rfl

private lemma ambient (r : Run) (f : Fluid) (K : Set ℝ) (t : ℝ) (ht : peg K t = t) :
    (hold r K).ambient f t = r.ambient f t := by
  cases f <;> simp [Run.ambient, Run.defect, hold, holdEnv, ht]

/-! ## One run -/

variable {h : ℕ} {M A : ℝ}

/-- Uniform basic estimates at the given scale and on held runs.
All bounds are permitted to be very large: we pass to the limit
at a fixed scale. -/
structure Ready (r : Run) (f : Fluid) (h : ℕ) (A : ℝ) : Prop where
  good : r.s.Good r.p
  src : ∃ M, ∀ t ∈ J, JetBoundOn 1 1 1 (r.source f t) univ M
  regular : ∀ᶠ K in U, (hold r K).Regular f h A
  graph : ∀ᶠ K in U, ∀ t ∈ r.p.I f,
    JetBoundOn 2 1 1 ((hold r K).g f t) (r.p.strip 10) (r.p.eps 4)⁻¹

section Paths

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b L : ℝ}

/-- For compactness of physical solutions: a Lipschitz bound in time
from a crude estimate on the derivative, and high regularity in space. -/
structure Path (h : ℕ) (L a b : ℝ) (v g : Set ℝ → ℝ → R3 → E) : Prop where
  deriv : ∀ᶠ K in U, HasDtR (v K) (g K) (Icc a b)
  bound : ∃ B M, ∀ᶠ K in U, PathBound (h+3) L (Icc a b) B M (v K)

variable [ProperSpace E] {v g : Set ℝ → ℝ → R3 → E}

private lemma Path.get (hp : Path h L a b v g) (hL : 0 < L) :
    CxPer (h+3 : ℕ) L (still J v) (Icc a b) ∧
      ∃ p : Record J, ∀ t ∈ Icc a b, ToBC (h+3) p.basis (v · t) (still J v t) :=
  let ⟨_, _, hb⟩ := hp.bound
  still_path hL hb

private lemma Path.dt (hp : Path h L a b v g) (hi : Icc a b ⊆ J)
    {p : Record J} {v' g' : ℝ → R3 → E}
    (hv : ∀ t ∈ Icc a b, ToBC (h+3) p.basis (v · t) (v' t))
    (hg : ∀ t ∈ Icc a b, ∀ x, Tendsto (g · t x) (p.visit t) (𝓝 (g' t x))) :
    Dynamics.HasDt a v' g' (Icc a b) :=
  let ⟨_, _, hb⟩ := hp.bound
  fun _ ht x => p.integral hi (fun t ht => (hv t ht).apply x) (fun t ht => hg t ht x)
    (hp.deriv.mono fun _ hd => hd x)
    (hb.mono fun _ hb _ ht _ hs => hb.lip _ ht _ hs x) ht

end Paths

namespace Ready

variable {r : Run} {f : Fluid} (hr : Ready r f h A)
include hr

lemma pos : 0 < r.s.L := hr.good.L_pos

/-- Compactness bounds for each of the three fields. The only remaining
expense is a pointwise estimate for the RHS, for which we may use
uniform estimates on velocities and on sources. In applications Lean
can infer the resulting time Lipschitz constant M. -/
private lemma path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v g : Set ℝ → ℝ → R3 → E} {B M : ℝ}
    (data : ∀ K, (hold r K).Regular f h A →
      HasDtR (v K) (g K) (r.p.I f) ∧
      (∀ t ∈ r.p.I f, IsPer r.s.L (v K t)) ∧
      (∀ t ∈ r.p.I f, JetBoundOn (h+4) 1 1 (v K t) univ B))
    (bound : ∀ K, (hold r K).Regular f h A → ∀ t ∈ r.p.I f,
      JetBoundOn 2 1 1 (v K t) univ B →
      JetBoundOn 1 1 1 ((hold r K).vel f t) univ (r.p.eps 2)⁻¹ →
      JetBoundOn 1 1 1 ((hold r K).source f t) univ hr.src.choose →
      ∀ x, ‖g K t x‖ ≤ M) :
    Path h r.s.L (r.p.start f) 1 v g where
  deriv := hr.regular.mono fun K hk => (data K hk).1
  bound := by
    refine ⟨B, M, ?_⟩
    filter_upwards [hr.regular, sample_of zero_le_one] with K hk hK
    obtain ⟨hd, hp, hv⟩ := data K hk
    have hm t (ht : t ∈ r.p.I f) := bound K hk t ht ((hv t ht).order (by omega))
      ((hk.vel_crude t ht).order (by omega))
      (by rw [source]; exact hr.src.choose_spec _ (hK.time (r.p.I_subset _ ht)))
    exact
      ⟨fun t ht => ⟨(hv t ht).contDiff, hp t ht⟩,
        fun t ht => (hv t ht).sup_le univ_nonempty,
        fun _ ht _ hs x => by
          rw [Real.dist_eq, dist_eq_norm]
          exact (hd x).norm_sub (fun t h => hm t (Ico_subset_Icc_self h) x) ht hs⟩

private lemma path_ω :
    Path h r.s.L (r.p.start f) 1 (fun K => (hold r K).ω f)
      (fun K => Dr.vortRHS (hold r K) f) := by
  apply hr.path (B := (r.p.eps 2)⁻¹) (fun _ hk => ⟨hk.vorts, hk.ω_reg.per,
    fun t ht => (hk.ω_crude t ht).order (by omega)⟩)
  intro K _ t _ j v s x
  have a := ((j.coordLaplacian (k := 0) zero_lt_one).const_smul (r.p.nu f)).sub
    (v.lieTwo (k := 0) (j.order (by decide)) zero_lt_one)
  exact (a.add (s.curl zero_lt_one) x trivial).norm_le

private lemma path_m :
    Path h r.s.L (r.p.start f) 1 (fun K => (hold r K).m f)
      (fun K => Dr.impulseRHS (hold r K) f) := by
  apply hr.path (B := (r.p.eps 2)⁻¹) (fun _ hk => ⟨hk.impulse, hk.m_reg.per,
    fun t ht => (hk.m_crude t ht).order (by omega)⟩)
  intro K _ t _ j v s x
  have a := ((j.coordLaplacian (k := 0) zero_lt_one).const_smul (r.p.nu f)).sub
    (v.lieOne (k := 0) (j.order (by decide)) zero_lt_one)
  exact (a.add (s.order (Nat.zero_le _)) x trivial).norm_le

private lemma path_δ :
    Path h r.s.L (r.p.start f) 1 (fun K => (hold r K).δ f)
      (fun K => Dr.lonRHS (hold r K) f) := by
  apply hr.path (B := (r.p.eps 4)⁻¹) (fun _ hk => ⟨hk.passive, hk.δ_reg.per, hk.δ_crude⟩)
  intro K hk t ht j v _ x
  have a := ((j.coordLaplacian (k := 0) zero_lt_one).const_smul (r.p.nu f)).sub
    ((v.order (show 0 ≤ 1 by decide)).advect (j.order (by decide)) zero_lt_one)
  exact (norm_add_le ..).trans (add_le_add (a x trivial).norm_le
    (show ‖_‖ ≤ (r.p.eps 4)⁻¹ from hk.src_size t ht x))

variable {t : ℝ} {x : R3}

lemma ω_reg : CxPer (h+3 : ℕ) r.s.L (D.ω r f) (r.p.I f) :=
  (hr.path_ω.get hr.pos).1

private lemma δ_reg : CxPer (h+3 : ℕ) r.s.L (D.δ r f) (r.p.I f) :=
  (hr.path_δ.get hr.pos).1

lemma ω_conv (ht : t ∈ r.p.I f) :
    ToBC (h+3) U (fun K => (hold r K).ω f t) (D.ω r f t) :=
  let ⟨p, hp⟩ := (hr.path_ω.get hr.pos).2
  (hp _ ht).mono p.sub

private lemma δ_conv (ht : t ∈ r.p.I f) :
    ToBC (h+3) U (fun K => (hold r K).δ f t) (D.δ r f t) :=
  let ⟨p, hp⟩ := (hr.path_δ.get hr.pos).2
  (hp _ ht).mono p.sub

/-! ## Graphs -/

/-- For the label displacement we don't even need to consider time
regularity here. We just use that we can uniformly bound it (including
low derivatives) on a wide strip, to pass all graph identities and
observations pointwise. -/
private lemma θ_jet (ht : t ∈ r.p.I f) :
    ∃ M, ∀ᶠ K in U, JetBoundOn 2 1 1 ((hold r K).θ f t) (r.p.strip 9) M := by
  let c := (r.frame .visc).k t / (r.frame .visc).c t
  refine ⟨‖c‖ * (‖GS.s‖ * (r.p.eps 4)⁻¹), ?_⟩
  have hr' : 0 < r.s.c.R t := hr.good.depth.symm ▸ r.p.R_pos t
  filter_upwards [hr.graph, hr.regular] with K hg hk
  have j := (((hg t ht).map GS.s).const_smul c).neg
  intro x hx
  refine (j _ (r.p.strip_mono (by norm_num) hx)).congr ?_
  filter_upwards [r.p.strip_mem_nhds (b := 10) (by norm_num) hx] with y hy
  have e := hk.toGraphed.flat_state hr' ht hy .visc
  change y - (c * _) • ez = y + _ at e
  simpa [sub_eq_add_neg] using congrArg (fun z : R3 => z 2) e.symm

private lemma θ_conv (ht : t ∈ r.p.I f) (hx : x ∈ r.p.strip 9) :
    Tendsto (fun K => (hold r K).θ f t x) U (𝓝 (D.θ r f t x)) := by
  obtain ⟨M, hM⟩ := hr.θ_jet ht
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℝ) M).ultrafilter_le_nhds
    ((sampler J).map fun K => (hold r K).θ f t x)
    (le_principal_iff.mpr (hM.mono fun _ hk =>
      mem_closedBall_zero_iff.mpr (hk x hx).norm_le))
  rw [show D.θ r f t x = y from Tendsto.limUnder_eq hy]
  exact hy

omit hr in
private lemma move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Set ℝ → R3 → E} {u : R3 → E} {k : ℕ}
    (hv : ToBC k U v u) {y : Set ℝ → R3} (hy : Tendsto y U (𝓝 x)) :
    Tendsto (fun K => v K (y K)) U (𝓝 (u x)) := by
  have hc : Continuous u := by
    obtain ⟨_, z, _, _, rfl⟩ := hv
    exact z.continuous
  apply ((hc.tendsto _).comp hy).congr_uniformity
  intro s hs
  exact (hv.uniform _ hs).mono fun _ hk => hk _

private lemma graphing (ht : t ∈ r.p.I f) :
    Graphing (r.s.c.F t) (r.p.strip 4) (D.δ r f t) (D.θ r f t) := by
  have hs : r.p.strip 4 ⊆ r.p.strip 9 := r.p.strip_mono (by norm_num)
  have ht' := r.p.I_subset f ht
  obtain ⟨_, hj⟩ := hr.θ_jet ht
  have hx10 : r.p.strip 4 ⊆ r.p.strip 10 := r.p.strip_mono (by norm_num)
  refine ⟨fun x _ => (hr.δ_reg.slice t ht).smooth.differentiable (by norm_cast) _,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hc := JetBoundOn.of_pointwise (m := 1) isOpen_interior zero_lt_one
      (hj.mono fun _ hk => hk.subset interior_subset)
      (fun _ hx => hr.θ_conv ht (interior_subset hx))
    exact (hc.smooth (mem_interior_iff_mem_nhds.mpr
      (r.p.strip_mem_nhds (by norm_num) hx))).differentiableAt (by norm_num)
  · have ha := hr.θ_conv ht (hs hx)
    have hf := (hr.good.chart.smooth.smooth ⟨ht',
      hr.good.strip_subset_dom
        (by norm_num) ((r.p.strip_add_smul_ez (D.θ r f t x)).mpr hx)⟩).continuousAt
    have hb := move (hr.δ_conv ht)
      (hf.tendsto.comp (tendsto_const_nhds.add (ha.smul tendsto_const_nhds)))
    exact tendsto_nhds_unique (ha.add hb) (tendsto_const_nhds.congr'
      (hr.regular.mono fun _ hk => ((hk.graphing t ht).inverse_delta x (hx10 hx)).symm))
  · have ha := (hr.δ_conv ht).apply (r.s.c.F t x)
    have hb := iterated_tendsto (m := 1)
      (r.p.strip_mem_nhds (by norm_num) ((r.p.strip_add_smul_ez _).mpr hx))
      zero_lt_one hj (fun _ hx => hr.θ_conv ht hx) (Nat.zero_le _)
      (tendsto_const_nhds.add (ha.smul tendsto_const_nhds))
    have hb' := ((iterBase R3 ℝ).continuous.tendsto _).comp hb
    simp only [Function.comp_def, iterBase_eq] at hb'
    exact tendsto_nhds_unique (ha.add hb') (tendsto_const_nhds.congr'
      (hr.regular.mono fun _ hk => ((hk.graphing t ht).inverse_theta x (hx10 hx)).symm))

lemma Q_conv (hx : x ∈ r.p.strip 4) :
    Tendsto (fun K => Dr.Q (hold r K) f x) U (𝓝 (D.Q r f x)) := by
  have hx' : r.p.strip 9 ∈ 𝓝 x := r.p.strip_mem_nhds (by norm_num) hx
  have ht := r.p.one_mem_I f
  have ha := hr.θ_conv ht (mem_of_mem_nhds hx')
  have hb i : Tendsto (fun K => partialDeriv i ((hold r K).θ f 1) x) U
    (𝓝 (partialDeriv i (D.θ r f 1) x)) := by
    obtain ⟨_, hj⟩ := hr.θ_jet ht
    have hi := iterated_tendsto (m := 1) hx' zero_lt_one hj
      (fun _ hx => hr.θ_conv ht hx) le_rfl tendsto_const_nhds
    have hc : Continuous (fun m : R3 [×1]→L[ℝ] ℝ => m (fun _ => unitVec i)) :=
      (ContinuousMultilinearMap.apply ℝ _ _ _).continuous
    simpa only [partialDeriv, Function.comp_def,
      iteratedFDeriv_one_apply] using ((hc.tendsto _).comp hi)
  have hg := ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr hb)
  have hlabel := (tendsto_const_nhds (x := x)).add (ha.smul (tendsto_const_nhds (x := ez)))
  have hy : (1, x + D.θ r f 1 x • ez) ∈ J ×ˢ r.s.c.dom :=
    ⟨r.p.I_subset _ ht, hr.good.strip_subset_dom (by norm_num) ((r.p.strip_add_smul_ez _).mpr hx)⟩
  have hw := move (hr.ω_conv ht) ((hr.good.chart.smooth.smooth hy).continuousAt.tendsto.comp hlabel)
  have hi := (hr.good.chart.cx_inverse_fderiv.smooth hy).continuousAt.tendsto.comp hlabel
  have hv := ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hi.prodMk_nhds hw)
  let d := r.p.Rf ^ 3
  let c := r.p.Rf ^ (0.05 : ℝ)
  have hz := (continuous_put.tendsto _).comp
    ((((hor.continuous.tendsto _).comp hg).const_smul d).prodMk_nhds (hb 2))
  exact ((ha.const_mul d).const_mul c).prodMk_nhds ((hz.const_smul c).prodMk_nhds
    (((vertScale d).continuous.tendsto _).comp hv))

/-! ## Evolution equations -/

omit hr in
private lemma chart_source {l : Filter (Set ℝ)}
    (hv : ∀ x, Tendsto (fun K => (hold r K).vel f t x) l (𝓝 (D.vel r f t x))) (x) :
    Tendsto (fun K => r.s.c.lonSrc t (r.p.nu f) ((hold r K).b f t) x) l
      (𝓝 (r.s.c.lonSrc t (r.p.nu f) (D.b r f t) x)) := by
  have hb := (hv (r.s.c.F t x)).sub_const (r.s.H t (r.s.c.F t x))
  have hc := ((r.s.c.L t x).inverse.continuous.tendsto _).comp hb
  unfold Chart.lonSrc
  exact (((PiLp.continuous_apply 2 _ 2).tendsto _).comp
    (tendsto_const_nhds.sub hc)).const_mul _

omit hr in
private lemma lon_source {l : Filter (Set ℝ)}
    (hv : ∀ x, Tendsto (fun K => (hold r K).vel f t x) l (𝓝 (D.vel r f t x))) (x) :
    Tendsto (fun K => (hold r K).lonSrc f t x) l (𝓝 (D.lonSrc r f t x)) := by
  change Tendsto (fun K => r.s.c.push r.s.L t (fun y =>
    r.p.lonMask y * r.s.c.lonSrc t (r.p.nu f) ((hold r K).b f t) y) x) _ _
  unfold Dynamics.lonSrc Chart.push
  by_cases h : ∃ y, r.s.c.LabelAt r.s.L t x y
  · simp only [dite_eq_left h]
    exact (chart_source hv _).const_mul _
  · simp only [dite_eq_right h]
    exact tendsto_const_nhds

variable [KernelTheory]

private lemma ambient_per (ht : t ∈ r.p.I f) :
    SpatiallyPeriodic (h+3 : ℕ) r.s.L (r.ambient f t) := by
  obtain ⟨K, hk, he⟩ := (hr.regular.and (always_peg (r.p.I_subset f ht))).exists
  have e := ambient r f K t he
  have e' : r.ambient f t =
      (hold r K).vel f t - biotSavart r.s.L ((hold r K).ω f t) := by
    ext x : 1
    rw [← e]
    exact (add_sub_cancel_right _ _).symm
  rw [e']
  exact ((hk.vel_reg.slice t ht).sub ((hk.ω_reg.slice t ht).biotSavart hr.pos)).of_le
    (by norm_cast; omega)

/-- Use record filters to get sequences for the passage in integral identities,
while working with the sampled limits. -/
lemma evolves : D.Evolution r f h := by
  obtain ⟨_, p, hp⟩ := hr.path_ω.get hr.pos
  obtain ⟨hm, q, hq⟩ := hr.path_m.get hr.pos
  obtain ⟨_, s, hs⟩ := hr.path_δ.get hr.pos
  obtain ⟨g, gp, gq, gs⟩ := p.join q s
  have w t (ht : t ∈ r.p.I f) :
      ToBC (h+3) g.basis (fun K => (hold r K).ω f t) (D.ω r f t) :=
    (hp t ht).mono gp
  have m t (ht : t ∈ r.p.I f) :
      ToBC (h+3) g.basis (fun K => (hold r K).m f t) (D.m r f t) :=
    (hq t ht).mono gq
  have d t (ht : t ∈ r.p.I f) :
      ToBC (h+3) g.basis (fun K => (hold r K).δ f t) (D.δ r f t) :=
    (hs t ht).mono gs
  -- Velocity also converges on samples visiting t.
  have v t (ht : t ∈ r.p.I f) :
      ToBC (h+3) (g.visit t) (fun K => (hold r K).vel f t) (D.vel r f t) := by
    -- Rewrite separately for defeq performance.
    have he : (fun K => (hold r K).vel f t) =
        fun K => (hold r K).ambient f t + biotSavart r.s.L ((hold r K).ω f t) :=
      funext fun K => congrArg (fun L => (hold r K).ambient f t + biotSavart L ((hold r K).ω f t))
        (show (hold r K).s.L = r.s.L from rfl)
    rw [he]
    exact (ToBC.of_eq hr.pos (hr.ambient_per ht)
      ((g.peg t).mono fun K => ambient r f K t)).add
      (((w t ht).mono (g.visit_le t)).biotSavart hr.pos)
  have vu t ht := (v t ht).mono (g.samples_visit (r.p.I_subset f ht))
  have src t : ∀ᶠ K in g.visit t, (hold r K).source f t = r.source f t :=
    (g.peg t).mono fun K h => by rw [source, Function.comp_apply, h]
  have one : 0 + 1 ≤ h+3 := by omega
  have two : 0 + 2 ≤ h+3 := by omega
  have ini := r.p.start_mem_I f
  refine {
    ω_reg := hr.ω_reg
    m_reg := hm
    δ_reg := hr.δ_reg
    vel_reg t ht := (hr.ambient_per ht).add ((hr.ω_reg.slice t ht).biotSavart hr.pos)
    graphing _ ht := hr.graphing ht
    vel_div t ht := funext fun x => tendsto_nhds_unique
      (((vu t ht).lin .coordDivergence one).apply x)
      (tendsto_const_nhds.congr' (hr.regular.mono fun _ hk => congrFun (hk.vel_div t ht).symm x))
    curl_eq t ht := funext fun x => tendsto_nhds_unique
      ((((m t ht).mono g.sub).lin .curl one).apply x)
      (((hr.ω_conv ht).apply x).congr' (hr.regular.mono fun _ hk =>
        congrFun (hk.curl_eq t ht).symm x))
    initial := funext fun x => tendsto_nhds_unique (((m _ ini).mono g.sub).apply x)
      (tendsto_const_nhds.congr' (hr.regular.mono fun _ hk => congrFun hk.initial.symm x))
    δ_initial := funext fun x => tendsto_nhds_unique ((hr.δ_conv ini).apply x)
      (tendsto_const_nhds.congr' (hr.regular.mono fun _ hk => congrFun hk.δ_initial.symm x))
    source t ht y hy := tendsto_nhds_unique (lon_source (vu t ht).apply _)
      ((chart_source (vu t ht).apply y).congr' (hr.regular.mono fun _ hk =>
        (hk.source t ht y (r.p.strip_mono (by norm_num) hy)).symm))
    vorts := hr.path_ω.dt (p := g) (r.p.I_subset f) w ?_
    impulse := hr.path_m.dt (p := g) (r.p.I_subset f) m ?_
    passive := hr.path_δ.dt (p := g) (r.p.I_subset f) d ?_ }
  · intro t ht x
    have e := (w t ht).mono (g.visit_le t)
    have a := ((e.lin (.coordLaplacian ℝ) two).apply x).const_smul (r.p.nu f)
    have b := ((v t ht).bil e .lieTwo one one).apply x
    exact (a.sub b).add (tendsto_const_nhds.congr'
      ((src t).mono fun _ h => congrArg (fun u => curl u x) h.symm))
  · intro t ht x
    have e := (m t ht).mono (g.visit_le t)
    have a := ((e.lin (.coordLaplacian ℝ) two).apply x).const_smul (r.p.nu f)
    have b := ((v t ht).bil e .lieOne one one).apply x
    exact (a.sub b).add (tendsto_const_nhds.congr'
      ((src t).mono fun _ h => congrFun h.symm x))
  · intro t ht x
    have e := (d t ht).mono (g.visit_le t)
    have a := ((e.lin (.coordLaplacian ℝ) two).apply x).const_smul (r.p.nu f)
    have b := ((v t ht).bil e .advect (Nat.zero_le _) one).apply x
    exact (a.sub b).add (lon_source (v t ht).apply _)

end Ready

/-- One line, with the estimates from the theorem on right continuous
inputs available on almost all samples (in the filter sense). -/
structure Allow (l : Line) (h : ℕ) (M A : ℝ) (Λ : Carriers) (silent : R2 → Prop) : Prop where
  good : l.s.Good l.p
  env : ∃ σ, l.env.Good l.p l.s h σ MeasPer ∧ l.denv.Good l.p l.s h σ MeasPer
  success : ∀ᶠ K in U, (holdLine l K).Success h M A Λ silent

lemma Allow.ready {l : Line} {Λ : Carriers} {silent : R2 → Prop}
    (hl : Allow l h M A Λ silent) {a : ℝ} (ha : |a| ≤ 1) (f : Fluid) :
    Ready (l.atPar a) f h A where
  good := hl.good
  src := by
    obtain ⟨_, he, hd⟩ := hl.env
    cases f
    · exact ⟨_, fun _ _ _ _ => JetBoundAt.zero⟩
    · exact ⟨_, fun t ht =>
        ((he.src_tiny t ht).add ((hd.src_tiny t ht).const_smul a)).order (by unfold din; omega)⟩
  regular := hl.success.mono fun _ hk => hk.regular.regular a (abs_le.mp ha) f
  graph := hl.success.mono fun _ hk t ht =>
    ((hk.regular.g_slopes f t ht).slice ha).order (by omega)

/-! ## Variations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set R3}

/-- Limit passage for one readout through variation:
one more jet than required for the slopes of the limit. -/
structure Tracks (h : ℕ) (S : Set R3) (A : ℝ)
    (g : Set ℝ → ℝ → R3 → E) (u : ℝ → R3 → E) : Prop where
  isOpen : IsOpen S
  guard : ∀ᶠ K in U, Slopes (h+3) (g K) S A
  conv {a} : |a| ≤ 1 → ∀ x ∈ S, Tendsto (g · a x) U (𝓝 (u a x))

namespace Tracks

variable {g : Set ℝ → ℝ → R3 → E} {u : ℝ → R3 → E} (hu : Tracks h S A g u)
include hu

omit [CompleteSpace E] in
lemma sec {a} (ha : |a| ≤ 1) {x} (hx : x ∈ S) :
    Tendsto (fun K => sec0 (g K) a x) U (𝓝 (sec0 u a x)) :=
  ((hu.conv ha x hx).sub (hu.conv (a := 0) (by simp) x hx)).const_smul _

lemma slopes : Slopes (h+2) u S A where
  slice ha := JetBoundOn.of_pointwise hu.isOpen zero_lt_one
    (hu.guard.mono fun _ hk => hk.slice ha) (hu.conv ha)
  sec ha hb := JetBoundOn.of_pointwise hu.isOpen zero_lt_one
    (hu.guard.mono fun _ hk => hk.sec ha hb) (fun _ hx => hu.sec hb hx)
  pair ha hb hc := JetBoundOn.of_pointwise hu.isOpen zero_lt_one
    (hu.guard.mono fun _ hk => hk.pair ha hb hc)
    (fun _ hx => (hu.sec (hb.trans hc) hx).sub (hu.sec hc hx))

/-- Pass the actual variation to the limit: replace it by a secant
using one small enough but fixed parameter. -/
lemma slope {x} (hx : x ∈ S) : Tendsto (fun K => var0 (g K) x) U (𝓝 (var0 u x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨a, ha, h1, hA⟩ : ∃ a : ℝ, a ≠ 0 ∧ |a| ≤ 1 ∧ A * |a| < ε/3 := by
    have hi := (tendsto_nhdsWithin_of_tendsto_nhds
      (s := {0}ᶜ) (tendsto_id (x := 𝓝 (0 : ℝ)))).abs
    exact (Eventually.and (show ∀ᶠ a : ℝ in 𝓝[≠] 0, a ≠ 0 from self_mem_nhdsWithin)
      ((hi.eventually (ge_mem_nhds (by simp))).and
        ((hi.const_mul A).eventually (gt_mem_nhds (by simpa))))).exists
  filter_upwards [hu.guard, Metric.tendsto_nhds.mp (hu.sec h1 hx) _ he] with K hk hsec
  apply lt_of_le_of_lt (dist_triangle4 _ (sec0 (g K) a x) (sec0 u a x) _)
  rw [dist_comm]
  have h := (hk.error hu.isOpen ha h1 x hx).norm_le
  have h' := (hu.slopes.error hu.isOpen ha h1 x hx).norm_le
  simp only [dist_eq_norm] at hsec ⊢
  linarith only [h, h', hsec, hA]

lemma first {T} (ht : T ⊆ S) : Dynamics.First (h+1) u T A where
  point _ hx := hu.slopes.deriv (ht hx)
  slice _ ha := ((hu.slopes.slice ha).order (Nat.le_succ _)).subset ht
  remainder a ha h1 := by
    have w := ((hu.slopes.error hu.isOpen (abs_pos.mp ha) h1).subset ht).const_smul a
    change JetBoundOn _ _ _ (a • (sec0 u a - var0 u)) _ (|a| * _) at w
    rw [smul_sub, smul_sec0, mul_left_comm, ← pow_two, sq_abs] at w
    exact w

end Tracks

/-- Convergence on compacta through jets. -/
lemma compact {v : Set ℝ → R3 → E} {u : R3 → E}
    (hs : IsOpen S) (hj : ∀ᶠ K in U, JetBoundOn (h+1) 1 1 (v K) S A)
    (hv : ∀ x ∈ S, Tendsto (v · x) U (𝓝 (u x)))
    {C} (hc : IsCompact C) (hcs : C ⊆ S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in U, JetBoundOn h 1 1 (u - v K) C ε := by
  obtain ⟨hu, ht⟩ := limit_jetNorm_of_pointwise hs zero_lt_one hj hv
  have hd : Tendsto (fun p => djet h 1 1 u p.2 (v p.1) p.2) (U ×ˢ 𝓟 C) (𝓝 0) := by
    rw [tendsto_djet_zero_iff zero_lt_one]
    intro i hi
    have t := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      ((ht i hi).mono hcs)
    exact tendsto_uniformity_iff_dist_tendsto_zero.mp (tendstoUniformlyOn_iff_tendsto.mp t)
  filter_upwards [hj, eventually_prod_principal_iff.mp (hd.eventually (ge_mem_nhds he))]
    with K hk hd x hx
  have h₁ := hu.smooth (hcs hx)
  have h₂ := (hk.order (Nat.le_succ _)).smooth (hcs hx)
  exact ⟨h₁.sub h₂, (djet_eq_sub h₁ h₂).ge.trans (hd _ hx)⟩

/-! ## Moments -/

private lemma test {L : ℝ} (hL : 0 < L) {φ : R3 → R3} (hφ : MomentTest L φ)
    {g : Set ℝ → R3 → R3} {u : R3 → R3}
    (hg : ∀ᶠ K in U, JetBoundOn (h+1) 1 1 (g K) univ A)
    (ht : ∀ x, Tendsto (g · x) U (𝓝 (u x))) :
    Tendsto (fun K => samplePair L (g K) φ) U (𝓝 (samplePair L u φ)) := by
  have hu := JetBoundOn.of_pointwise isOpen_univ zero_lt_one hg (fun x _ => ht x)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hg, compact isOpen_univ hg (fun x _ => ht x)
    (isCompact_closure_perBox L) (subset_univ _) (show 0 < ε/2/L^3 by positivity)]
    with K hk hs
  rw [dist_comm, Real.dist_eq, ← samplePair.sub L hu.contDiff.continuous
    hk.contDiff.continuous hφ.2.contDiff.continuous]
  apply lt_of_le_of_lt (samplePair.bound hL (fun _ hx => (hs _ (subset_closure hx)).norm_le)
    (fun x _ => (hφ.2 x trivial).norm_le))
  rw [mul_one, div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self he

variable {l : Line} {Λ : Carriers} {silent : R2 → Prop} {f : Fluid}

namespace Allow

variable (hl : Allow l h M A Λ silent) {t : ℝ}
include hl

lemma vorticity (ht : t ∈ l.p.I f) :
    Tracks h univ (l.p.eps 4)⁻¹
      (fun K a => Dr.ω ((holdLine l K).atPar a) f t)
      (fun a => D.ω (l.atPar a) f t) where
  isOpen := isOpen_univ
  guard := hl.success.mono fun _ hk => (hk.regular.ω_slopes f t ht).order (by omega)
  conv ha x _ := ((hl.ready ha f).ω_conv ht).apply x

private lemma mom (ht : t ∈ l.p.I f) {φ} (hφ : MomentTest l.s.L φ) :
    Tendsto (fun K => Dr.moment (holdLine l K).toRun f t φ) U (𝓝 (D.moment l.toRun f t φ)) := by
  have z := hl.vorticity ht
  have hz := test hl.good.L_pos hφ
    (z.guard.mono fun _ hk => hk.zero_slice)
    (fun x => z.conv (by simp) x trivial)
  simp only [Line.atPar_zero] at hz
  exact hz

private lemma momVar (ht : t ∈ l.p.I f) {φ} (hφ : MomentTest l.s.L φ) :
    Tendsto (fun K => Dr.momentVar (holdLine l K) f t φ) U (𝓝 (D.momentVar l f t φ)) :=
  let z := hl.vorticity ht
  test hl.good.L_pos hφ (z.guard.mono fun _ hk => hk.variation z.isOpen)
    (fun _ => z.slope trivial)

lemma moments : D.Moments l A l.p.gain where
  size f t ht φ hφ :=
    ⟨le_of_tendsto (hl.mom ht hφ).abs
        (hl.success.mono fun _ hk => (hk.moments.size f t ht φ hφ).1),
     le_of_tendsto (hl.momVar ht hφ).abs
        (hl.success.mono fun _ hk => (hk.moments.size f t ht φ hφ).2)⟩
  compare t ht φ hφ :=
    have hv : t ∈ l.p.I .visc := l.p.I_subset _ ht
    ⟨le_of_tendsto ((hl.mom hv hφ).sub (hl.mom ht hφ)).abs
        (hl.success.mono fun _ hk => (hk.moments.compare t ht φ hφ).1),
     le_of_tendsto ((hl.momVar hv hφ).sub (hl.momVar ht hφ)).abs
        (hl.success.mono fun _ hk => (hk.moments.compare t ht φ hφ).2)⟩

/-! ## Output comparison -/

lemma read (f : Fluid) :
    Tracks h (interior (l.p.strip 3.9)) (l.p.eps 10)⁻¹
      (fun K a => Dr.Q ((holdLine l K).atPar a) f)
      (fun a => D.Q (l.atPar a) f) where
  isOpen := isOpen_interior
  guard := hl.success.mono fun _ hk => (hk.slopes f).subset interior_subset
  conv ha _ hx := (hl.ready ha f).Q_conv
    (l.p.strip_mono (by norm_num) (interior_subset hx))

lemma variations : D.Variations l h where
  vort := ⟨_, fun _ _ ht => (hl.vorticity ht).first le_rfl⟩
  observe := ⟨_, fun f => (hl.read f).first fun _ hx =>
    mem_interior_iff_mem_nhds.mpr (l.p.strip_mem_nhds (by norm_num) hx)⟩

lemma output (f : Fluid) (x) (hx : x ∈ interior (l.p.strip 3.9)) :
    Tendsto (fun K => Dr.output (holdLine l K) f x) U (𝓝 (D.output l f x)) := by
  have z := hl.read f
  have ht := (z.conv (a := 0) (by simp) x hx).prodMk_nhds (z.slope hx)
  simp only [Line.atPar_zero] at ht
  exact ht

lemma error {C} (hc : IsCompact C) (hC : C ⊆ interior (l.p.strip 3.9))
    {ε} (he : 0 < ε) (f : Fluid) :
    ∀ᶠ K in U, DJetOn (h+1) (l.p.d .visc 1) (D.output l f - Dr.output (holdLine l K) f) C ε := by
  have hd : |l.p.d .visc 1| ≤ 1 := by
    rw [abs_of_pos (l.p.d_pos _ _), Param.d, l.p.R_one]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (le_trans (by norm_num) l.p.two_V)
      (one_le_pow₀ (le_trans (by norm_num) l.p.two_Rf)))
  have z := hl.read f
  let b := (l.p.eps 10)⁻¹
  refine (compact (A := b+b) z.isOpen ?_ (hl.output f) hc hC he).mono
    fun _ hk => DJetOn.of_jet hk hd
  filter_upwards [z.guard] with K hk
  have j := (hk.zero_slice.order (Nat.le_succ _)).prodMk (hk.variation z.isOpen)
  simp only [Line.atPar_zero] at j
  exact j

end Allow

omit [CompleteSpace E] in
/-- The local spectral condition passes to the limit. -/
lemma local_band {p w X d} {v : Set ℝ → R3 → E} {u : R3 → E}
    (hg : ∀ᶠ K in U, Spec.HH p w X h d A (v K))
    (he : ∀ {C}, IsCompact C → C ⊆ cylinder X (3/2) →
      ∀ {ε}, 0 < ε → ∀ᶠ K in U, DJetOn h d (u - v K) C ε) :
    Spec.HH p w X h d A u where
  jet x hx := by
    have j ε (hp : 0 < ε) : DJetAt h d u x (A+ε) := by
      obtain ⟨K, hk, he⟩ := (hg.and (he isCompact_singleton (singleton_subset_iff.mpr hx) hp)).exists
      rw [← add_sub_cancel (v K) u]
      exact (hk.jet x hx).add (he x rfl)
    exact ⟨JetBoundAt.smooth (j _ zero_lt_one), le_of_forall_pos_le_add fun _ hp => (j _ hp).le⟩
  approx z ε hp := by
    obtain ⟨a, ha, ha'⟩ := exists_between hp
    -- Need only a single height (corresponding to the locality of the
    -- hypothesis); in particular it suffices to control a compact set.
    let C := (put · z) '' Metric.closedBall X (3/2)
    have hc : IsCompact C := (isCompact_closedBall ..).image
      (continuous_put.comp (continuous_id.prodMk continuous_const))
    have hC : C ⊆ cylinder X (3/2) := by
      rintro _ ⟨y, hy, rfl⟩
      change ‖hor (put y z) - X‖ ≤ _
      rw [hor_put, ← dist_eq_norm]
      exact hy
    obtain ⟨K, hk, he⟩ := (hg.and (he hc hC (sub_pos.mpr ha'))).exists
    obtain ⟨g, pg, rg, bg, j⟩ := hk.approx z a ha
    refine ⟨g, pg, rg, bg, fun x hx hz => ?_⟩
    have xc : x ∈ C := ⟨hor x, Metric.mem_closedBall.mpr ((dist_eq_norm ..).le.trans hx),
      hz ▸ put_hor x⟩
    simpa only [Pi.sub_apply, sub_add_sub_cancel, sub_add_cancel] using
      (he x xc).add (j x hx hz)

lemma Allow.readings (hl : Allow l h M A Λ silent) : D.Readings l h M Λ silent := by
  intro X hX quiet hq w hw
  have sub : cylinder X (3/2) ⊆ interior (l.p.strip 3.9) := by
    intro x hx
    refine mem_interior_iff_mem_nhds.mpr (l.p.strip_mem_nhds (a := 3.5) (by norm_num) ?_)
    refine (norm_le_norm_sub_add (hor x) X).trans ((add_le_add hx hX).trans ?_)
    linarith only [l.p.one_le_sqrtκ]
  have good := hl.success.mono fun _ hk => hk.readings X hX quiet hq w hw
  exact ⟨fun f => local_band (good.mono fun _ hk => hk.1 f)
      (fun hc hC _ he => hl.error hc (hC.trans sub) he f),
    fun _ hx => le_of_tendsto ((hl.output _ _ (sub hx)).sub (hl.output _ _ (sub hx))).norm
      (good.mono fun _ hk => hk.2 _ hx)⟩

end VorticityPreparation.VortexLayer.Temporal

namespace VorticityPreparation.VortexLayer

open Temporal

public theorem finishAPI [KernelTheory] : FinishAPI where
  finish {p h σ M A s} hs up H := by
    refine ⟨D, fun Λ hΛ => ?_⟩
    obtain ⟨r, init, works⟩ := H Λ hΛ
    refine ⟨r, init, fun q hq => ?_⟩
    have hl : Allow (r.line p s Λ q) h M A Λ (q.silent Λ) := by
      refine ⟨hs, ⟨_, hq.env, hq.denv⟩, ?_⟩
      filter_upwards [good hq.env hs.L_pos, good hq.denv hs.L_pos] with K he hd
      exact works { q with env := holdEnv q.env K, denv := holdEnv q.denv K }
        ⟨hq.target, hq.dir, he, hd⟩
    exact ⟨fun a ha f => (hl.ready (abs_le.mpr ha) f).evolves,
      hl.variations, up D _ rfl Λ hΛ _ hl.readings, hl.moments⟩

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
