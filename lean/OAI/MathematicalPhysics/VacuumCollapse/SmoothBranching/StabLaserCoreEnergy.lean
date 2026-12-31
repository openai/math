module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Mor

/-!
# Local energy estimate

Here we integrate the identities of `Mor`, initially for compactly
supported fields on a slab in spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open Filter Set MeasureTheory

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WJ Gauge Ultra

sb_fix_matrix

/-! ## More outer norm lemmas -/

namespace Ultra.GBound

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}
  {r : Hy ℝ} {μ : Hy (Measure α)}

theorem lpositive {f : Hy (α → ℝ)} (hi : Ev (Integrable f μ))
    (hp : Ev (∀ᵐ x ∂μ, 0 ≤ f x)) (h : R (∫ x, f x ∂μ) r) :
    GBound R (L1 μ) f r := by
  refine ⟨_, ?_, h⟩
  filter_upwards [hi,hp] with i hi hp
  exact ⟨integral_nonneg_of_ae hp, _, hi, hp.mono fun _ hx => (Real.norm_of_nonneg hx).le,
    le_rfl⟩

variable [hr : GRel R b]
include hr

theorem lof_neg {f : Hy (α → ℝ)} (hi : Ev (Integrable f μ))
    (h : R (∫ x, f x ∂μ) r) (hn : GBound R (L1 μ) (fun x => (f x)⁻) r) :
    GBound R (L1 μ) f r := by
  have hi' : Ev (Integrable (fun x => (f x)⁻) μ) := hi.mono fun hi => hi.neg_part
  have hh : GBound R (L1 μ) (fun x => f x + (f x)⁻) r := by
    apply lpositive (filter_all _ => (¡hi).add ¡hi')
      (.of_forall (.of_forall fun x => neg_le_iff_add_nonneg'.mp (le_max_left _ _)))
    apply GRel.pre _ (GRel.add h hn.lintegral_real)
    exact b.of_bound (.of_ev_eq (filter_all _ => integral_add ¡hi ¡hi'))
  simpa using hh.lsub hn

variable [Nonempty α] {p : OneTwo}

theorem ldomSet {A : Hy (Set α)} {f : Hy (α → E)} {g : Hy (α → F)}
    (hf : GBound R (L p (μ.restrict A)) f r) (hA : Ev (MeasurableSet A))
    (h : ∀ x : Hy α, Ev (x ∈ A) → ‖g x‖ ≲[b] ‖f x‖) :
    GBound R (L p (μ.restrict A)) g r :=
  hf.ldomOn (fun x => x ∈ A) (hA.mono fun h => ae_restrict_mem h) h

theorem lprodMk {f : Hy (α → E × F)}
    (h₁ : GBound R (L p μ) (fun x => (f x).1) r)
    (h₂ : GBound R (L p μ) (fun x => (f x).2) r) : GBound R (L p μ) f r :=
  h₁.lpair h₂ fun x => by vgrow []

omit [Nonempty α] in
theorem lpi {I : Type*} [Fintype I] {f : Hy (α → I → E)}
    (h : ∀ i : I, GBound R (L p μ) (fun x => f x i) r) : GBound R (L p μ) f r := by
  refine (lsum (T := Finset.univ) (u := fun i x => ‖f x i‖) fun i _ => (h i).lnorm).lle ?_
  exact .of_forall fun x => le_trans
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => Finset.single_le_sum (f := fun i => ‖f x i‖)
        (by intros; positivity) (Finset.mem_univ i)) (le_abs_self _)

theorem lof_clm [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Hy (α → E)} (h : ∀ L : E →L[ℝ] ℝ, GBound R (Gauge.L p μ) (fun x => L (f x)) r) :
    GBound R (L p μ) f r := by
  let B := Module.finBasis ℝ E
  apply (lsum (T := Finset.univ) (u := fun i x => B.repr (f x) i • B i) ?_).lle
  · exact .of_forall fun x => by rw [B.sum_repr]
  · exact fun i _ => (h (B.coord i).toContinuousLinearMap).ldom fun x => by
      change _ ≲[b] ‖B.repr (f x) i‖
      vgrow []

end Ultra.GBound

namespace Stab.Laser.Core
open SmoothBranching.Extensions

/-! ## Hardy inequality, with regularized radii -/

namespace Hardy

def denom (z : V 3) (k : ℝ) (x : V 3) : ℝ := k^2 + ∑ i, (x i - z i)^2

variable {k : ℝ} {x z : V 3}

theorem pos (hk : 0 < k) : 0 < denom z k x := by unfold denom; positivity

theorem le_radius : 0 ≤ k → denom z k x ≤ 3 * (k + ‖x-z‖)^2 := by
  intro hk
  have e : ∑ i, (x i - z i)^2 ≤ ∑ _i : Fin 3, ‖x-z‖^2 :=
    Finset.sum_le_sum fun i _ => sq_le_sq.mpr
      ((norm_le_pi_norm (x-z) i).trans (le_abs_self _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  unfold denom
  push_cast at e
  nlinarith [norm_nonneg (x-z)]

theorem cd : ContDiff ℝ 1 (denom z k) := by unfold denom; fun_prop

open ContinuousLinearMap

theorem deriv (i : Fin 3) : pd i (denom z k) x = 2 * (x i - z i) := by
  unfold pd denom
  have h (j : Fin 3) : fderiv ℝ (fun y : V 3 => y j) x (Pi.single i 1) =
      if j = i then 1 else 0 := pd_proj j
  simp (disch := fun_prop) [fderiv_fun_sum, fderiv_fun_pow, fderiv_sub_const, h]

def field (z : V 3) (k : ℝ) (u : V 3 → ℝ) (i : Fin 3) (x : V 3) :=
  (x i - z i) * u x ^ 2 / denom z k x

variable {u : V 3 → ℝ}

theorem field_cd (hk : 0 < k) (hu : ContDiff ℝ 1 u) (i) :
    ContDiff ℝ 1 (field z k u i) :=
  (((contDiff_apply ℝ ℝ _).sub contDiff_const).mul (hu.pow _)).div cd fun _ => (pos hk).ne'

theorem field_bulk (hk : 0 < k) (hu : ContDiff ℝ 1 u) (i) :
    u x ^ 2 / denom z k x -
      (x i - z i)^2 * (5 / 2 * u x ^ 2 / denom z k x ^ 2) ≤
        pd i (field z k u i) x + 2 * pd i u x ^ 2 := by
  have F : denom z k * field z k u i =
      (fun y : V 3 => y i - z i) * (u*u) := by
    funext y
    exact (mul_div_cancel₀ _ (pos hk).ne').trans (by simp [sq])
  have d := hu.differentiable (by decide) x
  have e := congrArg (fun f => pd i f x) F
  have dy : pd i (fun y => y i - z i) x = 1 := by rw [pd,fderiv_sub_const,← pd,pd_proj,ite_eq_left rfl]
  rw [pd_mul (cd.differentiable (by decide) x)
    ((field_cd hk hu i).differentiable (by decide) x),
    deriv,pd_mul (by fun_prop) (d.mul d),dy,pd_mul d d,Pi.mul_apply] at e
  apply algebra (pos hk) e
where
  algebra {w y u v d : ℝ} (hw : 0 < w)
      (e : 2*y*(y*u^2/w) + w*d = 1*(u*u) + y*(v*u+u*v)) :
      u^2/w - y^2*(5/2*u^2/w^2) ≤ d + 2*v^2 := by
    field_simp at e ⊢
    linarith [sq_nonneg (y*u + 2*w*v)]

theorem bulk (hk : 0 < k) (hu : ContDiff ℝ 1 u) :
    (u x / (k + ‖x-z‖)) ^ 2 ≤
      6 * (currentDiv (field z k u) x + 6 * ‖grad u x‖ ^ 2) := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (field_bulk (z := z) (x := x) hk hu i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((norm_le_pi_norm (grad u x) i).trans (le_abs_self _)))
        (by norm_num)))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib] at e
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  have d : ∑ i, (x i - z i)^2 ≤ denom z k x := le_add_of_nonneg_left (sq_nonneg _)
  exact algebra (pos hk) (by positivity) d (le_radius hk.le) e
where
  algebra {w r u a p q : ℝ} (hw : 0 < w) (hr : 0 < r) (ha : a ≤ w) (hd : w ≤ 3*r^2)
      (e : 3*(u^2/w) - a*(5/2*u^2/w^2) ≤ p + 3*(2*q^2)) :
      (u/r)^2 ≤ 6*(p+6*q^2) := by
    have l : (u/r)^2 ≤ 3*(u^2/w) := by field_simp; nlinarith
    have h : a*(5/2*u^2/w^2) ≤ 5/2*(u^2/w) := by field_simp; nlinarith
    linarith

theorem scalar (z : V 3) (hk : 0 < k) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {b : ℝ} (hb : L2 volume (grad u) b) :
    L2 volume (fun x => u x / (k + ‖x-z‖)) (6*b) := by
  let J := field z k u
  have cdJ (i) : ContDiff ℝ 1 (J i) := field_cd hk hu i
  have hcJ (i) : HasCompactSupport (J i) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    exact fun x hx hz => hx (by simp [J,field,hz])
  have hJ : Integrable (currentDiv J) := by
    unfold currentDiv
    exact integrable_finsetSum _ fun i _ =>
      Continuous.integrable_of_hasCompactSupport
        (continuous_iff_continuousAt.mpr fun _ =>
          ((cdJ i).contDiffAt.pd i (m := 0) (by decide)).continuousAt)
        (compact_pd (hcJ i) _)
  obtain ⟨b0,g,ig,hg,e⟩ := hb
  refine ⟨by positivity, fun x => 6 * (currentDiv J x + 6*g x),
    (hJ.add (ig.const_mul _)).const_mul _, ?_, ?_⟩
  · filter_upwards [hg] with x hx
    simp only [OneTwo.pow_two, Real.norm_eq_abs, sq_abs]
    apply (bulk hk hu).trans
    gcongr
    exact hx
  · rw [integral_const_mul, integral_add hJ (ig.const_mul _), integral_const_mul,
      integral_currentDiv cdJ hcJ]
    simp only [OneTwo.pow_two] at e ⊢
    linarith

end Hardy

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem hardy {k : Hy ℝ} (z : Hy (V 3)) {u : Hy (V 3 → E)} (hk : Ev (0 < k))
    (hu : Ev (ContDiff ℝ 1 u)) (hc : Ev (HasCompactSupport u)) {b : Hy ℝ}
    (hb : grad u ≲g[L2 volume] b) :
    (fun x => (k + ‖x-z‖)⁻¹ • u x) ≲g[L2 volume] b := by
  apply GBound.lof_clm
  intro L
  simp only [map_smul, smul_eq_mul, ← div_eq_inv_mul]
  have h : grad (L ∘ u) ≲g[L2 volume] b := by
    apply GBound.lpi
    intro i
    apply hb.ldom
    intro x
    have e : Ev (grad (L ∘ u) x i = L (grad u x i)) :=
      filter_all _ => pd_clm_comp L ((¡hu).differentiable (by decide) x)
    have e' : Ev (‖grad (L ∘ u) x i‖ = ‖L (grad u x i)‖) :=
      e.mono fun h => congrArg _ h
    have n : Ev (‖grad u x i‖ ≤ ‖grad u x‖) := .of_forall (norm_le_pi_norm _ _)
    vgrow [n,e']
  obtain ⟨w,hw,d⟩ := h
  exact ⟨_, filter_all _ => Hardy.scalar z ¡hk
    (L.contDiff.comp ¡hu) ((¡hc).comp_left (map_zero L)) ¡hw, by ugrow [d]⟩

end

/-! ## Slab integration -/

local notation "X4" => V 4
local notation "M4" => Mat 4 4
local notation "Div" => Gate.currentDiv

def slice {E : Type*} (u : X4 → E) (t : ℝ) : V 3 → E := fun y => u (tx t y)

def flux (J : X4 → X4) (t : ℝ) : V 3 → ℝ := slice (fun x => J x 0) t

abbrev bulkμ (a b : ℝ) : Measure (V 4) := volume.restrict (slab4 (Icc a b))

theorem bulk_meas (a b : Hy ℝ) : Ev (MeasurableSet (slab4 (Icc a b))) :=
  .of_forall (isClosed_slab4 isClosed_Icc).measurableSet

theorem bulk_ae (a b : Hy ℝ) : Ev (∀ᵐ x ∂bulkμ a b, x ∈ slab4 (Icc a b)) :=
  (bulk_meas a b).mono fun h => ae_restrict_mem h

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F]

theorem spread {u : Hy (X4 → E)} {a b c : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop}
    {B : Budget} [GRel R B] (hab : Ev (a ≤ b))
    {ν : Hy (Measure (V 3))} {σ : Hy (Measure X4)} (n : Ev (SFinite ν))
    (mp : Ev (MeasurePreserving (txCLE 3) ((volume.restrict (Icc a b)).prod ν) σ))
    (m : Ev (AEStronglyMeasurable u σ))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → GBound R (L2 ν) (slice u t) c) :
    GBound R (L2 σ) u (√(b-a) * c) := by
  let μ : Hy (Measure ℝ) := volume.restrict (Icc a b)

  have t : GBound R (L2 (μ.prod ν)) (u ∘ txCLE 3) (√(μ.real univ) * c) :=
    .luniformOn (.of_forall (by intro; dsimp [μ]; infer_instance))
      n
      (filter_all _ => (¡m).comp_quasiMeasurePreserving (¡mp).quasiMeasurePreserving)
      (fun t => t ∈ Icc a b) (.of_forall (ae_restrict_mem measurableSet_Icc)) h
  have mp' : Ev (MeasurePreserving (txCLE 3).symm σ (μ.prod ν)) :=
    mp.mono fun e => .symm (txCLE 3).toHomeomorph.toMeasurableEquiv e
  have e : Ev (μ.real univ = b-a) := by
    filter_upwards [hab] with i hab
    simp [μ,Measure.real,sub_nonneg.mpr hab]
  refine ((t.trans_base (by ugrow [e])).lmp mp').lle (.of_forall fun x => ?_)
  simp

theorem bulk_spread {u : Hy (X4 → E)} {a b : Hy ℝ} (hab : Ev (a ≤ b))
    (m : Ev (AEStronglyMeasurable u (bulkμ a b))) {c : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice u t ≲g[L2 volume] c) :
    u ≲g[L2 (bulkμ a b)] (√(b-a) * c) :=
  spread hab (.of_forall inferInstance) (.of_forall (measure_slab4 _)) m h

structure TestField (n : ℕ∞ω) (a b : ℝ) (u : X4 → E) : Prop where
  cd : ∀ x ∈ slab4 (Icc a b), ContDiffAt ℝ n u x
  compact : HasCompactSupport u

variable {n : ℕ∞ω} {a b t : ℝ} {u : X4 → E}

theorem TestField.slice_cd (h : TestField n a b u) (ht : t ∈ Icc a b) :
    ContDiff ℝ n (slice u t) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (h.cd (tx t y) (by simpa)).comp y (contDiff_const.tx contDiff_id).contDiffAt

theorem TestField.integrable (h : TestField n a b u) : Integrable u (bulkμ a b) :=
  integrable_closed (fun x hx => (h.cd x hx).continuousAt.continuousWithinAt)
    h.compact (isClosed_slab4 isClosed_Icc)

theorem TestField.mem_slice (h : TestField n a b u) (ht : t ∈ Icc a b) :
    (L2 volume).mem (slice u t) := by
  have c : HasCompactSupport (slice u t) := compact_tx h.compact t
  have c' : HasCompactSupport (fun x => ‖slice u t x‖^2) :=
    c.comp_left (g := fun z => ‖z‖^2) (by simp)
  have d := h.slice_cd ht
  have d' : Continuous (fun x => ‖slice u t x‖^2) := d.continuous.norm.pow 2
  exact ⟨_, ball.lof_integrable_sq (d'.integrable_of_hasCompactSupport c')⟩

omit [NormedSpace ℝ E] in
theorem compact_vanish {v : X4 → F} (hc : HasCompactSupport u)
    (hz : ∀ x ∉ tsupport u, v x = 0) : HasCompactSupport v :=
  .of_support_subset_isCompact hc fun _ hx => by_contradiction fun e => hx (hz _ e)

omit [NormedSpace ℝ E] in
theorem vanish_soon {v : X4 → F} (hz : ∀ x ∉ tsupport u, v x = 0)
    {x} (hx : x ∉ tsupport u) : v =ᶠ[𝓝 x] 0 :=
  Eventually.mono ((isClosed_tsupport u).isOpen_compl.eventually_mem hx) fun y hy => hz y hy

theorem TestField.on_support [NormedSpace ℝ F] {k} {v : X4 → F}
    (h : TestField n a b u)
    (hz : ∀ x ∉ tsupport u, v x = 0)
    (hd : ∀ x ∈ slab4 (Icc a b), x ∈ tsupport u → ContDiffAt ℝ k v x) :
    TestField k a b v := by
  refine ⟨?_,compact_vanish h.compact hz⟩
  intro x hx
  by_cases d : x ∈ tsupport u
  · exact hd x hx d
  · exact contDiffAt_const.congr_of_eventuallyEq (vanish_soon hz d)

theorem j1_vanish {x} (hx : x ∉ tsupport u) : j1 u x = 0 := by
  rw [j1_congr (notMem_tsupport_iff_eventuallyEq.mp hx), j1_zero]

theorem TestField.jet (h : TestField 2 a b u) :
    TestField 1 a b (j1 u) :=
  h.on_support (fun _ => j1_vanish) fun x hx _ => j1_cd (h.cd x hx) le_rfl

variable {J : X4 → X4}

theorem div_vanish {x} (hx : J =ᶠ[𝓝 x] 0) : Div J x = 0 := by
  unfold Gate.currentDiv
  apply Finset.sum_eq_zero
  intro i _
  have e : (fun x => J x i) =ᶠ[𝓝 x] (fun _ => 0) :=
    hx.mono fun y hy => congrFun hy i
  rw [e.fderiv_eq]
  simp

theorem TestField.comp [NormedSpace ℝ F] (h : TestField n a b u) (L : E →L[ℝ] F) :
    TestField n a b (L ∘ u) :=
  ⟨fun _ hx => L.contDiff.comp_contDiffAt _ (h.cd _ hx), h.compact.comp_left (map_zero _)⟩

theorem TestField.pi (h : TestField n a b J) (i : Fin 4) :
    TestField n a b (fun x => J x i) := h.comp (.proj i)

theorem TestField.div (h : TestField 1 a b J) :
    TestField 0 a b (Div J) := by
  apply h.on_support (fun _ hx => div_vanish (notMem_tsupport_iff_eventuallyEq.mp hx))
  intro x hx _
  change ContDiffAt ℝ 0 (fun x => ∑ i, pd i (fun y => J y i) x) x
  exact ContDiffAt.sum (fun i _ => ((h.pi i).cd _ hx).pd i le_rfl)

theorem TestField.integral (h : TestField 1 a b J) (hab : a ≤ b) :
    (∫ x, Div J x ∂bulkμ a b) = (∫ y, flux J b y) - ∫ y, flux J a y :=
  integral_slab4_currentDiv hab (fun i => (h.pi i).cd) (fun i => (h.pi i).compact)

theorem TestField.flux_integrable (h : TestField n a b J) (ht : t ∈ Icc a b) :
    Integrable (flux J t) :=
  ((h.pi 0).slice_cd ht).continuous.integrable_of_hasCompactSupport
    (compact_tx (h.pi 0).compact t)

end

/-! ## Positive energy estimate in smallness form -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def charge (A : X4 → M4) (u : X4 → E) (x : X4) : ℝ :=
  ‖j1 u x‖ * ((1 + ‖grad A x‖) * ‖j1 u x‖ + ‖wavePrincipal (A x) u x‖)

structure EnergyPoint (A : Hy (X4 → M4)) (x : Hy X4) : Prop where
  cd : Ev (ContDiffAt ℝ 1 A x)
  symm : Ev ((A x).IsSymm)
  good : ∃ m : M4, Gate.GoodWave m ∧ Near (𝓝 m) (A x)

structure EnergyField (a b : Hy ℝ) (A : Hy (X4 → M4)) (u : Hy (X4 → E)) : Prop where
  le : Ev (a ≤ b)
  test : Ev (TestField 2 a b u)
  atPoint : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
    EnergyPoint A x

namespace EnergyField

variable {a b : Hy ℝ} {A : Hy (X4 → M4)} {u : Hy (X4 → E)} {x : Hy X4}

theorem cd (h : EnergyField a b A u) (hx : Ev (x ∈ slab4 (Icc a b))) :
    Ev (ContDiffAt ℝ 2 u x) :=
  filter_all _ => (¡h.test).cd _ ¡hx

theorem vanish {A : X4 → M4} {u : X4 → E} {x} (hx : x ∉ tsupport u) :
    energyCurrent A u x = 0 := energyCurrent_zero (j1_vanish hx)

theorem field (h : EnergyField a b A u) :
    Ev (TestField 1 a b (energyCurrent A u)) := by
  have cd : Ev (∀ x ∈ slab4 (Icc a b), x ∈ tsupport u → ContDiffAt ℝ 1 A x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun d => (h.atPoint x hx d).cd
  filter_upwards [cd,h.test] with i c f
  exact f.on_support (fun _ => vanish) fun x hx d =>
    energyCurrent_cd (c x hx d) (f.cd _ hx)

variable [FiniteDimensional ℝ E] [Gate.StressAPI]

theorem flux_point (h : EnergyField a b A u) (hx : Ev (x ∈ slab4 (Icc a b))) :
    Ev (0 ≤ energyCurrent A u x 0) ∧ energyCurrent A u x 0 ≐ ‖j1 u x‖^2 := by
  by_cases d : Ev (x ∈ tsupport u)
  · obtain ⟨m,g,n⟩ := (h.atPoint x hx d).good
    have e := goodWave_near g n (h.atPoint x hx d).symm
    exact ⟨filter_all _ => energyCurrent_nonneg ¡e, energyCurrent_coercive g n⟩
  · have v : Ev (energyCurrent A u x 0 = 0) :=
      (ev_not.mpr d).mono fun d => congrFun (vanish d) _
    have z : Ev (‖j1 u x‖ = 0) := (ev_not.mpr d).mono fun d => norm_eq_zero.mpr (j1_vanish d)
    exact ⟨v.mono fun h => h.ge, by ugrow [v,z]⟩

theorem charge_point (h : EnergyField a b A u) (hx : Ev (x ∈ slab4 (Icc a b))) :
    Div (energyCurrent A u) x ≲ charge A u x := by
  by_cases d : Ev (x ∈ tsupport u)
  · have e := h.atPoint x hx d
    obtain ⟨m,g,n⟩ := e.good
    unfold charge
    apply energyCurrent_div_le (L := 1 + ‖grad A x‖) e.cd (h.cd hx)
      (goodWave_near g n e.symm) (limited_of_near n) <;> ugrow []
  · have v : Ev (Div (energyCurrent A u) x = 0) :=
      (ev_not.mpr d).mono fun d => div_vanish (vanish_soon (fun _ => vanish) d)
    ugrow [v]

theorem slice_iff (h : EnergyField a b A u) {t M : Hy ℝ} (ht : Ev (t ∈ Icc a b)) :
    slice (j1 u) t ≺₀g[L2 volume] M ↔
    (∫ y, flux (energyCurrent A u) t y) ≺₀[Budget.base] M^2 := by
  have hp (y : Hy (V 3)) :
      Ev (0 ≤ flux (energyCurrent A u) t y) ∧
      flux (energyCurrent A u) t y ≐ ‖slice (j1 u) t y‖^2 :=
    h.flux_point (x := tx t y) (ht.mono fun _ => by simpa)
  constructor
  · intro g
    exact (g.lsq.ldom (g := flux (energyCurrent A u) t) fun y => by
      simp only [Real.norm_eq_abs]; ugrow [(hp y).2]).lintegral_real
  · intro g
    have hi : Ev (Integrable (flux (energyCurrent A u) t)) :=
      filter_all _ => (¡h.field).flux_integrable ¡ht
    have hn : Ev (∀ y, 0 ≤ flux (energyCurrent A u) t y) := ev_forall.mpr fun y => (hp y).1
    exact .lof_sq ((GBound.lpositive hi (hn.mono fun e => .of_forall e) g).ldom fun y => by
      simp only [Real.norm_eq_abs]; ugrow [(hp y).2])

theorem endpoints (h : EnergyField a b A u) {M : Hy ℝ}
    (hw : charge A u ≺₀g[L1 (bulkμ a b)] M^2) :
    slice (j1 u) a ≺₀g[L2 volume] M ↔ slice (j1 u) b ≺₀g[L2 volume] M := by
  have hd : Div (energyCurrent A u) ≺₀g[L1 (bulkμ a b)] M^2 :=
    hw.ldomSet (bulk_meas ..) fun x hx => by
      simp only [Real.norm_eq_abs]; ugrow [h.charge_point hx]

  let J : Hy (X4 → X4) := energyCurrent A u
  have e : Ev ((∫ x, Div J x ∂bulkμ a b) = (∫ y, flux J b y) - ∫ y, flux J a y) :=
    filter_all _ => (¡h.field).integral ¡h.le
  unfold J at e
  rw [h.slice_iff (h.le.mono fun hab => left_mem_Icc.mpr hab),
    h.slice_iff (h.le.mono fun hab => right_mem_Icc.mpr hab)]
  constructor <;> intro g <;> ugrow [g,e,hd.lintegral_real]

end EnergyField

/-! ## Morawetz estimate with a work integral -/

namespace Mor

def jet (r : X4 → ℝ) (u : X4 → E) (x : X4) :=
  (grad u x, (r x)⁻¹ • u x)

def wt (d : ℝ) (r : X4 → ℝ) (x : X4) := √(d / r x)

def cost (A : X4 → M4) (u : X4 → E) (r ℓ : X4 → ℝ) (x : X4) : ℝ :=
  |ℓ x| * ‖jet r u x‖ + ‖wavePrincipal (A x) u x‖

def spent (A : X4 → M4) (u : X4 → E) (r ℓ : X4 → ℝ) (x : X4) : ℝ :=
  ‖jet r u x‖ * cost A u r ℓ x

theorem jet_vanish {r : X4 → ℝ} {u : X4 → E} {x}
    (hx : x ∉ tsupport u) : jet r u x = 0 :=
  Prod.ext (congrArg Prod.snd (j1_vanish hx))
    (show _ • u x = 0 by rw [image_eq_zero_of_notMem_tsupport hx, smul_zero])

abbrev Frame.rad (f : Hy Frame) (s : Scale) : Hy (X4 → ℝ) := f.radius s.K⁻¹

structure Point (s : Scale) (f : Hy Frame) (A : Hy (X4 → M4)) (x : Hy X4)
    (L : Hy ℝ) : Prop extends EnergyPoint A x where
  frame : Frame.NearGood f x
  one : 1 ≲ L
  lip : ‖grad A x‖ ≲ L
  err : ‖A x - f.mat x‖ ≲ Frame.R f s x * L
  drift : ‖f.drift x‖ ≲ Frame.R f s x * L

structure Patch (s : Scale) (f : Hy Frame) (a b : Hy ℝ) (A : Hy (X4 → M4))
    (u : Hy (X4 → E)) (ℓ : Hy (X4 → ℝ)) : Prop where
  le : Ev (a ≤ b)
  test : Ev (TestField 2 a b u)
  point : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
    Point s f A x (ℓ x)

abbrev multiplier (s : Scale) (f : Hy Frame) (A : Hy (X4 → M4)) (u : Hy (X4 → ℝ)) :
    Hy (X4 → X4) := f.field (exponent s) s.K⁻¹ A u

namespace Patch

variable {s : Scale} {f : Hy Frame} {a b : Hy ℝ} {A : Hy (X4 → M4)}
  {ℓ : Hy (X4 → ℝ)}

local notation "r" => Frame.rad f s

theorem energy {u : Hy (X4 → E)} (h : Patch s f a b A u ℓ) :
    EnergyField a b A u :=
  ⟨h.le, h.test, fun x hx d => (h.point x hx d).toEnergyPoint⟩

section Scalar

variable {u : Hy (X4 → ℝ)}

theorem field (h : Patch s f a b A u ℓ) : Ev (TestField 1 a b (multiplier s f A u)) := by
  have d : Ev (∀ x ∈ slab4 (Icc a b), x ∈ tsupport u →
      f.Good (x 0) ∧ ContDiffAt ℝ 1 A x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun dx =>
      let p := h.point x hx dx; ev_and.mpr ⟨p.frame.ev,p.cd⟩
  filter_upwards [d,h.test,s.K_pos] with i e t k
  exact t.on_support (fun _ hx => Frame.field_zero (j1_vanish hx)) fun x hx dx =>
    let ⟨g,c⟩ := e x hx dx; g.field_cd (inv_pos.mpr k) c (t.cd _ hx)

local notation "J" => multiplier s f A u

theorem current (h : Patch s f a b A u ℓ) {x : Hy X4} (hx : Ev (x ∈ slab4 (Icc a b))) :
    ‖J x‖ ≲ ‖jet r u x‖^2 ∧
    (Div J x)⁻ ≲ spent A u r ℓ x ∧
    (wt (d s) r x * ‖jet r u x‖)^2 ≲ |Div J x| + |spent A u r ℓ x| := by
  by_cases dx : Ev (x ∉ tsupport u)
  · have e : Ev (‖J x‖ = 0 ∧ Div J x = 0 ∧ ‖jet r u x‖ = 0) := by
      filter_upwards [dx] with i dx
      have m := fun y (dy : y ∉ tsupport u) =>
        show J y = 0 from Frame.field_zero (j1_vanish dy)
      exact ⟨norm_eq_zero.mpr (m _ dx), div_vanish (vanish_soon m dx),
        norm_eq_zero.mpr (jet_vanish dx)⟩
    have n : Ev ((Div J x)⁻ = 0) := e.mono fun t => by rw [t.2.1]; simp
    refine ⟨?_,?_,?_⟩ <;> ugrow [e,n]
  have p := h.point x hx (not_not.mp (dx ∘ ev_not.mpr))
  have hr : Ev (0 < r x) := p.frame.r_pos s
  have je : Ev (‖(grad u x, u x / r x)‖ = ‖jet r u x‖) :=
    .of_forall (by intro; rw [div_eq_inv_mul]; rfl)
  have q : ‖grad u x‖ ≲ ‖jet r u x‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (jet r u x)))
  have z : u x / r x ≲ ‖jet r u x‖ := by
    have e : Ev (|(r x)⁻¹ * u x| ≤ ‖jet r u x‖) :=
      .of_forall (norm_snd_le (jet r u x))
    ugrow [e]
  constructor
  · obtain ⟨_,_,n⟩ := p.good
    exact p.frame.field_le (limited_of_near n) q
      (show u x ≲ r x * ‖jet r u x‖ by ugrow [z,hr])
  let g : Hy ℝ :=
    r x ^ (-(exponent s)) * Frame.B0 f s x (grad u x) (u x / r x)
  obtain ⟨pos,j⟩ := p.frame.coercive s (grad u x) (u x / r x)
  have gp : Ev (0 ≤ g) :=
    filter_all _ => mul_nonneg (Real.rpow_nonneg (¡hr).le _) ¡pos
  have low : (wt (d s) r x * ‖jet r u x‖)^2 ≲ g := by
    unfold wt g
    have w : r x ^ (-(exponent s)) ≐ (r x)⁻¹ := p.frame.weight s
    ugrow [j,w,je,hr,d_pos s]
  have e : Div J x - g ≲ spent A u r ℓ x := by
    apply p.frame.error (p.cd.mono fun c => c.differentiableAt (by decide))
      (h.energy.cd hx) p.symm p.one p.lip p.err p.drift q z <;> unfold cost <;> ugrow []
  have n : Ev (0 ≤ (Div J x)⁻ ∧ (Div J x)⁻ ≤ |Div J x - g|) := by
    filter_upwards [gp] with i gp
    rw [negPart_def]
    exact ⟨le_max_right .., max_le ((neg_le_neg (sub_le_self _ gp)).trans
      (neg_le_abs _)) (abs_nonneg _)⟩
  constructor <;> ugrow [n,e,low]

theorem scalar (h : Patch s f a b A u ℓ) {M : Hy ℝ}
    (ha : slice (jet r u) a ≲g[L2 volume] M)
    (hb : slice (jet r u) b ≲g[L2 volume] M)
    (hw : spent A u r ℓ ≲g[L1 (bulkμ a b)] M^2) :
    (fun x => wt (d s) r x • jet r u x) ≲g[L2 (bulkμ a b)] M := by
  have flux' (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) (g : slice (jet r u) t ≲g[L2 volume] M) :
      (∫ y, flux J t y) ≲[Budget.base] M^2 :=
    (g.lsq.ldom (g := flux J t) fun y => by
      have e : Ev (‖flux J t y‖ ≤ ‖J (tx t y)‖) :=
        .of_forall (norm_le_pi_norm (J (tx t y)) 0)
      have hx : Ev (tx t y ∈ slab4 (Icc a b)) := by simpa
      simp only [slice, Real.norm_of_nonneg (sq_nonneg _)]
      ugrow [(h.current hx).1,e]).lintegral_real
  have neg : (fun x => (Div J x)⁻) ≲g[L1 (bulkμ a b)] M^2 :=
    hw.ldomSet (bulk_meas ..) fun x hx => by
      simp only [Real.norm_eq_abs]; ugrow [(h.current hx).2.1]
  have e : Ev ((∫ x, Div J x ∂bulkμ a b) = (∫ y, flux J b y) - ∫ y, flux J a y) :=
    filter_all _ => (¡h.field).integral ¡h.le
  have hd : Div J ≲g[L1 (bulkμ a b)] M^2 := by
    refine .lof_neg (filter_all _ => (¡h.field).div.integrable) ?_ neg
    ugrow [e, flux' a (by simpa using h.le) ha, flux' b (by simpa using h.le) hb]
  refine .lof_sq ((hd.lnorm.ladd hw.lnorm).ldomSet (bulk_meas ..) ?_)
  intro x hx
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [(h.current hx).2.2]

end Scalar

variable {u : Hy (X4 → E)}

theorem projection (h : Patch s f a b A u ℓ) (L : E →L[ℝ] ℝ) :
    Patch s f a b A (L ∘ u) ℓ := by
  refine ⟨h.le, h.test.mono fun t => t.comp L, fun x hx d => h.point x hx ?_⟩
  filter_upwards [d] with i d
  refine closure_mono ?_ d
  exact fun y hy e => hy (by simp [e])

theorem jet_comp {u : X4 → E} (L : E →L[ℝ] ℝ) (R : X4 → ℝ) {x}
    (hu : DifferentiableAt ℝ u x) :
    jet R (L ∘ u) x = (fun i => L ((jet R u x).1 i), L (jet R u x).2) :=
  Prod.ext (grad_clm L hu) (map_smul L _ _).symm

theorem wave_comp {u : X4 → E} (L : E →L[ℝ] ℝ) (m : M4) {x}
    (hu : ContDiffAt ℝ 2 u x) :
    wavePrincipal m (L ∘ u) x = L (wavePrincipal m u x) := by
  change boxJet m (hess (L ∘ u) x) = L (boxJet m (hess u x))
  rw [hess_clm L hu]
  simp only [boxJet, map_sum, map_smul]

theorem jet_bound (h : Patch s f a b A u ℓ) (L : E →L[ℝ] ℝ)
    {x : Hy X4} (hx : Ev (x ∈ slab4 (Icc a b))) :
    ‖jet r (L ∘ u) x‖ ≲ ‖jet r u x‖ := by
  let T : ((Fin 4 → E) × E) →L[ℝ] X4 × ℝ :=
    (ContinuousLinearMap.pi fun i => L.comp (.proj i)).prodMap L
  have e : Ev (‖jet r (L ∘ u) x‖ = ‖T (jet r u x)‖) :=
    (h.energy.cd hx).mono fun c => congrArg _ (jet_comp L _ (c.differentiableAt (by decide)))
  vgrow [e]

theorem spent_bound (h : Patch s f a b A u ℓ) (L : E →L[ℝ] ℝ)
    {x : Hy X4} (hx : Ev (x ∈ slab4 (Icc a b))) :
    spent A (L ∘ u) r ℓ x ≲ spent A u r ℓ x := by
  have e : Ev (‖wavePrincipal (A x) (L ∘ u) x‖ = ‖L (wavePrincipal (A x) u x)‖) :=
    (h.energy.cd hx).mono fun c => congrArg _ (wave_comp L _ c)
  unfold spent cost
  vgrow [h.jet_bound L hx,e]

variable [FiniteDimensional ℝ E]

theorem estimate (h : Patch s f a b A u ℓ) {M : Hy ℝ}
    (ha : slice (jet r u) a ≲g[L2 volume] M)
    (hb : slice (jet r u) b ≲g[L2 volume] M)
    (hw : spent A u r ℓ ≲g[L1 (bulkμ a b)] M^2) :
    (fun x => wt (d s) r x • jet r u x) ≲g[L2 (bulkμ a b)] M := by
  have g (L : E →L[ℝ] ℝ) :
      (fun x => (fun i => L ((wt (d s) r x • jet r u x).1 i),
        L (wt (d s) r x • jet r u x).2)) ≲g[L2 (bulkμ a b)] M := by
    have t := (h.projection L).scalar
      (ha.ldom fun y => Budget.base.of_bound (h.jet_bound L (x := tx a y) (by simpa using h.le)))
      (hb.ldom fun y => Budget.base.of_bound (h.jet_bound L (x := tx b y) (by simpa using h.le)))
      (hw.ldomSet (bulk_meas ..) fun x hx => by
        simp only [Real.norm_eq_abs]; ugrow [h.spent_bound L hx])
    apply t.lcongr
    filter_upwards [h.test,bulk_ae a b] with i h ae
    filter_upwards [ae] with x hx
    simp [jet_comp L _ ((h.cd x hx).differentiableAt (by decide))]
    rfl
  apply GBound.lprodMk
  · apply GBound.lpi
    intro i
    apply GBound.lof_clm
    intro L
    apply (g L).lle
    exact .of_forall fun x => (norm_le_pi_norm (fun j => L ((wt (d s) r x • jet r u x).1 j)) i).trans
      (le_max_left _ _)
  · apply GBound.lof_clm
    intro L
    exact (g L).lle (.of_forall fun _ => le_max_right _ _)

theorem slice_hardy (hu : Ev (TestField 2 a b u)) {t M k : Hy ℝ}
    (ht : Ev (t ∈ Icc a b)) (hk : Ev (0 < k)) (z : Hy (V 3))
    (g : slice (j1 u) t ≲g[L2 volume] M) :
    (fun y => (k + ‖y-z‖)⁻¹ • u (tx t y)) ≲g[L2 volume] M := by
  apply hardy (u := slice u t) z hk
    (filter_all _ => ((¡hu).slice_cd ¡ht).of_le (by decide))
    (filter_all _ => compact_tx (¡hu).compact t)
  apply GBound.lpi
  intro j
  apply g.lle
  filter_upwards [hu,ht] with i h ht y
  have e : grad (slice u t) y j = grad u (tx t y) j.succ :=
    pd_tx_right ((h.cd _ (by simpa)).differentiableAt (by decide)) j
  rw [e]
  exact (norm_le_pi_norm _ _).trans (le_max_right ..)

theorem r_slice {t : Hy ℝ} {y : Hy (V 3)} (g : Frame.NearGood f (tx t y)) :
    r (tx t y) ≐ s.K⁻¹ + ‖y - f.z t‖ := by
  simpa [Frame.X, Frame.line, ← tx_sub, norm_tx, add_comm] using g.r_eq s

theorem slice_estimate (h : Patch s f a b A u ℓ) {t M : Hy ℝ}
    (ht : Ev (t ∈ Icc a b))
    (g : slice (j1 u) t ≲g[L2 volume] M) :
    slice (jet r u) t ≲g[L2 volume] M := by
  apply GBound.lprodMk
  · exact g.lle (.of_forall fun _ => le_max_right ..)
  · apply (slice_hardy h.test ht (s.K_pos.mono fun h => inv_pos.mpr h) (f.z t) g).ldom
    intro y
    simp only [slice, jet, norm_smul, Real.norm_eq_abs]
    by_cases d : Ev (tx t y ∈ tsupport u)
    · ugrow [r_slice (s := s) (h.point _ (by simpa) d).frame]
    · have z : Ev (‖u (tx t y)‖ = 0) := (ev_not.mpr d).mono fun d =>
        norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport d)
      ugrow [z]

omit [FiniteDimensional ℝ E] in
theorem test_jet (h : Patch s f a b A u ℓ) : Ev (TestField 1 a b (jet r u)) := by
  have e : Ev (∀ x ∈ slab4 (Icc a b), x ∈ tsupport u → f.Good (x 0)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun dx => (h.point x hx dx).frame.ev
  filter_upwards [h.test,e,s.K_pos] with i t g k
  apply t.on_support (fun _ => jet_vanish)
  intro x hx dx
  have j := j1_cd (t.cd x hx) (show (1 : ℕ∞ω)+1 ≤ 2 from le_rfl)
  have p := inv_pos.mpr k
  have rr := ((g x hx dx).r_cd p).inv ((g x hx dx).rpos p).ne'
  exact j.snd.prodMk (rr.smul j.fst)

theorem bulk (h : Patch s f a b A u ℓ) {M : Hy ℝ}
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 volume] M) :
    jet r u ≲g[L2 (bulkμ a b)] (√(b-a) * M) :=
  bulk_spread h.le (filter_all _ => (¡h.test_jet).integrable.1)
    fun t ht => h.slice_estimate ht (g t ht)

local notation "μ" => bulkμ a b
local notation "J" => jet r u
local notation "w" => wt (d s) r
local notation "W" => (fun x => w x • J x)

omit [FiniteDimensional ℝ E] in
theorem weighted_mem (h : Patch s f a b A u ℓ) {N : Hy ℝ} (g : J ≲g[L2 μ] N) :
    Ev ((L2 μ).mem W) := by
  refine (g.lscaleOn (s := √(d s * s.K)) (fun x => x ∈ slab4 (Icc a b)) (bulk_ae ..) ?_).mem
  intro x hx
  simp only [norm_smul, Real.norm_eq_abs,wt]
  by_cases dx : Ev (x ∈ tsupport u)
  · ugrow [(h.point x hx dx).frame.k_le s,s.K_pos,d_pos s]
  · have z : Ev (‖J x‖ = 0) := (ev_not.mpr dx).mono fun d => norm_eq_zero.mpr (jet_vanish d)
    ugrow [z]

omit [FiniteDimensional ℝ E] in
theorem charge_est (h : Patch s f a b A u ℓ) (x : Hy X4)
    (hx : Ev (x ∈ slab4 (Icc a b))) :
    charge A u x ≲ spent A u r ℓ x := by
  by_cases dx : Ev (x ∈ tsupport u)
  · have p := h.point x hx dx
    have e : ‖j1 u x‖ ≲ ‖J x‖ := by
      unfold j1 jet
      vgrow [p.frame.r_pos s,p.frame.r_limited s]
    unfold charge spent cost
    ugrow [e,p.one,p.lip]
  · have z : Ev (‖j1 u x‖ = 0) :=
      (ev_not.mpr dx).mono fun d => norm_eq_zero.mpr (j1_vanish d)
    unfold charge
    ugrow [z]

variable {F G : Hy (X4 → ℝ)} {M T Z ε : Hy ℝ}

omit [FiniteDimensional ℝ E] in
theorem work
    (length : b - a ≲ 1)
    (jet_bulk : J ≲g[L2 μ] (√(b-a) * M))
    (weighted : W ≲g[L2 μ] Z)
    (hf : F ≲g[L2 μ] M) (hg : G ≲g[L2 μ] T)
    (hc : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
      cost A u r ℓ x ≲ ‖J x‖ + |F x| + |w x| * (|ε| * ‖W x‖ + |G x|)) :
    spent A u r ℓ ≲g[L1 μ] (√(b-a) * M^2 + |Z| * (|ε| * |Z| + |T|)) := by
  have h₁ : (fun x => ‖J x‖ + ‖F x‖) ≲g[L2 μ] M :=
    (jet_bulk.lnorm.trans (by ugrow [length])).ladd hf.lnorm
  have hz : (fun x => |ε| * ‖W x‖) ≲g[L2 μ] (|ε| * Z) :=
    weighted.lscale fun x => by simp only [Real.norm_eq_abs]; ugrow []
  have h₂ : (fun x => |ε| * ‖W x‖ + ‖G x‖) ≲g[L2 μ] (|ε| * |Z| + |T|) :=
    (hz.trans (by ugrow [])).ladd (hg.lnorm.trans (by ugrow []))
  refine (((jet_bulk.lprod h₁).trans (by ugrow [])).ladd
    ((weighted.lprod h₂).trans (by ugrow []))).ldomSet (bulk_meas ..) ?_
  intro x hx
  simp only [spent,Real.norm_eq_abs]
  by_cases d : Ev (x ∈ tsupport u)
  · have e : Ev (‖W x‖ = |w x| * ‖J x‖) := .of_forall (norm_smul ..)
    ugrow [hc x hx d,e]
  · have z : Ev (‖J x‖ = 0) := (ev_not.mpr d).mono fun d => norm_eq_zero.mpr (jet_vanish d)
    ugrow [z]

/-- Absorb the borderline errors using the weighted gain itself. -/
theorem gain
    (h : Patch s f a b A u ℓ)
    (length : b - a ≲ 1)
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 volume] M)
    (hf : F ≲g[L2 μ] M) (hg : G ≲g[L2 μ] M)
    (small : ε ≺ 1)
    (hc : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
      cost A u r ℓ x ≲ ‖J x‖ + |F x| + |w x| * (|ε| * ‖W x‖ + |G x|)) :
    W ≲g[L2 μ] M := by
  let Z : Hy ℝ := (L2 μ).norm W
  have wz : W ≲g[L2 μ] Z :=
    L_ev.iff.mpr ⟨h.weighted_mem (h.bulk g), .refl _⟩
  let R : Hy ℝ := |M| + √(√(b-a) * M^2 + |Z| * (|ε| * |Z| + |M|))
  have endpoint (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) : slice J t ≲g[L2 volume] R :=
    (h.slice_estimate ht (g t ht)).trans (by unfold R; ugrow [])
  have wr : W ≲g[L2 μ] R := h.estimate
    (endpoint a (by simpa using h.le)) (endpoint b (by simpa using h.le))
    ((work length (h.bulk g) wz hf hg hc).trans (by unfold R; ugrow []))
  have zr : Z ≲[Budget.base] R := L_ev.norm wr
  exact wz.trans (by unfold R at zr; ugrow [zr, length, small])

theorem leakage
    (h : Patch s f a b A u ℓ)
    (short : b - a ≺ 1)
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 volume] M)
    (hf : F ≲g[L2 μ] M) (hg : G ≺₀g[L2 μ] M)
    (small : ε ≺ 1)
    (hc : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
      cost A u r ℓ x ≲ ‖J x‖ + |F x| + |w x| * (|ε| * ‖W x‖ + |G x|)) :
    charge A u ≺₀g[L1 μ] M^2 := by
  have length : b-a ≲ 1 := by ugrow [short]
  have wg := h.gain length g hf hg.bound small hc
  obtain ⟨T,gt,tm⟩ := hg
  have ws : spent A u r ℓ ≺₀g[L1 μ] M^2 :=
    (work length (h.bulk g) wg hf (.of_ball gt) hc).trans_rel (by ugrow [short,small,tm])
  exact ws.ldomSet (bulk_meas ..) fun x hx => by
    simp only [Real.norm_eq_abs]; ugrow [h.charge_est x hx]

end Patch
end Mor

namespace EnergyField

variable {a b : Hy ℝ} {A : Hy (X4 → M4)} {u : Hy (X4 → E)}
    {F : Hy (X4 → ℝ)} {M : Hy ℝ}

theorem regular
    (h : EnergyField a b A u)
    (short : b - a ≺ 1)
    (g : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 volume] M)
    (hf : F ≲g[L2 (bulkμ a b)] M)
    (hc : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ tsupport u) →
      ‖grad A x‖ ≲ 1 ∧ ‖wavePrincipal (A x) u x‖ ≲ ‖j1 u x‖ + |F x|) :
    charge A u ≺₀g[L1 (bulkμ a b)] M^2 := by
  have small : j1 u ≺₀g[L2 (bulkμ a b)] M :=
    (bulk_spread h.le (filter_all _ => (¡h.test).jet.integrable.1) g).trans_rel (by ugrow [short])
  simp only [sq]
  apply (small.lprod (small.bound.lnorm.ladd hf.lnorm)).ldomSet (bulk_meas ..)
  intro x hx
  simp only [Real.norm_eq_abs,charge]
  by_cases d : Ev (x ∈ tsupport u)
  · ugrow [hc x hx d]
  · have z : Ev (‖j1 u x‖ = 0) := (ev_not.mpr d).mono fun d => norm_eq_zero.mpr (j1_vanish d)
    ugrow [z]

end EnergyField

/-! ## Worst slice for homogeneous estimates -/

def HasSliceBound (a b : ℝ) (μ : Measure (V 3)) (u : X4 → E) : Prop :=
  ∃ C, ∀ t ∈ Icc a b, L2 μ (slice u t) C

omit [NormedSpace ℝ E] in
theorem HasSliceBound.compact {a b : ℝ} {μ : Measure (V 3)} {u : X4 → E}
    (c : ∀ x ∈ slab4 (Icc a b), ContinuousAt u x)
    {K : Set (V 3)} (k : IsCompact K) (m : μ K ≠ ⊤)
    (z : ∀ t ∈ Icc a b, ∀ᵐ y ∂μ, y ∉ K → slice u t y = 0) :
    HasSliceBound a b μ u := by
  obtain ⟨C,hC⟩ := (isCompact_txProd isCompact_Icc k).exists_bound_of_continuousOn
    (fun _ hx => (c _ hx.1).continuousWithinAt)
  let f := K.indicator (fun _ => C^2)
  have i : Integrable f μ :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const m)
  exact ⟨_, fun t ht =>
    ⟨Real.sqrt_nonneg (∫ y, f y ∂μ), f, i, by
      filter_upwards [z t ht] with y e
      simp only [OneTwo.pow_two,f]
      by_cases d : y ∈ K
      · rw [indicator_of_mem d]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hC (tx t y) ⟨by simpa,by simpa⟩) _
      · simp [d,e d], (Real.sq_sqrt (integral_nonneg fun _ =>
        indicator_nonneg (fun _ _ => sq_nonneg C) _)).ge⟩⟩

theorem TestField.slice_bound {a b : ℝ} {u : X4 → E} {n} (h : TestField n a b u) :
    HasSliceBound a b volume u := by
  have k : IsCompact (sp '' tsupport u) := h.compact.image continuous_sp
  apply HasSliceBound.compact (fun _ hx => (h.cd _ hx).continuousAt) k k.measure_lt_top.ne
  intro t _
  exact .of_forall fun y hy =>
    show u (tx t y) = 0 from image_eq_zero_of_notMem_tsupport (fun d => hy ⟨_,d,sp_tx t y⟩)

theorem HasSliceBound.peak {a b : ℝ} {μ : Measure (V 3)} {u : X4 → E}
    (g : HasSliceBound a b μ u) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ x ∈ Icc a b,
      L2 μ (slice u x) (2 * (L2 μ).norm (slice u t)) := by
  obtain ⟨C,h⟩ := g
  let n t := (L2 μ).norm (slice u t)
  let A := n '' Icc a b
  have e : A.Nonempty := (nonempty_Icc.mpr hab).image _
  have bd : BddAbove A := ⟨C, by
    rintro _ ⟨t,ht,rfl⟩
    exact L_valid.norm_le (h t ht)⟩
  suffices g : ∃ t ∈ Icc a b, sSup A ≤ 2 * n t by
    obtain ⟨t,ht,d⟩ := g
    exact ⟨t, ht, fun x hx => L_valid.ball_iff.mpr
      ⟨⟨_,h x hx⟩,(le_csSup bd ⟨_,hx,rfl⟩).trans d⟩⟩
  rcases le_or_gt (sSup A) 0 with l|p
  · exact ⟨a,left_mem_Icc.mpr hab, l.trans (mul_nonneg (by norm_num) (L_valid.norm_nonneg _))⟩
  · obtain ⟨_,⟨t,ht,rfl⟩,d⟩ := exists_lt_of_lt_csSup e (half_lt_self p)
    exact ⟨t,ht,by linarith⟩

theorem slice_control {a b L : Hy ℝ} {μ : Hy (Measure (V 3))} {u : Hy (X4 → E)}
    (hab : Ev (a ≤ b)) (g : Ev (HasSliceBound a b μ u))
    (tiny : ∀ M : Hy ℝ, L ≺ M →
      (∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice u t ≲g[L2 μ] M) →
      ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice u t ≺₀g[L2 μ] M) :
    ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice u t ≲g[L2 μ] L := by
  have e : Ev (∃ t ∈ Icc a b, ∀ x ∈ Icc a b,
      L2 μ (slice u x) (2 * (L2 μ).norm (slice u t))) :=
    filter_all _ => (¡g).peak ¡hab
  obtain ⟨t,k⟩ := ev_exists.mp e
  obtain ⟨ht,h⟩ := ev_and.mp k
  let M : Hy ℝ := (L2 μ).norm (slice u t)
  have bd : ∀ y : Hy ℝ, Ev (y ∈ Icc a b) → slice u y ≲g[L2 μ] M :=
    fun _ hy => ⟨2*M,filter_all _ => (¡h) _ ¡hy, by ugrow []⟩
  by_cases p : L ≺ M
  · have z : M ≺₀[Budget.base] M := L_ev.norm (tiny M p bd t ht)
    exfalso
    ugrow [z,p]
  · exact fun _ hy => (bd _ hy).trans (by ugrow [p])

namespace EnergyField

variable {a b t v M : Hy ℝ} {A : Hy (X4 → M4)} {u : Hy (X4 → E)}

theorem mono (h : EnergyField a b A u) (le : Ev (t ≤ v)) (sub : Ev (Icc t v ⊆ Icc a b)) :
    EnergyField t v A u where
  le := le
  test := filter_all _ =>
    ⟨fun _ hx => (¡h.test).cd _ ((¡sub) hx),(¡h.test).compact⟩
  atPoint x hx := h.atPoint x (filter_all _ => (¡sub) ¡hx)

theorem slices [FiniteDimensional ℝ E] [Gate.StressAPI] (h : EnergyField a b A u)
    (hw : charge A u ≺₀g[L1 (bulkμ a b)] M^2)
    (ht : Ev (t ∈ Icc a b)) (hv : Ev (v ∈ Icc a b)) :
    slice (j1 u) t ≺₀g[L2 volume] M ↔ slice (j1 u) v ≺₀g[L2 volume] M := by
  have e {w : Hy ℝ} (d : Ev (w ∈ Icc a b)) :
      slice (j1 u) a ≺₀g[L2 volume] M ↔ slice (j1 u) w ≺₀g[L2 volume] M :=
    let sub : Ev (Icc a w ⊆ Icc a b) := d.mono fun k => Icc_subset_Icc_right k.2
    (h.mono (d.mono fun k => k.1) sub).endpoints
      (hw.lsubset (sub.mono fun s _ hx => s hx))
  exact (e ht).symm.trans (e hv)

end EnergyField
end Stab.Laser.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
