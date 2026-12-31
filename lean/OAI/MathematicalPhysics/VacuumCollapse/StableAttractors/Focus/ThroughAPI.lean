module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BlendAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Series and plots

`Through` matches a plot through a tick with a harmonic expansion. It's
compatible with polynomial operations. `PlotBridge` for fields is also
compatible with differentiation. We also treat actual plot evaluations
of finite series, and the compatibility with interpolation schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Topology

local notation "P" => (ℝ × ℝ)

namespace Tone

@[fun_prop] theorem cis_c (i : Tone) {k : WithTop ℕ∞} : ContDiff ℝ k i.cis :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem cis_deriv (i : Tone) (θ : ℝ) :
    HasDerivAt i.cis (i.cis θ * (Complex.I * i.k)) θ := by
  simpa using! ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * i.k)).cexp

theorem cis_pi (i : Tone) : i.cis Real.pi = (-1)^i.n := by
  rw [cis, k, n]
  push_cast
  rw [show Complex.I * ((i.p : ℂ) - i.m) * Real.pi =
    i.p * (Real.pi * Complex.I) + i.m * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I, pow_add]
  simp

end Tone

namespace Rows

theorem evalC_flip {R : Type*} [AddCommMonoid R] [SMul ℂ R]
    (f : Rows R) (e : P) (θ : ℝ) :
    evalC (-e.1, e.2) θ f = evalC e (θ + Real.pi) f := by
  unfold evalC
  refine finsum_congr fun i => ?_
  rw [Tone.cis_add, Tone.cis_pi]
  congr 1
  simp only [Tick.mono, Tone.tick_n]
  rw [neg_pow e.1]; push_cast
  ring

variable {f : Rows ℂ}

theorem evalC_c (hf : Finite f) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : P × ℝ => evalC p.1 p.2 f) := by
  obtain ⟨n, hn⟩ := hf.degreeLE
  simp only [evalC_through _ _ hn, smul_eq_mul]
  exact ContDiff.sum fun i _ =>
    ((Complex.ofRealCLM.contDiff.comp (i.tick.mono_c.comp contDiff_fst)).mul
      (i.cis_c.comp contDiff_snd)).mul contDiff_const

theorem evalC_deriv (hf : Finite f) (e : P) (θ : ℝ) :
    HasDerivAt (fun u => evalC e u f) (evalC e θ (angDer f)) θ := by
  obtain ⟨n, hn⟩ := hf.degreeLE
  have hd : DegreeLE (angDer f) n := fun i hi => by rw [coef_angDer, hn i hi, smul_zero]
  simp only [evalC_through _ _ hn, evalC_through _ _ hd, smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [coef_angDer, smul_eq_mul, ← mul_assoc, mul_assoc _ (i.cis _)]
  exact ((i.cis_deriv θ).const_mul _).mul_const _

theorem harmonic_deriv (t : Tick) (f : Rows ℂ) (θ : ℝ) :
    HasDerivAt (fun u => harmonic t u f) (harmonic t θ (angDer f)) θ := by
  simp only [harmonic, smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [coef_angDer, smul_eq_mul, ← mul_assoc]
  exact (i.cis_deriv θ).mul_const _

theorem plotCoeff_evalC (hf : Finite f) (t : Tick) (θ : ℝ) :
    plotCoeff t (fun e => evalC e θ f) = harmonic t θ f := by
  obtain ⟨n, hn⟩ := hf.degreeLE
  have ht : t ≤ Tick.mk (max n t.n) true := ⟨le_max_right .., le_top⟩
  simp only [evalC_degree _ _ (hn.mono (le_max_left n t.n)),
    Complex.coe_smul]
  rw [plotCoeff_sum _ (fun u _ => u.mono_c.contDiffAt.smul contDiffAt_const)]
  simp only [plotCoeff_mono_const]
  simp [ht]

end Rows
open Rows

/-! ### Through a tick -/

namespace Through

variable {f g : Rows ℂ} {a b : ℝ → P → ℝ} {z : Tick}

theorem const (r : ℝ) : Through z (C (r : ℂ)) (fun _ _ => r) := by
  refine ⟨fun _ => CAt.const _, fun t _ θ => ?_⟩
  by_cases h : t = 0 <;> simp [plotCoeff_const, h]

theorem add (hf : Through z f a) (hg : Through z g b) :
    Through z (f+g) (fun θ e => a θ e + b θ e) := by
  refine ⟨fun θ => (hf.reg θ).add (hg.reg θ), fun t ht θ => ?_⟩
  rw [plotCoeff_add _ (hf.reg _) (hg.reg _), Complex.ofReal_add, hf.eq _ ht, hg.eq _ ht,
    harmonic_add]

theorem neg (hf : Through z f a) : Through z (-f) (fun θ e => -a θ e) := by
  refine ⟨fun θ => (hf.reg θ).neg, fun t ht θ => ?_⟩
  rw [plotCoeff_neg, Complex.ofReal_neg, hf.eq _ ht, harmonic_neg]

theorem mul (hf : Through z f a) (hg : Through z g b) :
    Through z (f*g) (fun θ e => a θ e * b θ e) := by
  refine ⟨fun θ => (hf.reg θ).mul (hg.reg θ), fun t ht θ => ?_⟩
  rw [plotCoeff_mul _ (hf.reg _) (hg.reg _), Complex.ofReal_sum, harmonic_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Tick.mem_splits.mp hp
  rw [Complex.ofReal_mul, hf.eq _ (h.le_left.trans ht), hg.eq _ (h.le_right.trans ht)]

theorem zero : Through z 0 (fun _ _ => 0) := by simpa using (const (z := z) 0)

theorem rat (r : ℚ) : Through z (algebraMap ℚ _ r) (fun _ _ => algebraMap ℚ ℝ r) := by
  have h : algebraMap ℚ ℂ r = (algebraMap ℚ ℝ r : ℝ) := by simp
  change Through z (C (algebraMap ℚ ℂ r)) _
  rw [h]
  exact const _

def poly (z : Tick) : ER.PolyRel Unit (Rows ℂ) (ℝ → P → ℝ) where
  rel _ u := Through z (u ())
  zero _ := Through.zero
  rat := Through.rat
  add := Through.add
  mul := Through.mul

def via {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R →+* Rows ℂ) (z : Tick) : ER.PolyRel Unit R (ℝ → P → ℝ) where
  rel _ u := Through z (F (u ()))
  zero := by intro _; rw [map_zero]; exact Through.zero
  rat r := by rw [RingHom.map_rat_algebraMap]; exact Through.rat r
  add hf hg := by rw [map_add]; exact hf.add hg
  mul hf hg := by rw [map_mul]; exact hf.mul hg

def sheetPoly (z : Tick) (x : X 4) : ER.PolyRel Unit Sheet (ℝ → P → ℝ) :=
  via (atPtHom x) z

theorem period : Through z period (fun _ e => e.1^4) := by
  let i : Tone := ⟨2, 2, false⟩
  have he : (fun e : P => e.1^4) = i.tick.mono := by
    ext; simp [i, Tick.mono, Tone.n]
  refine ⟨fun _ => by rw [he]; exact i.tick.mono_c.contDiffAt, ?_⟩
  intro t _ θ
  change _ = harmonic _ _ (oneAt i _)
  rw [harmonic_oneAt, he, plotCoeff_mono]
  have : i.k = 0 := rfl
  by_cases h : t = i.tick
  · simp [h, Tone.cis, this]
  · simp [h, Ne.symm h]

theorem mono (hf : Through z f a) {t : Tick} (ht : t ≤ z) : Through t f a :=
  ⟨hf.reg, fun _ hx => hf.eq _ (hx.trans ht)⟩

theorem congr_row (hf : Through z f a) (e : EqThrough z f g) : Through z g a := by
  refine ⟨hf.reg, fun t ht θ => (hf.eq t ht θ).trans ?_⟩
  exact harmonic_congr _ _ (fun _ hi => e _ (hi.le.trans ht))

theorem congr_plot (hf : Through z f a) (e : ∀ θ, b θ =ᶠ[𝓝 0] a θ) :
    Through z f b :=
  ⟨fun θ => (hf.reg θ).congr (e θ),
   fun _ ht θ => by rw [plotCoeff_congr _ (e θ), hf.eq _ ht]⟩

theorem eq_iff (hf : Through z f a) (hg : Through z g b) :
    EqThrough z f g ↔ ∀ t ≤ z, ∀ θ, plotCoeff t (a θ) = plotCoeff t (b θ) := by
  constructor
  · intro e t ht θ
    exact Complex.ofReal_injective (((hf.congr_row e).eq _ ht θ).trans (hg.eq _ ht θ).symm)
  · intro e i hi
    refine harmonic_inj fun θ => ?_
    rw [← hf.eq _ hi, ← hg.eq _ hi, e _ hi]

theorem zero_iff (hf : Through z f a) :
    EqThrough z f 0 ↔ ∀ t ≤ z, ∀ θ, plotCoeff t (a θ) = 0 := by
  simpa using hf.eq_iff Through.zero

end Through

/-! ### Field plots and differentiation -/

local notation "Base" => (X 4 × ℝ)

def plotModes (u : Sheet) (t : Tick) (y : Base) : ℂ :=
  harmonic t y.2 (atPt y.1 u)

/-- Field expansion at spacetime point x: Taylor coefficients of a smooth
plot germ match the modes as germs in space and angle, through the given tick.
This local form allows iteration for derivatives without assuming a common
open set of smoothness in any variable. -/
structure PlotBridge (z : Tick) (x : X 4) (u : Sheet) (f : P → Base → ℝ) : Prop where
  reg (θ : ℝ) : CAt ⊤ (fun p => f p.2 p.1) ((x, θ), 0)
  tc (t) (_ : t ≤ z) (θ : ℝ) :
    (fun y => Complex.ofReal (plotCoeff t (fun e => f e y))) =ᶠ[𝓝 (x, θ)] plotModes u t

variable {z : Tick} {x : X 4}

namespace PlotBridge
variable {u v : Sheet} {f g : P → Base → ℝ}

theorem through (h : PlotBridge z x u f) :
    Through z (atPt x u) (fun θ e => f e (x, θ)) :=
  ⟨fun θ => (h.reg θ).comp 0 (contDiffAt_const.prodMk contDiffAt_id),
    fun t ht θ => (h.tc t ht θ).self_of_nhds⟩

theorem of_through
    (hf : ∀ θ, CAt ⊤ (Function.uncurry f) (0, x, θ))
    (h : ∀ᶠ y in 𝓝 x, Through z (atPt y u) (fun θ e => f e (y, θ))) :
    PlotBridge z x u f :=
  ⟨fun θ => (hf θ).comp ((x, θ), 0) (contDiffAt_snd.prodMk contDiffAt_fst),
    fun t ht _ => (continuousAt_fst.eventually h).mono fun y hy => hy.eq t ht y.2⟩

theorem modes_c (h : PlotBridge z x u f) (t : Tick) (ht : t ≤ z) (θ : ℝ) :
    CAt ⊤ (plotModes u t) (x, θ) :=
  (((h.reg θ).plotCoeff t).clm Complex.ofRealCLM).congr (h.tc t ht θ).symm

theorem coef_c (h : PlotBridge z x u f) (i : Tone) (hi : i.tick ≤ z) :
    CAt ⊤ (coef i u) x := by
  change CAt ⊤ (fun y => coef i (atPt y u)) x
  simp only [coef_eq_dft _ i (Nat.lt_succ_self _)]
  have h' (θ : ℝ) : CAt ⊤ (fun y => harmonic i.tick θ (atPt y u)) x := by
    change CAt ⊤ (fun y => plotModes u i.tick (y, θ)) x
    exact (h.modes_c i.tick hi θ).chain (x := x) (f := fun y => (y, θ))
      (contDiffAt_id.prodMk contDiffAt_const)
  exact contDiffAt_const.mul (ContDiffAt.sum fun _ _ => contDiffAt_const.mul (h' _))

theorem congr (h : PlotBridge z x u f)
    (e : ∀ θ, (fun p => g p.2 p.1) =ᶠ[𝓝 ((x, θ), 0)] fun p => f p.2 p.1) :
    PlotBridge z x u g := by
  refine ⟨fun θ => (h.reg θ).congr (e θ), fun t ht θ => ?_⟩
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (eventually_eventually_nhds.mpr (e θ)), h.tc t ht θ] with y hy hh
  exact (congrArg Complex.ofReal (plotCoeff_congr _ ((continuousAt_const.prodMk_nhds
    continuousAt_id).eventually hy))).trans hh

theorem step (h : PlotBridge z x u f) (d : Fin 4 ⊕ Unit)
    (hs : ∀ t ≤ z, ∀ θ, pd d (plotModes u t) =ᶠ[𝓝 (x, θ)] plotModes v t) :
    PlotBridge z x v (fun e => pd d (f e)) := by
  refine ⟨fun θ => ?_, fun t ht θ => ?_⟩
  · refine ((h.reg θ).pd (.inl d) le_top).congr ?_
    filter_upwards [near_diff (h.reg θ)] with p hp
    exact (pd_inl d hp).symm
  · have r : CAt ⊤ (Function.uncurry fun y e => f e y) ((x, θ), 0) := h.reg θ
    have H := r.plotCoeff t
    filter_upwards [plotCoeff_pd_germ t d r,
      near_diff H, eventually_eventually_nhds.mpr (h.tc t ht θ),
      hs t ht θ] with y hy hh he hs'
    refine (congrArg Complex.ofReal hy).trans ?_
    exact ((pd_clm d Complex.ofRealCLM hh).symm.trans (pd_congr d he)).trans hs'

theorem angle (h : PlotBridge z x u f) :
    PlotBridge z x (angDer u) (fun e => pd (.inr ()) (f e)) := by
  refine h.step _ fun t ht θ => ?_
  filter_upwards [near_diff (h.modes_c t ht θ)] with y hy
  rw [pd_inr _ hy, pd_real]
  exact (harmonic_deriv t (atPt y.1 u) y.2).deriv

theorem space (h : PlotBridge z x u f) (i : Fin 4) :
    PlotBridge z x (sdiff i u) (fun e => pd (.inl i) (f e)) := by
  refine h.step _ fun t ht θ => ?_
  have hd : ∀ᶠ y in 𝓝 x, ∀ j ∈ t.tones, DifferentiableAt ℝ (coef j u) y :=
    (eventually_all_finset _).mpr fun j hj =>
      near_diff (h.coef_c j ((Tick.mem_tones.mp hj).le.trans ht))
  filter_upwards [near_diff (h.modes_c t ht θ),
    continuousAt_fst.eventually hd] with y hy d
  rw [pd_inl _ hy]
  simp only [plotModes, harmonic, coef_atPt, smul_eq_mul, coef_sdiff]
  rw [pd_sum (f := fun j z => j.cis y.2 * coef j u z) i
    (fun j hj => (differentiableAt_const (j.cis y.2)).mul (d j hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  simpa using! pd_mul i (differentiableAt_const (j.cis y.2)) (d j hj)

theorem slice (h : PlotBridge z x u f) (i : Fin 4) :
    PlotBridge z x (sdiff i u) (fun e y => pd i (fun w => f e (w, y.2)) y.1) := by
  refine (h.space i).congr fun θ => ?_
  filter_upwards [near_diff (h.reg θ)] with p hp
  have d : DifferentiableAt ℝ (f p.2) p.1 :=
    hp.comp (f := fun y => (y, p.2)) p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  exact (pd_inl i d).symm

end PlotBridge

/-! ### Real evaluation of sheets -/

theorem Rows.Reality.atPt {X : Type*} {f : Rows (X → ℂ)}
    (h : Reality f) (x : X) : Reality (atPt x f) :=
  fun i => congrFun (h i) x

namespace Sheet
variable {u : Sheet}

theorem eval_sum (s : Finset Tone) (h : ∀ i ∉ s, coef i u = 0)
    (e : P) (θ : ℝ) (x : X 4) :
    eval e θ u x = ∑ i ∈ s, i.tick.mono e * (i.cis θ * coef i u x).re := by
  rw [eval, evalC_sum _ _ s h, Finset.sum_apply, Complex.re_sum]
  simp [mul_assoc]

theorem eval_c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : Finite u) {e : E → P} {θ : E → ℝ} {x : E → X 4} {y : E} {k : ℕ∞}
    (he : CAt k e y) (ht : CAt k θ y)
    (hx : ∀ i : Tone, CAt k (fun v => coef i u (x v)) y) :
    CAt k (fun v => eval (e v) (θ v) u (x v)) y := by
  obtain ⟨n, hn⟩ := hu.degreeLE
  simp only [eval_sum (Tone.through n) (fun i h => hn i (by simpa using h))]
  exact ContDiffAt.sum fun i _ => (CAt.chain i.tick.mono_c.contDiffAt he).mul
    (CAt.clm ((CAt.chain i.cis_c.contDiffAt ht).mul (hx i)) Complex.reCLM)

theorem eval_plot_c (hu : Finite u) (θ : ℝ) (x : X 4) :
    CAt ⊤ (fun e => eval e θ u x) 0 :=
  eval_c hu contDiffAt_id (CAt.const _) (fun _ => CAt.const _)

theorem eval_origin (hu : Finite u) (θ : ℝ) (x : X 4) :
    eval 0 θ u x = (coef 0 u x).re := by
  rw [eval, evalC_origin θ hu]

theorem eval_flip (u : Sheet) (e : P) (θ : ℝ) (x : X 4) :
    eval (-e.1, e.2) θ u x = eval e (θ + Real.pi) u x := by
  rw [eval, evalC_flip, eval]

theorem through_eval (hu : Finite u) (x : X 4)
    (hr : Reality (atPt x u)) (z : Tick) :
    Through z (atPt x u) (fun θ e => eval e θ u x) := by
  refine ⟨fun θ => eval_plot_c hu θ x, fun t _ θ => ?_⟩
  refine (plotCoeff_clm t Complex.ofRealCLM (eval_plot_c hu θ x)).symm.trans ?_
  change plotCoeff t (fun e => (eval e θ u x : ℂ)) = _
  simp only [ofReal_eval hu x hr]
  exact plotCoeff_evalC (hu.atPt x) t θ

theorem eval_deriv (hu : Finite u) (e : P) (θ : ℝ) (x : X 4) :
    HasDerivAt (fun t => eval e t u x) (eval e θ (angDer u) x) θ := by
  simp only [eval_eq hu, eval_eq hu.angDer]
  have h := evalC_deriv (hu.atPt x) e θ
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h

theorem eval_pd (hu : Finite u) (x : X 4)
    (hd : ∀ i, DifferentiableAt ℝ (coef i u) x)
    (s : Fin 4) (e : P) (θ : ℝ) :
    pd s (eval e θ u) x = eval e θ (sdiff s u) x := by
  obtain ⟨n, hn⟩ := hu.degreeLE
  have hn' : DegreeLE (sdiff s u) n := by
    intro i hi
    rw [coef_sdiff, hn i hi]
    exact funext fun _ => pd_const s (0 : ℂ)
  let L (i : Tone) : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.mul ℝ ℂ) (i.tick.mono e * i.cis θ))
  have ee {v : Sheet} (hv : DegreeLE v n) :
      eval e θ v = fun y => ∑ i ∈ Tone.through n, L i (coef i v y) := by
    funext y
    rw [eval, evalC_through _ _ hv, Finset.sum_apply, Complex.re_sum]
    rfl
  rw [ee hn, ee hn', pd_sum]
  · exact Finset.sum_congr rfl fun i _ => pd_clm s (L i) (hd i)
  · exact fun i _ => (L i).differentiableAt.comp x (hd i)

theorem mean_eval_angDer (hu : Finite u) (e : P) (x : X 4) :
    Cyc.mean (fun p : X 4 × ℝ => eval e p.2 (angDer u) p.1) x = 0 :=
  Cyc.mean_of_deriv (f := fun p : X 4 × ℝ => eval e p.2 u p.1)
    (fun t => eval_deriv hu e t x) (eval_periodic u e x)
    (continuous_iff_continuousAt.mpr fun t =>
      (eval_deriv hu.angDer e t x).continuousAt)

theorem mean_eval (hu : Finite u) (e : P) (x : X 4)
    (h : ∀ i : Tone, i.k = 0 → coef i u x = 0) :
    Cyc.mean (fun p : X 4 × ℝ => eval e p.2 u p.1) x = 0 := by
  let v : Sheet := ⟨fun i => (Complex.I * i.k)⁻¹ • coef i u⟩
  have hv : Finite v := hu.of_imp fun i hi => by simp [v, hi]
  have he : atPt x (angDer v) = atPt x u := by
    apply Rows.ext
    intro i
    by_cases hi : i.k = 0
    · simp [hi, h i hi]
    · have : Complex.I * i.k ≠ 0 := by simp [hi]
      simp only [v, coef_atPt, coef_angDer, coef_mk, smul_smul, mul_inv_cancel₀ this, one_smul]
  refine Eq.trans (Cyc.mean_congr ?_) (mean_eval_angDer hv e x)
  intro θ
  show eval e θ u x = eval e θ (angDer v) x
  rw [eval_eq hu, eval_eq hv.angDer, he]

end Sheet

/-! ### Interpolation: compatibility of row and plot definitions -/

namespace Blend
variable {ι : Type} [Fintype ι] {B : Blend ι} {z : Tick}
  {f : ι → Rows ℂ} {a : Rows ℂ}

private theorem scale {g : ι → ℂ} {b : ℂ} (h : B.Rel z g b) (r : ℂ) :
    B.Rel z (fun i => r • g i) (r • b) :=
  h.map (LinearMap.mul ℝ ℂ r)

theorem rowsTo_iff_harmonic :
    B.RowsTo z f a ↔ ∀ t ≤ z, ∀ θ : ℝ,
      B.Rel t (fun i => harmonic t θ (f i)) (harmonic t θ a) := by
  constructor
  · intro h t ht θ
    refine Rel.sum fun k hk => scale ?_ _
    rw [← Tick.mem_tones.mp hk]
    exact h _ ((Tick.mem_tones.mp hk).le.trans ht)
  · intro h k hk
    simp only [coef_eq_dft _ k (Nat.lt_succ_self _)]
    exact scale (Rel.sum fun _ _ => scale (h _ hk _) _) _

private theorem ofReal_iff {g : ι → ℝ} {b : ℝ} :
    B.Rel z (fun i => Complex.ofReal (g i)) (Complex.ofReal b) ↔ B.Rel z g b :=
  ⟨fun h => h.map Complex.reCLM.toLinearMap,
   fun h => h.map Complex.ofRealCLM.toLinearMap⟩

theorem rowsTo_iff_dials {g : ι → ℝ → P → ℝ} {b : ℝ → P → ℝ}
    (hf : ∀ i, Through z (f i) (g i)) (ha : Through z a b) :
    B.RowsTo z f a ↔ ∀ θ, B.Dials z (fun i => g i θ) (b θ) := by
  rw [rowsTo_iff_harmonic]
  have e (t) (ht : t ≤ z) (θ : ℝ) :
      B.Rel t (fun i => harmonic t θ (f i)) (harmonic t θ a) ↔
      B.Rel t (fun i => plotCoeff t (g i θ)) (plotCoeff t (b θ)) := by
    simp only [← (hf _).eq _ ht, ← ha.eq _ ht, ofReal_iff]
  exact ⟨fun h θ => ⟨fun i => (hf i).reg _, ha.reg _, fun t ht => (e t ht θ).mp (h t ht θ)⟩,
         fun h t ht θ => (e t ht θ).mpr ((h θ).rel t ht)⟩

theorem rowsTo_iff_atPt {X : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ι → Rows (X → E)} {a : Rows (X → E)} :
    B.RowsTo z f a ↔ ∀ x : X, B.RowsTo z (fun i => atPt x (f i)) (atPt x a) :=
  ⟨fun h x j hj => rel_pi.mp (h j hj) x, fun h j hj => rel_pi.mpr fun x => h x j hj⟩

end Blend

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
