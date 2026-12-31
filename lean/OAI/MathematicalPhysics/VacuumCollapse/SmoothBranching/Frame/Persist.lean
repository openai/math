module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Persistence of recurrent phases

The low-order part of the reading theorem. We use the implicit
equation for the phase, and the simplicity of the slow spectrum.
We also treat reading with a seed (including its safety property).
See V.F1.

For convenience in filter arguments, a few generalities are collected
first.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Anchored convergence

To avoid duplication of arguments for limits and approximands, we can
include the limit among the approximands too (as index `o`).
-/

structure Anchor (ι : Type) where
  l : Filter ι
  o : ι
  le : pure o ≤ l

namespace Anchor

variable (A : Anchor ι)

abbrev T (k : ℕ∞ω) (f : ι → E → F) (x : E) : Prop :=
  TendsCAt k A.l f (f A.o) x

lemma constant {X : Type} {b : Filter X} : Tendsto (fun _ => A.o) b A.l :=
  tendsto_const_pure.mono_right A.le

lemma at_limit {X : Type} {b : Filter X} {p : ι × X → Prop}
    (h : ∀ᶠ y in A.l ×ˢ b, p y) : ∀ᶠ y in b, p (A.o, y) :=
  (A.constant.prodMk tendsto_id).eventually h

lemma at_base {X : Type} [TopologicalSpace X] {x : X} {p : ι × X → Prop}
    (h : ∀ᶠ y in A.l ×ˢ 𝓝 x, p y) : p (A.o, x) :=
  (A.at_limit h).self_of_nhds

lemma congr {k : ℕ∞ω} {f g : ι → E → F} {x : E} (hf : A.T k f x)
    (h : ∀ᶠ z in A.l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2) :
    A.T k g x :=
  TendsCAt.congr hf h (A.at_limit h)

def augment (l : Filter ι) : Anchor (Option ι) where
  l := pure none ⊔ Filter.map some l
  o := none
  le := le_sup_left

section

variable {l : Filter ι} {X : Type} {b : Filter X}

lemma tendsto_some (l : Filter ι) : Tendsto some l (augment l).l :=
  le_sup_right

lemma restrict {p : Option ι × X → Prop} (h : ∀ᶠ z in (augment l).l ×ˢ b, p z) :
    ∀ᶠ z in l ×ˢ b, p (some z.1, z.2) :=
  (((tendsto_some _).comp tendsto_fst).prodMk tendsto_snd).eventually h

lemma ev {p : Option ι × X → Prop} (h : ∀ᶠ z in l ×ˢ b, p (some z.1, z.2))
    (h₀ : ∀ᶠ x in b, p (none, x)) :
    ∀ᶠ z in (augment l).l ×ˢ b, p z := by
  simp only [augment, Filter.sup_prod, eventually_sup]
  constructor
  · rw [pure_prod, eventually_map]; exact h₀
  · rw [← Filter.map_id (f := b), prod_map_map_eq, eventually_map]; exact h

lemma tends {Y : Type} {b' : Filter Y} {f : Option ι × X → Y}
    (h : Tendsto (fun z => f (some z.1, z.2)) (l ×ˢ b) b')
    (h₀ : Tendsto (fun x => f (none, x)) b b') :
    Tendsto f ((augment l).l ×ˢ b) b' :=
  tendsto_def.mpr fun _ hs =>
    ev (p := fun z => f z ∈ _) (h.eventually hs) (h₀.eventually hs)

lemma add_limit {k : ℕ∞ω} {f : Option ι → E → F} {x : E}
    (h : TendsCAt k l (fun i => f (some i)) (f none) x) :
    (augment l).T k f x where
  contDiffAt := h.contDiffAt
  eventually_contDiffAt hk hfin := ev (h.eventually_contDiffAt hk hfin)
    ((h.contDiffAt.of_le hk).eventually hfin)
  tendsto_jet n hn := tends (h.tendsto_jet n hn)
    (h.contDiffAt.continuousAt_iteratedFDeriv hn)

end

lemma exists_implicit [CompleteSpace E] [CompleteSpace F]
    {R : ι → E × F → G} {x : E} {y : F} {k : ℕ∞ω}
    (h : A.T k R (x, y)) (hk : 1 ≤ k)
    (h0 : R A.o (x, y) = 0)
    (hd : (fderiv ℝ (fun z => R A.o (x, z)) y).IsInvertible) :
    ∃ w, A.T k w x ∧ w A.o x = y ∧
      (∀ᶠ z in A.l ×ˢ 𝓝 x, R z.1 (z.2, w z.1 z.2) = 0) ∧
      (∀ᶠ z in A.l ×ˢ 𝓝 (x, y), R z.1 z.2 = 0 → z.2.2 = w z.1 z.2.1) := by
  obtain ⟨w, w₀, hw, hx, he, he₀, hu, -⟩ := TendsCAt.exists_implicit h hk h0 hd
  have ht : Tendsto w₀ (𝓝 x) (𝓝 y) := hx ▸ hw.contDiffAt.continuousAt
  have heq : w₀ =ᶠ[𝓝 x] w A.o := by
    filter_upwards [(tendsto_id.prodMk_nhds ht).eventually (A.at_limit hu), he₀] with v hv he
    exact hv he
  exact ⟨w, hw.congr (.of_forall (fun _ => rfl)) heq,
    heq.eq_of_nhds.symm.trans hx, he, hu⟩

end Anchor

/-! ## Distortion in residual coordinates -/

/-- On sections of converging maps, with invertible derivative along
the section at the limit. -/
lemma distortion {l : Filter ι} {R : ι → E × F → G}
    {R₀ : E × F → G} {x : E} {y : F}
    (h : TendsCAt 1 l R R₀ (x, y))
    (hd : (fderiv ℝ (fun z => R₀ (x, z)) y).IsInvertible)
    {σ : Type} {s : Filter σ} {i : σ → ι} (hi : Tendsto i s l)
    {a : σ → E} {b c : σ → F} (ha : Tendsto a s (𝓝 x))
    (hb : Tendsto b s (𝓝 y)) (hc : Tendsto c s (𝓝 y)) :
    ∃ C D : ℝ, ∀ᶠ t in s,
      dist (b t) (c t) ≤ C * dist (R (i t) (a t, b t)) (R (i t) (a t, c t)) ∧
      dist (R (i t) (a t, b t)) (R (i t) (a t, c t)) ≤ D * dist (b t) (c t) := by
  obtain ⟨L, hL⟩ := hd
  have hd' (v : F) : (fderiv ℝ R₀ (x, y)) (0, v) = L v :=
    (DFunLike.congr_fun (hL.trans (fderiv_slice2 h.contDiffAt.differentiableAt_one)) v).symm
  let C := ‖L.symm.toContinuousLinearMap‖ + 1
  have hp : 0 < C := by unfold C; positivity
  let ε := 1 / (2*C)
  obtain ⟨r, hr, hr'⟩ := h.approximatesLinear (by unfold ε; positivity : 0 < ε)
  refine ⟨2*C, ‖L.toContinuousLinearMap‖ + ε, ?_⟩
  have hball := Metric.closedBall_mem_nhds (x, y) hr
  filter_upwards [hi.eventually hr', (ha.prodMk_nhds hb).eventually hball,
    (ha.prodMk_nhds hc).eventually hball] with t ht hb hc
  have hest := ht _ hc _ hb
  rw [Prod.mk_sub_mk, sub_self, hd', Prod.norm_def, show (0, b t - c t).1 = (0 : E) from rfl,
    norm_zero, max_eq_right (norm_nonneg _)] at hest
  simp only [dist_eq_norm]
  generalize R (i t) (a t, b t) - R (i t) (a t, c t) = w at *
  generalize b t - c t = v at *
  change ‖w - L v‖ ≤ ε * ‖v‖ at hest
  constructor
  · have hL : ‖v‖ ≤ C * ‖L v‖ := calc
      _ = ‖L.symm (L v)‖ := by rw [L.symm_apply_apply]
      _ ≤ _ := (L.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have step : ‖L v‖ ≤ ‖w‖ + ε * ‖v‖ := calc
      _ ≤ ‖w‖ + ‖w - L v‖ := by simpa using norm_sub_le w (w - L v)
      _ ≤ _ := by gcongr
    have := hL.trans (mul_le_mul_of_nonneg_left step hp.le)
    rw [mul_add, ← mul_assoc C ε, show C * ε = 1 / 2 by unfold ε; field_simp] at this
    linarith
  · rw [add_mul, add_comm]
    exact (norm_le_norm_sub_add w (L v)).trans
      (add_le_add hest (L.toContinuousLinearMap.le_opNorm _))

lemma invertible_endo [FiniteDimensional ℝ E] {D : E →L[ℝ] E}
    (h : ∀ v, D v = 0 → v = 0) : D.IsInvertible := by
  have hi := (injective_iff_map_eq_zero D.toLinearMap).mpr h
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv, rfl⟩

/-! ## Smooth eigenbranches -/

/-- Continue a normalized eigenvector for an operator with simple spectrum. -/
lemma SimpleSpectrum.branch [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {μ : ι → ℝ} (S : SimpleSpectrum A μ)
    (i : ι) (D : E →L[ℝ] ℝ) (hd : D (S.basis i) = 1) :
    ∃ f : (E →L[ℝ] E) → E × ℝ,
      ContDiffAt ℝ ∞ f A ∧ f A = (S.basis i, μ i) ∧
      ∀ᶠ L in 𝓝 A, L (f L).1 = (f L).2 • (f L).1 ∧ D (f L).1 = 1 := by
  let R (L : E →L[ℝ] E) (x : E × ℝ) :=
    (L x.1 - x.2 • x.1, D x.1 - 1)
  let y := (S.basis i, μ i)
  have h0 : R A y = 0 := Prod.ext (sub_eq_zero.mpr (S.eigen i)) (sub_eq_zero.mpr hd)
  have h : ContDiffAt ℝ ∞ (Function.uncurry R) (A, y) := by
    unfold Function.uncurry R
    fun_prop
  have hv (v : E × ℝ) : fderiv ℝ (R A) y v =
      (A v.1 - (y.2 • v.1 + v.2 • y.1), D v.1) := by
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
    exact DFunLike.congr_fun (((A.hasFDerivAt.comp y hfst).sub (hasFDerivAt_snd.smul hfst)).prodMk
      ((D.hasFDerivAt.comp y hfst).sub_const 1)).fderiv v
  have hi : (fderiv ℝ (R A) y).IsInvertible := by
    apply invertible_endo
    rintro ⟨v,w⟩ h
    rw [hv] at h
    have he : A v = μ i • v + w • S.basis i := sub_eq_zero.mp (congrArg Prod.fst h)
    have hw := S.dual i v
    have hc : S.basis.coord i (S.basis i) = 1 := by simp [Module.Basis.coord_apply]
    rw [he, map_add, map_smul, map_smul, hc, smul_eq_mul, add_eq_left,
      smul_eq_mul, mul_one] at hw
    subst w
    rw [zero_smul, add_zero] at he
    exact Prod.ext (S.unique_zero (by rw [hd]; exact one_ne_zero) he (congrArg Prod.snd h)) rfl
  obtain ⟨_, f, hf, hx, -, he, -⟩ :=
    (h.tendsCAt (l := pure ())).exists_implicit (by decide) h0 hi
  exact ⟨f, hf.contDiffAt, hx, he.mono fun _ he =>
    ⟨sub_eq_zero.mp (congrArg Prod.fst he), sub_eq_zero.mp (congrArg Prod.snd he)⟩⟩

/-! ## The phase equation -/

def loop (g : Met) (P : ℝ) (z : Phase) : Phase := pRay g 0 z P - z

lemma Fixed.loop_zero {g : Met} {P : ℝ} {e : Phase} (h : Fixed P g e) :
    loop g P e = 0 :=
  sub_eq_zero.mpr h.fixed

section

variable {a : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates}

lemma Red.loop_inv (h : Red a P g e r) : (fderiv ℝ (loop g P) e).IsInvertible := by
  have hd := (cd_phase h.lives.p_cd1).differentiableAt_one.hasFDerivAt
  have hd' : HasFDerivAt (loop g P)
      (phaseD (pRay g) 0 e P - ContinuousLinearMap.id ℝ _) e :=
    hd.sub (hasFDerivAt_id e)
  rw [hd'.fderiv]
  exact invertible_endo fun v hv => h.hyperbolic (sub_eq_zero.mp hv)

lemma Red.isolated (h : Red a P g e r) :
    ∀ᶠ f in 𝓝 e, Fixed P g f → f = e := by
  have hc : ContDiffAt ℝ 1 (loop g P) e :=
    (cd_phase h.lives.p_cd1).sub contDiffAt_id
  obtain ⟨s, hs, he⟩ :=
    (hc.tendsCAt (l := pure ())).eventually_injOn le_rfl h.loop_inv
  have hi : InjOn (loop g P) s := eventually_pure.mp he
  filter_upwards [hs] with f hf hf'
  exact hi hf (mem_of_mem_nhds hs) (by rw [hf'.loop_zero, h.toFixed.loop_zero])

end

variable {a m k : ℕ} {A : Anchor ι} {x : E}
    {P : ι → E → ℝ} {g : ι → E → Met} {e : ι → E → Phase}

abbrev Cycle (A : Anchor ι) (m : ℕ) (P : ι → E → ℝ) (g : ι → E → Met) (x : E) :=
  Periods m A.l P g (P A.o) (g A.o) x

abbrev Track (A : Anchor ι) (a m : ℕ) (P : ι → E → ℝ) (g : ι → E → Met)
    (e : ι → E → Phase) (x : E) :=
  Follow a m A.l P g e (P A.o) (g A.o) (e A.o) x

local notation "o" => A.o
local notation "P₀" => P A.o x
local notation "g₀" => g A.o x
local notation "e₀" => e A.o x

variable [CompleteSpace E]

lemma loop_tends {b : Phase}
    (hp : Cycle A m P g x) (hk : 1 ≤ k) (hm : k + 1 ≤ m)
    (hl : Lives g₀ 0 b P₀)
    (hg : Along g₀ 0 b P₀ (fun z => PlotAt m A.l g (g o) (x, z))) :
    A.T k (fun i y => loop (g i y.1) (P i y.1) y.2) (x, b) := by
  obtain ⟨hr, -, -⟩ := hl.tends_param (by exact_mod_cast hk : 1 ≤ (k : ℕ∞ω)) (by simp)
    (fun u hu => (hg u hu).of_le (by exact_mod_cast hm))
  have hz := tendsCAt_id (n := k) (l := A.l) (x := (x, b))
  have ht := hz.fst.andThen (hp.tends_period.of_le
    (Nat.cast_le.mpr ((Nat.le_succ _).trans hm)))
  exact (((hz.fst.prodMk (tendsCAt_fixed.prodMk (hz.snd.prodMk ht))).andThen hr).post
    (cd_normed hl.finish.2)).sub hz.snd

namespace Track

variable (h : Track A a m P g e x)
include h

omit [CompleteSpace E] in
lemma plot_segment : Along g₀ 0 e₀ P₀ (fun z => PlotAt m A.l g (g o) (x, z)) := by
  intro t ht
  rw [uIcc_of_le h.present.pos.le] at ht
  exact h.plot t ht

lemma phase_high (hk : 1 ≤ k) (hm : k + 1 ≤ m) : A.T k e x :=
  (loop_tends h.toPeriods hk hm h.present.lives h.plot_segment).implicit (by exact_mod_cast hk)
    h.present.loop_inv h.tendsto h.continuous
    (h.eventually_fixed.mono fun _ hf => hf.loop_zero)
    (h.fixed.mono fun _ hf => hf.loop_zero)

lemma phase (hm : 2 ≤ m) (hk : k + 1 ≤ m) : A.T k e x :=
  (h.phase_high (k := max k 1) (le_max_right ..) (by omega)).of_le
    (Nat.cast_le.mpr (le_max_left ..))

lemma residual (hm : 2 ≤ m) :
    ∃ C : ℝ, ∀ᶠ y in A.l ×ˢ 𝓝 (x, e₀),
      Lives (g y.1 y.2.1) 0 y.2.2 (P y.1 y.2.1) ∧
      dist y.2.2 (e y.1 y.2.1) ≤ C *
        dist y.2.2 (pRay (g y.1 y.2.1) 0 y.2.2 (P y.1 y.2.1)) := by
  have hr := loop_tends h.toPeriods le_rfl hm h.present.lives h.plot_segment
  rw [Nat.cast_one] at hr
  have hz : Tendsto Prod.snd (A.l ×ˢ 𝓝 (x, e₀)) (𝓝 (x, e₀)) := tendsto_snd
  have ha := tendsto_fst.prodMk hz.fst_nhds
  obtain ⟨C, D, hC⟩ := distortion hr h.present.loop_inv tendsto_fst hz.fst_nhds hz.snd_nhds
    (h.tendsto.comp ha)
  have hl := (h.present.lives.tends_param le_rfl (by simp)
    (fun u hu => (h.plot_segment u hu).of_le (by exact_mod_cast hm))).2.1
  have he := (tendsto_fst.prodMk (hz.fst_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (hz.snd_nhds.prodMk_nhds (h.tends_period.tendsto.comp ha))))).eventually hl
  refine ⟨C, ?_⟩
  filter_upwards [he, hC, ha.eventually h.eventually_fixed] with z hl hC hf
  dsimp only [Function.comp_apply] at hC hf
  rw [hf.loop_zero, dist_zero_right] at hC
  exact ⟨hl, by rw [dist_comm z.2.2 (pRay ..), dist_eq_norm (pRay ..)]; exact hC.1⟩

omit [CompleteSpace E] in
lemma plot_all (t : ℝ) :
    PlotAt m A.l g (g o) (x, point g₀ e₀ t) := by
  obtain ⟨n, hn⟩ := wrap_period h.present.pos t
  let z := point g₀ e₀ t
  let b (u : ℝ) : V 4 := n • tx u 0
  have hz : point g₀ e₀ (t + n • P₀) = z + b P₀ := by
    have hb : b P₀ = tx (n • P₀) 0 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      unfold b
      rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero, smul_eq_mul]
    rw [hb]
    unfold z point
    rw [← pRay_fst, h.present.periodic_dir.zsmul n, tx_shift]; rfl
  have hg := h.plot _ hn
  rw [hz] at hg
  have hb : ContDiff ℝ (m : ℕ∞ω) b := by
    unfold b
    simp only [← Int.cast_smul_eq_zsmul ℝ]
    exact (contDiff_const (c := (n : ℝ))).smul (contDiff_id.tx contDiff_const)
  have hi := tendsCAt_id (n := m) (l := A.l) (x := (x, z))
  have hj := hi.fst.prodMk (hi.snd.add ((hi.fst.andThen h.tends_period).post hb.contDiffAt))
  have he := (tendsto_fst.prodMk hi.fst.tendsto).eventually h.eventually_periodic
  have hr : ∀ᶠ y in A.l ×ˢ 𝓝 (x, z), Regular (g y.1 y.2.1) y.2.2 := by
    filter_upwards [he, (tendsto_fst.prodMk hj.tendsto).eventually hg.eventually_regular]
      with y he hr
    exact hr.translate.congr (.of_forall fun u => (he.zsmul n u).symm)
  exact ⟨A.congr (hj.andThen hg.tends) (he.mono fun _ he => he.zsmul n _), A.at_limit hr, hr⟩

/-- The finite passage and spin computations, joint with the last time. -/
lemma passage (hk : k + 2 ≤ m) (t : ℝ) :
    (∀ᶠ y in A.l ×ˢ 𝓝 (x, t), Lives (g y.1 y.2.1) 0 (e y.1 y.2.1) y.2.2 ∧
      0 < (ray (g y.1 y.2.1) 0 (e y.1 y.2.1) y.2.2).2 0 ∧
      ContDiffAt ℝ m (g y.1 y.2.1) (point (g y.1 y.2.1) (e y.1 y.2.1) y.2.2)) ∧
    A.T k (fun i y => phaseD (pRay (g i y.1)) 0 (e i y.1) y.2) (x, t) ∧
    A.T k (fun i y => mult (g i y.1) 0 (e i y.1) y.2) (x, t) ∧
    A.T k (fun i y => roll (g i y.1) (e i y.1) y.2) (x, t) := by
  have hl := h.present.lives_all t
  obtain ⟨hr, he, -⟩ := hl.tends_param (k := (k : ℕ∞ω) + 1) le_add_self (by simp)
    (fun u _ => (h.plot_all u).of_le (by exact_mod_cast hk))
  have hi := tendsCAt_id (n := (k : ℕ∞ω) + 1) (l := A.l) (x := (x, t))
  have hb := h.phase_high (k := k+1) (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hb
  have hd := hi.fst.andThen hb
  let ins (i : ι) (y : E × ℝ) := (y.1, (0 : ℝ), e i y.1, y.2)
  have hi' : A.T ((k : ℕ∞ω) + 1) ins (x, t) :=
    hi.fst.prodMk (tendsCAt_fixed.prodMk (hd.prodMk hi.snd))
  have he := (tendsto_fst.prodMk hi'.tendsto).eventually he
  have hr' : A.T k (fun i y => ray (g i y.1) 0 (e i y.1) y.2) (x, t) :=
    (hi'.andThen hr).of_le le_self_add
  have hz : A.T k (fun i y => point (g i y.1) (e i y.1) y.2) (x, t) :=
    (((hi.snd.of_le le_self_add).prodMk hr'.fst).post (txCLE 3).contDiff.contDiffAt)
  have hz' := (hi.fst.of_le le_self_add).prodMk hz
  have hg := (h.plot_all t).tends
  have hp := h.present.outward_all t
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [he, (tendsto_fst.prodMk hz'.tendsto).eventually
      (hg.eventually_contDiffAt le_rfl (by simp)),
      (((continuous_apply 0).tendsto _).comp hr'.snd.tendsto).eventually (lt_mem_nhds hp)]
      with y hy hc hp
    exact ⟨hy, hp, hc.comp _ (contDiffAt_const.prodMk contDiffAt_id)⟩
  · have hj := tendsCAt_id (n := (k : ℕ∞ω) + 1) (l := A.l) (x := ((x, t), e₀))
    have hr'' := ((hj.fst.fst.prodMk (tendsCAt_fixed.prodMk
      (hj.snd.prodMk hj.fst.snd))).andThen hr).post (cd_normed hl.finish.2)
    exact ((hi.prodMk hd).of_le le_self_add).andThen (hr''.fderiv2 le_rfl)
  · exact ((hd.snd.of_le le_self_add).post (contDiffAt_rad hl.start.2)).div
      (hr'.snd.post (contDiffAt_rad hl.finish.2)) hl.rad_pos.ne'
  · have hlow : (k : ℕ∞ω) + 1 ≤ m := by exact_mod_cast (by omega : k+1 ≤ m)
    have hm := hz'.andThen (hg.of_le (le_self_add.trans hlow))
    have hm' := hz'.andThen (hg.fderiv2 hlow)
    have hq : ContDiffAt ℝ k (fun p => tx 1 (slopeOf p)) (ray g₀ 0 e₀ t).2 :=
      contDiffAt_const.tx (((contDiff_apply ℝ ℝ 0).contDiffAt.inv hp.ne').smul contDiffAt_id.sp)
    have hj := (hm.prodMk (hm'.prodMk (hr'.snd.post hq))).post
      (Spin.cd_turnJet (k := 0) hl.finish.1.sliced (by simp) _)
    exact A.congr hj (he.mono fun _ hl => (roll_jet hl).symm)

local notation "Flo" => (fun i y => phaseD (pRay (g i y)) 0 (e i y) (P i y))
local notation "r₀" => read a P₀ g₀ e₀
local notation "J₀" => slow P₀ g₀ e₀ r₀

/-- Continue the slow eigenvectors with their multipliers. -/
lemma slow_branch (hk : k + 2 ≤ m) :
    ∃ J : ι → E → Fin 2 → Phase, ∃ M : ι → E → Fin 2 → ℝ,
      A.T k J x ∧ A.T k M x ∧ J o x = J₀ ∧
      (∀ j, M o x j = Real.exp (P₀ * (r₀).b j)) ∧
      (∀ᶠ y in A.l ×ˢ 𝓝 x, ∀ j,
        Flo y.1 y.2 (J y.1 y.2 j) = M y.1 y.2 j • J y.1 y.2 j ∧
        (J y.1 y.2 j).1 j.succ = 1 ∧ 0 < M y.1 y.2 j) := by
  have hF : A.T k Flo x :=
    (tendsCAt_id.prodMk (h.tends_period.of_le
      (Nat.cast_le.mpr (by omega)))).andThen (h.passage hk P₀).2.1
  obtain ⟨S, hS⟩ := h.present.spectrum_basis h.present.slow_ok
  let D (j : Fin 2) : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j.succ).comp (ContinuousLinearMap.fst ℝ (V 3) (V 3))
  choose f hf h0 he using fun j => S.branch (Rates.slowIndex j) (D j)
    (by rw [hS]; exact h.present.slow_diag j)
  have hF0 (j : Fin 2) :
      f j (Flo o x) = (J₀ j, Real.exp (P₀ * (r₀).b j)) := by
    rw [h0, hS, Rates.spectrum_slow]
  have ht (j : Fin 2) : A.T k (fun i y => f j (Flo i y)) x :=
    hF.post ((hf j).of_le (WithTop.coe_le_coe.mpr le_top))
  refine ⟨_, _, TendsCAt.pi (fun j => (ht j).fst), TendsCAt.pi (fun j => (ht j).snd),
    funext fun j => congrArg Prod.fst (hF0 j), fun j => congrArg Prod.snd (hF0 j), ?_⟩
  rw [eventually_all]
  intro j
  have hp : 0 < (f j (Flo o x)).2 := by rw [hF0]; exact Real.exp_pos _
  filter_upwards [hF.tendsto.eventually (he j), (ht j).snd.tendsto.eventually (lt_mem_nhds hp)]
    with y hy hp
  exact ⟨hy.1, hy.2, hp⟩

lemma tube (hm : 2 ≤ m)
    {J : ι → E → Fin 2 → Phase} (hJ : Tendsto (fun y => J y.1 y.2) (A.l ×ˢ 𝓝 x) (𝓝 J₀)) :
    ∀ᶠ y in A.l ×ˢ 𝓝 x, ∀ t ∈ uIcc 0 (P y.1 y.2),
      0 < (ray (g y.1 y.2) 0 (e y.1 y.2) t).2 0 ∧
      ContDiffAt ℝ m (g y.1 y.2) (point (g y.1 y.2) (e y.1 y.2) t) ∧
      Positive (angular fun j =>
        phaseD (pRay (g y.1 y.2)) 0 (e y.1 y.2) t (J y.1 y.2 j)) := by
  apply ev_uIcc tendsto_const_nhds h.tends_period.tendsto
  intro t ht
  obtain ⟨he, hf, -⟩ := h.passage (k := 0) hm t
  have ha : Tendsto (fun y => (y.1.1, y.1.2, y.2)) ((A.l ×ˢ 𝓝 x) ×ˢ 𝓝 t)
      (A.l ×ˢ 𝓝 (x, t)) :=
    (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
  have hp := h.present.positive_all h.present.slow_ok t
  have hc : Continuous (fun z : (Phase →L[ℝ] Phase) × (Fin 2 → Phase) =>
      angular (fun j => z.1 (z.2 j))) := by
    apply continuous_matrix
    intro i j
    change Continuous fun z : (Phase →L[ℝ] Phase) × (Fin 2 → Phase) => (z.1 (z.2 j)).1 i.succ
    fun_prop
  have hj := ((hc.tendsto _).comp
    ((hf.tendsto.comp ha).prodMk_nhds (hJ.comp tendsto_fst))).eventually hp.eventually
  filter_upwards [ha.eventually he, hj] with y he hp
  exact fun _ => ⟨he.2.1, he.2.2, hp⟩

lemma stable (hk : k + 2 ≤ m) :
    (∀ᶠ y in A.l ×ˢ 𝓝 x, Present a (P y.1 y.2) (g y.1 y.2) (e y.1 y.2) ∧
      RayReg (P y.1 y.2) (g y.1 y.2) (e y.1 y.2) m) ∧
    A.T k (fun i y => read a (P i y) (g i y) (e i y)) x ∧
    A.T k (fun i y => slow (P i y) (g i y) (e i y) (read a (P i y) (g i y) (e i y))) x := by
  obtain ⟨J, M, hJ, hM, hj, hm, he⟩ := h.slow_branch hk
  let K (i : ι) (y : E) := mult (g i y) 0 (e i y) (P i y)
  let W (i : ι) (y : E) := turn (g i y) (e i y) (P i y)
  let r (i : ι) (y : E) : Rates := (Real.log (K i y) / P i y,
    fun j => Real.log (M i y j) / P i y, W i y / P i y)
  have hp := h.present.pos
  have hr0 : r o x = r₀ := by
    apply Rates.ext
    · change Real.log (mult g₀ _ _ _) / P₀ = _
      rw [h.present.mult, Real.log_exp, mul_div_cancel_left₀ _ hp.ne']
    · funext j
      change Real.log (M o x j) / P₀ = _
      rw [hm, Real.log_exp, mul_div_cancel_left₀ _ hp.ne']
    · change turn g₀ _ _ / P₀ = _
      rw [h.present.spin, mul_div_cancel_left₀ _ hp.ne']
  have hP : A.T k P x := h.tends_period.of_le (Nat.cast_le.mpr (by omega))
  have hK : A.T k K x := (tendsCAt_id.prodMk hP).andThen (h.passage hk P₀).2.2.1
  have hW : A.T k W x :=
    TendsCAt.integral tendsCAt_fixed hP (fun t _ => (h.passage hk t).2.2.2) (by simp)
  have hr : A.T k r x := by
    have hκ := hK.post (Real.contDiffAt_log.mpr h.present.lives.mult_pos.ne')
    refine (hκ.div hP hp.ne').prodMk (TendsCAt.prodMk ?_ (hW.div hP hp.ne'))
    apply TendsCAt.pi
    intro j
    have hm' : M o x j ≠ 0 := by rw [hm]; exact (Real.exp_pos _).ne'
    exact ((hM.post (contDiff_apply ℝ ℝ j).contDiffAt).post
      (Real.contDiffAt_log.mpr hm')).div hP hp.ne'
  have hv := hr.tendsto
  rw [hr0] at hv
  have hu := hJ.tendsto
  rw [hj] at hu
  have ht := h.tube (by omega) hu
  have good : ∀ᶠ z in A.l ×ˢ 𝓝 x, let i := z.1; let y := z.2
      (Present a (P i y) (g i y) (e i y) ∧ RayReg (P i y) (g i y) (e i y) m) ∧
      r i y = read a (P i y) (g i y) (e i y) ∧
      J i y = slow (P i y) (g i y) (e i y) (read a (P i y) (g i y) (e i y)) := by
    filter_upwards [he, ht, h.eventually_periodic, h.eventually_fixed,
      hv.eventually h.present.valid.eventually, hP.tendsto.eventually (lt_mem_nhds hp)]
      with ⟨i, y⟩ he ht hg hf hv hp
    dsimp only at he ht hg hf hv hp ⊢
    rw [uIcc_of_le hp.le] at ht
    have hs : Slow (P i y) (g i y) (e i y) (r i y) (J i y) := by
      refine ⟨fun j => ?_, fun t h' => (ht t h').2.2⟩
      rw [(he j).1, show (r i y).b j = _ / P i y from rfl,
        mul_div_cancel₀ _ hp.ne', Real.exp_log (he j).2.2]
    have hr : Red a (P i y) (g i y) (e i y) (r i y) := by
      refine ⟨hf, hp, hg, hv, ?_, fun t h' => (ht t h').1, ⟨_, hs⟩, ?_⟩
      · rw [show (r i y).κ = _ / P i y from rfl,
          mul_div_cancel₀ _ hp.ne', Real.exp_log hf.lives.mult_pos]
      · exact (mul_div_cancel₀ _ hp.ne').symm
    rw [hr.read_eq]
    exact ⟨⟨hr.present, fun t h' => (ht t h').2.1⟩, rfl,
      hr.slow_unique hs (funext fun j => (he j).2.1)⟩
  exact ⟨good.mono fun _ h => h.1, A.congr hr (good.mono fun _ h => h.2.1),
    A.congr hJ (good.mono fun _ h => h.2.2)⟩

end Track

/-! ## Safe seeds -/

lemma ev_ball {X : Type} [MetricSpace X] [ProperSpace X]
    {l : Filter ι} {b : ι → X} {b₀ : X} {r : ι → ℝ} {r₀ : ℝ} {p : ι → X → Prop}
    (hb : Tendsto b l (𝓝 b₀)) (hr : Tendsto r l (𝓝 r₀))
    (h : ∀ y ∈ Metric.closedBall b₀ r₀, ∀ᶠ z in l ×ˢ 𝓝 y, p z.1 z.2) :
    ∀ᶠ i in l, ∀ y ∈ Metric.closedBall (b i) (r i), p i y := by
  have he : ∀ᶠ i in l, ∀ y ∈ Metric.closedBall b₀ (r₀+2),
      dist y (b i) ≤ r i → p i y := by
    apply (isCompact_closedBall ..).eventually_all
    intro y _
    rcases le_or_gt (dist y b₀) r₀ with hy | hy
    · exact (h y hy).mono fun _ h _ => h
    · exact ((hr.comp tendsto_fst).eventually_lt
        (tendsto_snd.dist (hb.comp tendsto_fst)) hy).mono fun _ h h' => (h.not_ge h').elim
  filter_upwards [he, hr.eventually (gt_mem_nhds (lt_add_one r₀)),
    hb.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with i he hr hb
  exact fun y hy => he y ((dist_triangle y (b i) b₀).trans
    (by rw [Metric.mem_closedBall] at hy; linarith)) hy

lemma seeded {b : ι → E → Phase} {U : Set (V 4)} (hm : 2 ≤ m)
    (hp : Cycle A m P g x) (ho : IsOpen U)
    (hh : Hit a P₀ g₀ (b o x) U)
    (hg : ∀ f : Phase, dist f (b o x) ≤ dist (locate P₀ g₀ (b o x)) (b o x) →
      ∀ t ∈ Icc 0 P₀, PlotAt m A.l g (g o) (x, point g₀ f t))
    (hb : Tendsto (fun y => b y.1 y.2) (A.l ×ˢ 𝓝 x) (𝓝 (b o x))) :
    SeedFollow a m A.l P g b (P o) (g o) (b o) x U := by
  let q := locate P₀ g₀ (b o x)
  have hg' (f) (hf : dist f (b o x) ≤ dist q (b o x)) :
      Along g₀ 0 f P₀ (fun z => PlotAt m A.l g (g o) (x, z)) := by
    intro t ht
    rw [uIcc_of_le hh.present.pos.le] at ht
    exact hg f hf t ht
  have hl := loop_tends hp le_rfl hm hh.present.lives (hg' q le_rfl)
  obtain ⟨w, hw, hx, he, hu⟩ := A.exists_implicit hl (by simp)
    hh.present.toFixed.loop_zero hh.present.loop_inv
  have ht := hw.tendsto
  rw [hx] at ht
  have hs : ∀ᶠ y in A.l ×ˢ 𝓝 x, Safe (P y.1 y.2) (g y.1 y.2)
      (b y.1 y.2) (w y.1 y.2) U := by
    apply ev_ball hb (ht.dist hb)
    intro f hf
    obtain ⟨hT, hU⟩ := hh.safe f hf
    have hy : Tendsto (fun y => (y.1.1, y.1.2, y.2)) ((A.l ×ˢ 𝓝 x) ×ˢ 𝓝 f)
        (A.l ×ˢ 𝓝 (x, f)) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    rw [eventually_and]
    constructor
    · exact ((tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds
          (hp.tends_period.tendsto.comp tendsto_fst))))).eventually
          (hT.eventually_param ho fun t ht => (hg' f hf t ht).of_le (by exact_mod_cast hm))
    · by_cases h0 : loop g₀ P₀ f = 0
      · have := hU ⟨hT.lives, sub_eq_zero.mp h0⟩
        subst f
        exact (hy.eventually hu).mono fun _ h hf => h hf.loop_zero
      · have hl' := loop_tends hp le_rfl hm hT.lives (hg' f hf)
        exact ((hl'.tendsto.comp hy).eventually (eventually_ne_nhds h0)).mono
          fun _ h hf => (h hf.loop_zero).elim
  have hf : ∀ᶠ y in A.l ×ˢ 𝓝 x, Fixed (P y.1 y.2) (g y.1 y.2) (w y.1 y.2) := by
    filter_upwards [hs, he] with _ hs he
    exact ⟨hs.through.lives, sub_eq_zero.mp he⟩
  let e i y := locate (P i y) (g i y) (b i y)
  have heq : ∀ᶠ y in A.l ×ˢ 𝓝 x, e y.1 y.2 = w y.1 y.2 :=
    (hs.and hf).mono fun _ h => h.1.locate_eq h.2
  have hc : A.T (1 : ℕ) e x := A.congr hw (heq.mono fun _ he => he.symm)
  have hf' : ∀ᶠ y in A.l ×ˢ 𝓝 x, Fixed (P y.1 y.2) (g y.1 y.2) (e y.1 y.2) := by
    filter_upwards [hf, heq] with _ hf heq
    rwa [heq]
  have ht : Track A a m P g e x :=
    ⟨hp, hh.present, hg q le_rfl, A.at_limit hf', hf',
      hc.contDiffAt.continuousAt, hc.tendsto⟩
  have hh : ∀ᶠ y in A.l ×ˢ 𝓝 x,
      Hit a (P y.1 y.2) (g y.1 y.2) (b y.1 y.2) U := by
    filter_upwards [(ht.stable (k := 0) hm).1, heq, hs] with y ht heq hs
    exact ⟨ht.1, (heq.symm ▸ hs : Safe _ _ _ (e y.1 y.2) U)⟩
  exact ⟨A.at_limit hh, hh, ht⟩

/-! ## Changing index filter -/

namespace Anchor

omit [CompleteSpace E]

def plus {X : Type} (f : ι → X) (x : X) (i : Option ι) : X := i.elim x f

variable {l : Filter ι} {P' : E → ℝ} {g' : E → Met} {e' : E → Phase}

lemma plus_plot {n : ℕ∞ω} {z : E × V 4}
    (h : PlotAt n l g g' z) :
    PlotAt n (augment l).l (plus g g') g' z :=
  ⟨add_limit (f := fun i (y : E × V 4) => plus g g' i y.1 y.2) h.tends,
    h.regular, ev h.eventually_regular h.regular⟩

lemma plus_periods (h : Periods m l P g P' g' x) :
    Cycle (augment l) m (plus P P') (plus g g') x :=
  ⟨h.periodic, ev h.eventually_periodic h.periodic, add_limit h.tends_period⟩

lemma plus_track (h : Follow a m l P g e P' g' e' x) :
    Track (augment l) a m (plus P P') (plus g g') (plus e e') x :=
  ⟨plus_periods h.toPeriods, h.present, fun t ht => plus_plot (h.plot t ht), h.fixed,
    ev h.eventually_fixed h.fixed, h.continuous, tends h.tendsto h.continuous⟩

end Anchor

open Anchor

lemma seed_follow {l : Filter ι}
    {b : ι → E → Phase} {P' : E → ℝ} {g' : E → Met} {b' : E → Phase} {U : Set (V 4)}
    (hm : 2 ≤ m) (hp : Periods m l P g P' g' x) (ho : IsOpen U)
    (hh : Hit a (P' x) (g' x) (b' x) U)
    (hg : ∀ f : Phase, dist f (b' x) ≤ dist (locate (P' x) (g' x) (b' x)) (b' x) →
      ∀ t ∈ Icc 0 (P' x), PlotAt m l g g' (x, point (g' x) f t))
    (hc : ContinuousAt b' x)
    (hb : Tendsto (fun y => b y.1 y.2) (l ×ˢ 𝓝 x) (𝓝 (b' x))) :
    SeedFollow a m l P g b P' g' b' x U := by
  have h := seeded (b := plus b b') hm (plus_periods hp) ho hh
    (fun f hf t ht => plus_plot (hg f hf t ht)) (Anchor.tends hb hc)
  exact ⟨h.hit, Anchor.restrict h.eventually_hit, hp, hh.present, hg _ le_rfl,
    h.follow.fixed, Anchor.restrict h.follow.eventually_fixed, h.follow.continuous,
    h.follow.tendsto.comp (((tendsto_some _).comp tendsto_fst).prodMk tendsto_snd)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
