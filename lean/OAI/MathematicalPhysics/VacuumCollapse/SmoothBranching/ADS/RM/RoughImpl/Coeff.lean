module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Set.Finite.List

/-!
# Coefficient and vector-field calculus for the rough algebra

Here we implement the first five parts of `RoughAPI`. For arithmetic of
coefficients with bounds on all derivatives we go to patches to reuse
the calculus of ordinary jets. We also need a description of the module
of smooth wall-tangent fields, both to test regularity and to define
domains by means of a finite family, rather than all coefficient fields.

See ADS; for the use of rough products.

First we provide `DivisionAPI` for dividing by the boundary defining
function. We use the integral formula for the divided difference on
vertical segments in a stereographic patch. Jet bounds on the quotient
follow by differentiating under the integral sign; the result allows
parameters, so applies to symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

/-! ## Division: setup -/

section

open Filter MeasureTheory Micro Ultra
open scoped ContDiff Topology

namespace Division

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Vertical segments -/

def normal : V 4 := Pi.single 3 1

def step (x : V 4) (t : ℝ) : V 4 :=
  x + ((t - 1) * x 3) • normal

theorem step_three (x : V 4) (t : ℝ) : step x t 3 = t * x 3 := by
  simp [step, normal]
  ring

theorem step_norm (x : V 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖step x t‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases h : i = 3
  · subst i
    rw [step_three, norm_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_le_pi_norm x _)
  · simpa [step, normal, h] using (norm_le_pi_norm x i)

abbrev segment (y : V 4 × E) (t : ℝ) : V 4 × E := (step y.1 t, y.2)

theorem segment_cd {n : ℕ∞ω} :
    ContDiff ℝ n (fun w : (V 4 × E) × ℝ => segment w.1 w.2) := by
  unfold segment step
  fun_prop

theorem segment_der (y : V 4 × E) (t : ℝ) :
    HasDerivAt (segment y) (y.1 3 • (normal, (0 : E))) t := by
  rw [Prod.smul_mk, smul_zero]
  change HasDerivAt (fun u => (step y.1 u, y.2)) _ _
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
  unfold step
  simpa only [one_mul] using
    (((((hasDerivAt_id' t).sub_const 1).mul_const (y.1 3)).smul_const normal).const_add y.1)

def weight (x : V 4) : ℝ := sph.factor ((16 : ℝ) • space x) * 16

theorem weight_pos (x : V 4) : 0 < weight x := mul_pos (sph.factor_pos _) (by norm_num)

theorem recip_cd {n : ℕ∞ω} : ContDiff ℝ n (fun x => (weight x)⁻¹) := by
  have h : ContDiff ℝ n (space : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have a : ContDiff ℝ n (fun x : V 4 => (16 : ℝ) • space x) := (contDiff_const (c := (16 : ℝ))).smul h
  have b : ContDiff ℝ n weight := ((sph.contDiff_factor _).comp a).mul contDiff_const
  exact b.inv fun x => (weight_pos x).ne'

/-! ## Quotient formula -/

def slope (g : V 4 × E → F) (y : V 4 × E) (t : ℝ) : F :=
  fderiv ℝ g (segment y t) (normal, 0)

def quotient (g : V 4 × E → F) (y : V 4 × E) : F :=
  (weight y.1)⁻¹ • ∫ t in Set.Icc (0 : ℝ) 1, slope g y t

def Regular (g : V 4 × E → F) (y : V 4 × E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 g (segment y t)

variable {g : V 4 × E → F} {y : V 4 × E}

theorem Regular.evt (h : Regular g y) : ∀ᶠ z in 𝓝 y, Regular g z :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
    (segment_cd (n := 0)).continuous.continuousAt.eventually ((h t ht).eventually (by simp))

theorem Regular.cd (h : Regular g y) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 0 (fun w => slope g w.1 w.2) (y, t) :=
  (((h t ht).fderiv_right (by simp)).comp (y, t) segment_cd.contDiffAt).clm_apply contDiffAt_const

theorem Regular.cont (h : Regular g y) : ContinuousAt (quotient g) y :=
  ((recip_cd (n := 0)).continuous.comp continuous_fst).continuousAt.smul <|
    (contDiffAt_setIntegral_compact isCompact_Icc h.cd (by simp)).continuousAt

theorem Regular.eq [CompleteSpace F] (h : Regular g y) (hz : g (segment y 0) = 0) :
    (weight y.1 * y.1 3) • quotient g y = g y := by
  have der (t) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (g ∘ segment y) (y.1 3 • slope g y t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    unfold slope
    rw [← map_smul]
    exact ((h t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (segment_der y t)
  have c : ContinuousOn (fun t => y.1 3 • slope g y t) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.smul fun t ht =>
      ((h.cd t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  rw [quotient, mul_comm (weight y.1), mul_smul, smul_inv_smul₀ (weight_pos y.1).ne',
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der c.intervalIntegrable]
  rw [Function.comp_apply, Function.comp_apply, hz, sub_zero]
  simp [segment, step]

def pull (s : Patch) (f : ESU → E → F) (z : V 4 × E) : F := f (s.pt z.1) z.2

section Chart

variable [LocalGeoAPI] [CompleteSpace F] {s : Patch} {f : ESU → E → F}

theorem z_pt (s : Patch) (x) : ESU.z (s.pt x) = weight x * x 3 := by
  rw [s.z_pt, weight, mul_assoc]

theorem quotient_mul (h : Regular (pull s f) y) (hz : ∀ q, ESU.z q = 0 → f q y.2 = 0) :
    ESU.z (s.pt y.1) • quotient (pull s f) y = f (s.pt y.1) y.2 := by
  rw [z_pt]
  apply h.eq
  apply hz
  simp [z_pt, step_three]

theorem wall_eq (h : Regular (pull s f) y) (hz : ∀ q, ESU.z q = 0 → f q y.2 = 0) :
    wallDiv (fun q => f q y.2) (s.pt y.1) = quotient (pull s f) y := by
  rw [wallDiv]
  split
  · let L := 𝓝[{q | ESU.z q ≠ 0}] (s.pt y.1)
    have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_nonwall _)
    have c : Tendsto s.loc L (𝓝 y.1) := by
      have hh := (s.cdAt_loc (s.valid_pt y.1)).continuousAt
      rw [ContinuousAt, s.loc_pt] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    have t : Tendsto (fun q => (s.loc q, y.2)) L (𝓝 y) := c.prodMk_nhds tendsto_const_nhds
    apply Tendsto.limUnder_eq
    refine (h.cont.tendsto.comp t).congr' ?_
    have hv : ∀ᶠ q in L, s.valid q :=
      nhdsWithin_le_nhds (s.isOpen_valid.mem_nhds (s.valid_pt y.1))
    have hn : ∀ᶠ q in L, ESU.z q ≠ 0 := self_mem_nhdsWithin
    filter_upwards [t.eventually h.evt, hv, hn] with q hr hv hn
    have he := quotient_mul hr hz
    simp only [s.pt_loc hv] at he
    rw [← he, inv_smul_smul₀ hn]; rfl
  · rename_i hn
    rw [← quotient_mul h hz, inv_smul_smul₀ hn]

public theorem continuous_wallDiv {u : ESU → F}
    (h : Cm ESU 1 u) (hz : ∀ q, ESU.z q = 0 → u q = 0) :
    Continuous (wallDiv u) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨s, x, -, rfl⟩ := Patch.cover q
  have c (x : V 4) : ContDiffAt ℝ 1 (fun x => u (s.pt x)) x :=
    (s.cmAt_pt (by simp)).mp (h _)
  let v := pull s (fun q (_ : ℝ) => u q)
  have r (x) : Regular v (x, 0) := fun _ _ => (c _).comp _ contDiffAt_fst
  have ce : Continuous (fun x => wallDiv u (s.pt x)) := by
    have e : (fun x => wallDiv u (s.pt x)) = fun x => quotient v (x, 0) :=
      funext (fun x => wall_eq (s := s) (y := (x, 0)) (f := fun q (_ : ℝ) => u q) (r x) hz)
    rw [e]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact Tendsto.comp (r x).cont (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hh := ce.continuousAt.comp (s.cdAt_loc (s.valid_pt x)).continuousAt
  apply hh.congr
  filter_upwards [s.isOpen_valid.mem_nhds (s.valid_pt x)] with p hp
  exact congrArg _ (s.pt_loc hp)

theorem wall_zero {u : ESU → F}
    (h : Cm ESU 1 u) (hz : ∀ q, ESU.z q = 0 → u q = 0)
    {q} (hq : ESU.z q = 0) (hd : ∀ i, Ederiv i u q = 0) :
    wallDiv u q = 0 := by
  obtain ⟨s, x,-, rfl⟩ := Patch.cover q
  have hx : x 3 = 0 := by
    rw [z_pt, mul_eq_zero] at hq
    exact hq.resolve_left (weight_pos _).ne'
  have c (x : V 4) : ContDiffAt ℝ 1 (fun x => u (s.pt x)) x :=
    (s.cmAt_pt (by simp)).mp (h _)
  let v := pull s (fun q (_ : ℝ) => u q)
  have r : Regular v (x, 0) := fun _ _ => (c _).comp _ contDiffAt_fst
  have hd' : fderiv ℝ v (x, 0) (normal, 0) = 0 := by
    change fderiv ℝ ((fun x => u (s.pt x)) ∘ Prod.fst) _ _ = 0
    rw [fderiv_comp _ ((c _).differentiableAt (by simp)) differentiableAt_fst,
      fderiv_fst, ContinuousLinearMap.comp_apply]
    change fderiv ℝ _ x normal = 0
    rw [normal, s.fderiv_pt (h _)]
    simp [hd]
  have hs (t) : slope v (x, 0) t = 0 := by
    simp [slope, segment, step, hx, hd']
  calc
    _ = quotient v (x, 0) := wall_eq r hz
    _ = 0 := by simp [quotient, hs]

end Chart

/-! ## Differentiating under the integral -/

variable {b : Budget} {A : Hy ℝ} {x : Hy (V 4)}

theorem quotient_jet {g : Hy (V 4 × E → F)}
    (hx : Ev (‖x‖ ≤ 1/4))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → AllJetAt b A g (segment (x, 0) t)) :
    AllJetAt b A (quotient g) (x, 0) := by
  let K := Metric.closedBall (0 : V 4) (1/4) ×ˢ ({0} : Set E)
  have hc : IsCompact K := (isCompact_closedBall ..).prod isCompact_singleton
  have hm : Ev ((x, (0 : E)) ∈ K) := hx.mono fun hw => by simpa [K] using hw
  have h1 : AllJetAt b 1 (fun y : V 4 × E => (weight y.1)⁻¹) (x, 0) :=
    .of_compact hc (fun _ _ => (recip_cd.comp contDiff_fst).contDiffAt) hm
  have h2 (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
      AllJetAt b A (Function.uncurry (slope g)) ((x, 0), t) := by
    have h3 : AllJetAt b 1 (fun w => segment w.1 w.2) ((x, (0 : E)), t) :=
      .of_compact (hc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        (fun _ _ => segment_cd.contDiffAt) (hm.and ht)
    exact (h3.comp_left (h t ht).fderiv).map (ContinuousLinearMap.apply ℝ F (normal, (0 : E)))
  have j := AllJetAt.setIntegral_compact (μ := volume) (f := slope g) (K := Set.Icc 0 1)
    (Eventually.of_forall fun _ => isCompact_Icc) h2
  unfold quotient
  simpa using h1.smul j

theorem zero_jet [LocalGeoAPI] [CompleteSpace F]
    {s : Hy Patch} {f : Hy (ESU → E → F)}
    (h : ∀ w : Hy (V 4), Ev (‖w‖ ≤ 1/4) → AllJetAt b A (pull s f) (w, 0))
    (hz : Ev (∀ᶠ t in 𝓝 0, ∀ q, ESU.z q = 0 → f q t = 0))
    (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b A (fun y : V 4 × E => wallDiv (fun q => f q y.2) (s.pt y.1)) (x, 0) := by
  have j (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
      AllJetAt b A (pull s f) (segment (x, 0) t) := by
    refine h (step x t) ?_
    filter_upwards [ht, hx] with _ ht hx using (step_norm _ ht).trans hx
  have r : Ev (Regular (pull s f) (x, 0)) := by
    unfold Regular
    apply ev_forall.mpr
    intro t
    apply ev_imp.mpr
    intro ht
    simpa using (j t ht 1).cd
  refine (quotient_jet hx j).congr ?_
  filter_upwards [r, hz] with _ hr hz
  filter_upwards [hr.evt, continuousAt_snd.eventually hz] with y hr hz using wall_eq hr hz

theorem jet_add (v : Hy E) (g : Hy (E → F)) (y : Hy E) :
    AllJetAt b A (fun u => g (v + u)) y ↔ AllJetAt b A g (v + y) := by
  refine ⟨fun h => ?_, AllJetAt.comp_add_left v⟩
  have h' : AllJetAt b A (fun u => g (v + u)) (-v + (v + y)) := by simpa
  simpa using AllJetAt.comp_add_left (-v) (x := v + y) h'

theorem add_pair {X Y : Type} [Add X] [Add Y] (a b : X × Y) :
    a + b = (a.1 + b.1, a.2 + b.2) := rfl

theorem jet_add_snd (t : Hy E) (g : Hy (V 4 × E → F)) :
    AllJetAt b A (fun y => g (y.1, t + y.2)) (x, 0) ↔ AllJetAt b A g (x, t) := by
  simpa [add_pair] using
    jet_add (b := b) (A := A) (0, t) g (x, 0)

theorem wall_jet [LocalGeoAPI] [CompleteSpace F] {f : Hy (ESU → E → F)} {t : Hy E}
    (h : ∀ (s : Hy Patch) (x : Hy (V 4)), Ev (‖x‖ ≤ 1/4) →
      AllJetAt b A (fun y : V 4 × E => f (s.pt y.1) y.2) (x, t))
    (hz : Ev (∀ᶠ t' in 𝓝 t, ∀ q, ESU.z q = 0 → f q t' = 0))
    (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b A (fun y : V 4 × E => wallDiv (fun q => f q y.2) (s.pt y.1)) (x, t) := by
  apply (jet_add_snd t _).mp
  refine zero_jet (f := fun q u => f q (t + u)) (fun w hw => ?_) ?_ hx
  · exact (jet_add_snd t (pull s f)).mpr (h s w hw)
  · refine hz.mono fun hh => ?_
    have ht : Tendsto (fun u => t + u) (𝓝 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t) (f := 𝓝 (0 : E))).add tendsto_id
    exact ht.eventually hh

/-! ## Symbols -/

theorem wall_per [Period] {f : ESU → E} (h : Per f) : Per (wallDiv f) := by
  intro p
  let T := ESU.shift Period.len
  have nh : map T (𝓝 p) = 𝓝 (T p) :=
    ((Homeomorph.addRight Period.len).prodCongr (Homeomorph.refl S3)).map_nhds_eq p
  let K := {q | ESU.z q ≠ 0}
  have m : map T (𝓝[K] p) = 𝓝[K] (T p) := by
    rw [nhdsWithin, nhdsWithin, ← nh, ← map_inf_principal_preimage]; rfl
  let r (q) := (ESU.z q)⁻¹ • f q
  have e : r ∘ T = r := funext fun q => congrArg ((ESU.z q)⁻¹ • ·) (h q)
  rw [wallDiv, wallDiv, show ESU.z (T p) = ESU.z p from rfl, h p]
  split
  · change limUnder (𝓝[K] (T p)) r = limUnder (𝓝[K] p) r
    rw [← m, limUnder, map_map, e]; rfl
  · rfl

theorem symbol_jet_iff (s : Hy Patch) (a : Hy (ESU → V 4 → E))
    (x p : Hy (V 4)) {m : ℝ} :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p ↔
      AllJetAt b (A * brk p ^ m) (pull s (fun q u => a q (p + brk p • u))) (x, 0) := by
  unfold SymbolAt pull
  simpa [add_pair] using
    jet_add (b := b) (A := A * brk p ^ m) (x, (0 : V 4))
      (fun y => a (s.pt y.1) (p + brk p • y.2)) 0

theorem divide_wall [LocalGeoAPI] [HPeriod] [CompleteSpace E]
    {m : ℝ} {a : Hy (ESU → V 4 → E)} (h : Symbol b A m a)
    (hz : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → a q p = 0)) :
    Symbol b A m (fun q p => wallDiv (fun r => a r p) q) where
  per := h.per.mono fun hh p hp => wall_per (hh p hp)
  jet s x p hx hp := by
    apply (symbol_jet_iff s (fun q p => wallDiv (fun r => a r p) q) x p).mpr
    refine zero_jet (f := fun q u => a q (p + brk p • u)) (fun w hw =>
      (symbol_jet_iff s a w p).mp (h.jet s w p hw hp)) ?_ hx
    filter_upwards [hp, hz] with _ hp hz
    have c : Continuous (fun u => ‖p + brk p • u‖) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds (by simpa using hp))]
      with u hu using fun q => hz q _ hu

end Division

public theorem makeDivisionAPI [LocalGeoAPI] : DivisionAPI where
  divideWall := Division.divide_wall
  wallDiv_jet := Division.wall_jet
  wallDiv_per := Division.wall_per
  wallDiv_eq_zero := Division.wall_zero

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.RoughImpl.makeDivisionAPI

/-! ## Coefficients: setup -/

section

open Filter Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff

sb_fix_matrix

/-- An internal choice in a finite standard set is eventually standard. -/
public theorem eventual_standard {α : Type} {s : Set α} (hs : s.Finite) (x : Hy α)
    (h : Ev (x ∈ s)) : ∃ y, Ev (x = y) := by
  by_contra! hx
  have : Ev (∀ y ∈ s, x ≠ y) :=
    hs.eventually_all.mpr fun y _ => ev_not.mpr (hx y)
  obtain ⟨_, he, hy⟩ := (this.and h).exists_point
  exact he _ hy rfl

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I J : Type} [Fintype I] [Fintype J] {b : Budget} {A B : Hy ℝ}

/-! ## Basic coefficient estimates -/

section

variable [HPeriod] {f g : Hy (ESU → E)}

theorem val (hf : Coeff b A f) (p : Hy ESU) : ‖f p‖ ≲[b] A :=
  hf.bound [] p

theorem cont (hf : Coeff b A f) : Ev (Continuous f) :=
  (hf.cm 0).mono fun h => h.continuous

theorem vanishes (hf : Coeff b A f) (hz : Ev (A = 0)) : Ev (f = 0) := by
  suffices Ev (∀ p, f p = 0) from this.mono fun h => funext h
  apply ev_forall.mpr
  intro p
  by_contra hn
  have hx := (val hf p).nz ((ev_not.mpr hn).mono fun hp => norm_ne_zero_iff.mpr hp)
  exact ev_not.mp hx hz

theorem bound_unif (hf : Coeff b A f) (k : ℕ) :
    ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (∀ l : List (Fin 4), l.length ≤ k → ∀ p, ‖Ederivs l f p‖ ≤ C) := by
  obtain ⟨C, hC, _, h⟩ := b.uniform (α := List (Fin 4) × ESU)
    (fun x => x.1.length ≤ k) (fun x => ‖Ederivs x.1 f x.2‖) (fun _ => A)
    (fun x hx => by
      obtain ⟨l, hl⟩ := eventual_standard (List.finite_length_le _ k) x.1 hx
      exact .trans (.of_ev_eq (hl.mono fun e => by rw [e])) (hf.bound l x.2))
  exact ⟨C * |A|, (b.bound_one.mpr hC).mul_left (.abs .rfl),
    h.mono fun h' l hl p => le_trans (le_abs_self _) (h' (l, p) hl)⟩

theorem ederivs [BaseAPI] (hf : Coeff b A f) (l) : Coeff b A (Ederivs l f) where
  per := (hf.per.and (hf.cm l.length)).mono fun h => h.1.ederivs l h.2
  cm k := (hf.cm (k + l.length)).mono fun h =>
    h.frDs ESU.isDFrame l (by rw [Nat.cast_add])
  bound m p := by
    simpa only [Ederivs, frDs_append] using hf.bound (m ++ l) p

variable [LocalGeoAPI]

theorem patch (hf : Coeff b A f) (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b A (fun z => f (s.pt z)) x :=
  (coeff_iff_patch.mp hf).2 s x hx

/-- Transport a jet-calculus rule through local coordinates. -/
theorem unary {a : Hy (E → F)} (hf : Coeff b A f)
    (ha : ∀ (x : Hy (V 4)) (u : Hy (V 4 → E)),
      AllJetAt b A u x → AllJetAt b B (fun y => a (u y)) x) :
    Coeff b B (fun p => a (f p)) :=
  coeff_iff_patch.mpr ⟨hf.per.mono fun h => h.map a, fun s x hx =>
    ha x _ (patch hf s x hx)⟩

theorem binary {C : Hy ℝ} {a : Hy (E → F → G)} {g : Hy (ESU → F)}
    (hf : Coeff b A f) (hg : Coeff b B g)
    (ha : ∀ (x : Hy (V 4)) (u : Hy (V 4 → E)) (v : Hy (V 4 → F)),
      AllJetAt b A u x → AllJetAt b B v x → AllJetAt b C (fun y => a (u y) (v y)) x) :
    Coeff b C (fun p => a (f p) (g p)) :=
  coeff_iff_patch.mpr ⟨(hf.per.and hg.per).mono fun h => h.1.map₂ h.2 a, fun s x hx =>
    ha x _ _ (patch hf s x hx) (patch hg s x hx)⟩

theorem zero : Coeff (E := E) b A 0 :=
  coeff_iff_patch.mpr ⟨.of_forall .zero, fun _ _ _ => .zero⟩

theorem add (hf : Coeff b A f) (hg : Coeff b A g) : Coeff b A (fun p => f p + g p) :=
  binary (a := (· + ·)) hf hg fun _ _ _ => .add

theorem const {c : Hy E} (hc : ‖c‖ ≲[b] A) : Coeff b A (fun _ => c) :=
  coeff_iff_patch.mpr ⟨.of_forall (.const _), fun _ _ _ => .const hc⟩

theorem sum' {α : Type} {s : Finset α} {f : Hy (α → ESU → E)}
    (hf : ∀ i ∈ s, Coeff b A (f i)) : Coeff b A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem pi {f : Hy (ESU → I → E)} (hf : ∀ i, Coeff b A (fun x => f x i)) :
    Coeff b A f := by
  refine coeff_iff_patch.mpr ⟨?_, fun s x hx => .pi fun i => patch (hf i) s x hx⟩
  have : Ev (∀ i, Per (fun x => f x i)) := eventually_all.mpr fun i => (hf i).per
  exact this.mono fun h p => funext fun i => h i p

theorem normalize (hf : Coeff b A f) : Coeff b 1 (A⁻¹ • f) :=
  unary (a := (A⁻¹ • ·)) hf fun _ _ hu =>
    (hu.const_smul (c := A⁻¹) .rfl).mono (.of_abs_le (.of_forall (by
      by_cases hz : A = 0
      · simp [hz]
      · rw [inv_mul_cancel₀ hz])))

end

theorem patch_bd (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) : ‖x‖ ≲[b] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) hx) (.const _)

theorem divideWall [DivisionAPI] [LocalGeoAPI] [HPeriod] [CompleteSpace E]
    {f : Hy (ESU → E)} (hf : Coeff b A f) (hz : Ev (∀ p, ESU.z p = 0 → f p = 0)) :
    Coeff b A (wallDiv f) := by
  -- Dummy parameter. Pull the jet estimate to the product, divide, restrict back.
  apply coeff_iff_patch.mpr
  refine ⟨hf.per.mono fun h => wallDiv_per h, fun s x hx => ?_⟩
  have hd := wallDiv_jet (f := fun p (_ : ℝ) => f p) (t := 0)
    (fun t y hy => by
      have hb : ‖(y, (0 : ℝ))‖ ≲[b] 1 := by
        simpa [Prod.norm_def] using patch_bd (b := b) y hy
      exact (AllJetAt.id hb).fst.comp_left (patch hf t y hy))
    (hz.mono fun h => .of_forall fun _ => h) s x hx
  exact ((AllJetAt.id (patch_bd x hx)).prodMk .zero).comp_left hd

public theorem makeCoefficient [BaseAPI] [LocalGeoAPI] [DivisionAPI] : RoughCore.Coefficient where
  mono h hA := ⟨h.per, h.cm, fun l p => (h.bound l p).trans hA⟩
  mono_budget h hb := ⟨h.per, h.cm, fun l p => (h.bound l p).mono hb⟩
  congr h he := {
    per := (h.per.and he).mono fun he' => he'.2 ▸ he'.1
    cm k := ((h.cm k).and he).mono fun he' => he'.2 ▸ he'.1
    bound l p := .trans (.of_ev_eq (he.mono fun he' => by rw [he'])) (h.bound l p)
  }
  val := val
  cont := cont
  memLp h := (cont h).mono fun hc => memLp_cylVol hc
  bound_unif := bound_unif
  zero := zero
  const := const
  const_std _ := const (.const _)
  add := add
  neg h := unary (a := (-·)) h fun _ _ => .neg
  sub h g := binary (a := (· - ·)) h g fun _ _ _ => .sub
  sum h := by simpa only [← Finset.sum_apply] using sum' h
  sum' := sum'
  vanishes := vanishes
  normalize := normalize
  recover := by
    intro _ E _ _ b A f hf
    by_cases hz : Ev (A = 0)
    · exact (vanishes hf hz).mono fun he => by rw [he, smul_zero, smul_zero]
    · exact (ev_not.mpr hz).mono fun h => smul_inv_smul₀ h _
  clm := by
    intro _ E F _ _ _ _ b A B f hf L hL
    exact unary (a := L) hf fun _ _ h => h.clm_comp hL
  map hf L := unary (a := L) hf fun _ _ h => h.map L
  bilinear hf hg L := binary (a := fun x y => L x y) hf hg fun _ _ _ => .bilinear L
  prodMk hf hg := binary (a := Prod.mk) hf hg fun _ _ _ => .prodMk
  fst h := unary (a := Prod.fst) h fun _ _ => .fst
  snd h := unary (a := Prod.snd) h fun _ _ => .snd
  apply h i := unary (a := fun x => x i) h fun _ _ hu => hu.apply i
  pi := pi
  postcomp := by
    intro _ E F _ _ _ _ b A f hf g hg
    exact coeff_iff_patch.mpr ⟨hf.per.mono fun h => h.map g,
      fun s x hx => (patch hf s x hx).comp_left (hg (s.pt x))⟩
  ederiv hf i := ederivs hf [i]
  ederivs := ederivs
  divideWall := divideWall

/-! ## Scalar and matrix arithmetic -/

section

variable [RoughCore.Coefficient]

section

variable [HPeriod]

theorem coeff_smul {f : Hy (ESU → ℝ)} {g : Hy (ESU → E)}
    (hf : Coeff b A f) (hg : Coeff b B g) :
    Coeff b (A * B) (fun x => f x • g x) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

theorem coeff_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : Hy (ESU → R)} (hf : Coeff b A f) (hg : Coeff b B g) :
    Coeff b (A * B) (fun x => f x * g x) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ R)

theorem coeff_conj {a : Hy (ESU → ℂ)} (ha : Coeff b A a) :
    Coeff b A (fun x => conj (a x)) :=
  ha.map Complex.conjCLE.toContinuousLinearMap

variable {f : Hy (ESU → Matrix I J E)}

theorem entry (hf : Coeff b A f) (i j) : Coeff b A (fun x => f x i j) := by
  have h : Coeff (E := I → J → E) b A f := hf
  exact (h.apply i).apply j

theorem matrix (hf : ∀ i j, Coeff b A (fun x => f x i j)) : Coeff b A f := by
  change Coeff (E := I → J → E) b A f
  exact .pi fun i => .pi (hf i)

end

public theorem makeOperations : RoughCore.Operations where
  smul := coeff_smul
  rsmul hf v := coeff_smul (.const (v := v) (.abs .rfl)) hf
  cmul hf hg := hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℂ)
  mul := coeff_mul
  pow hf n := by
    induction n with
    | zero => simp only [pow_zero]; exact .const_std _
    | succ n ih => simp only [pow_succ]; exact coeff_mul ih hf
  ofReal hf := hf.map Complex.ofRealCLM
  «conj» := coeff_conj
  re ha := ha.map Complex.reCLM
  im ha := ha.map Complex.imCLM
  entry := entry
  matrix := matrix
  of_matrix hf := matrix hf
  transpose hf := matrix fun i j => entry hf j i
  conjTranspose hf := matrix fun i j => coeff_conj (entry hf j i)
  matrixMul hf hg := matrix fun i k => by
    simp only [Matrix.mul_apply]
    exact .sum fun j _ => coeff_mul (entry hf i j) (entry hg j k)
  mulVec hf hg := .pi fun i => by
    unfold Matrix.mulVec dotProduct
    exact .sum fun j _ => coeff_mul (entry hf i j) (hg.apply j)
  scalarMat := by
    intro _ I _ b A a ha
    exact ha.map (((scalarMat (I := I)).restrictScalars ℝ).toContinuousLinearMap)

end

/-! ## Geometric examples -/

section

variable [LocalGeoAPI] [HPeriod]

theorem of_time {f : Hy (ℝ → E)} (hp : Ev (Function.Periodic f Period.len))
    (hf : ∀ t : Hy ℝ, AllJetAt b A f t) :
    Coeff b A (fun x => f x.1) := by
  apply coeff_iff_patch.mpr
  refine ⟨hp.mono fun h p => h p.1, fun s x hx => ?_⟩
  have h8 : AllJetAt b 1 (fun _ => (8 : ℝ)) x := .const (.const _)
  have h : AllJetAt b 1 (fun y => 8 * y 0) x := by
    simpa only [mul_one] using h8.mul ((AllJetAt.id (patch_bd x hx)).apply 0)
  exact h.comp_left ((hf _).comp_add_left s.t)

theorem of_spatial {f : S3 → E} (hf : Cm S3 ∞ f) :
    Coeff b 1 (fun x => f x.2) := by
  apply coeff_iff_patch.mpr
  refine ⟨.of_forall (fun _ => rfl), fun s x hx => ?_⟩
  obtain ⟨q, hq⟩ := eventual_standard Set.finite_univ s.sp.plus (.of_forall trivial)
  let t : Patch := ⟨⟨q⟩, 0⟩
  have hc : ContDiff ℝ ∞ (fun y => f (t.pt y).2) :=
    cm_flat_iff.mp (hf.comp t.cd_pt.snd)
  have hj : AllJetAt b 1 (fun y => f (t.pt y).2) x :=
    .of_compact (isCompact_closedBall 0 (1/4)) (fun _ _ => hc.contDiffAt) (by simpa using hx)
  exact hj.congr (hq.mono fun he =>
    .of_forall fun y => show f (s.sp.pt (space y)) = f ((⟨q⟩ : SPatch).pt (space y)) by rw [← he])

variable [RoughCore.Coefficient]

theorem coord (i : Fin 4) : Coeff b 1 (fun p => p.2.val i) :=
  (of_spatial (b := b) sph.cm_incl).apply i

theorem coeff_z : Coeff b 1 ESU.z :=
  coord 3

theorem coeff_omegaV (i : Omega) : Coeff b 1 (omegaV i) := by
  apply Coeff.pi
  intro j
  cases i with
  | time => exact .const_std _
  | wall k =>
    simp only [omegaV]
    split_ifs
    · exact coeff_z
    · exact .zero
  | cross k l =>
    simp only [omegaV]
    apply Coeff.sub <;> split_ifs
    · exact coeff_z.ederiv k.succ
    · exact .zero
    · exact coeff_z.ederiv l.succ
    · exact .zero

end

/-! ## Coefficients of differential operators -/

section

variable [RoughCore.Coefficient] [RoughCore.Operations] [HPeriod]
    {f : Hy (ESU → E)} {v w : Hy (ESU → V 4)}

theorem coeff_der (hv : Coeff b A v) (hf : Coeff b B f) : Coeff b (A * B) (vfDer v f) := by
  unfold vfDer
  exact .sum fun i _ => (hv.apply i).smul (hf.ederiv i)

omit [RoughCore.Operations] in
theorem coeff_div (hv : Coeff b A v) : Coeff b A (vfDiv v) := by
  unfold vfDiv
  exact .sum fun i _ => (hv.apply i).ederiv i

theorem coeff_mom [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (hv : Coeff b A v) (hf : Coeff b B f) :
    Coeff b (A * B) (vfMom v f) := by
  have hd : Coeff b A (fun p => vfDiv v p / 2) := by
    simpa only [div_eq_mul_inv, mul_one] using
      (coeff_div hv).mul (.const_std ((2 : ℝ)⁻¹))
  unfold vfMom
  simpa only [one_mul] using (Coeff.const_std (-Complex.I)).cmul
    ((coeff_der hv hf).add (hd.smul hf))

theorem coeff_bracket (hv : Coeff b A v) (hw : Coeff b B w) :
    Coeff b (A * B) (vfBracket v w) := by
  have hc : Coeff b (A * B) (fun p => cross3 (space (v p)) (space (w p))) := by
    have hv' : Coeff b A (fun p => space (v p)) := .pi fun i => hv.apply i.succ
    have hw' : Coeff b B (fun p => space (w p)) := .pi fun i => hw.apply i.succ
    exact hv'.bilinear hw' cross3L
  have hc' : Coeff b (A * B) (fun p => vecT 0 (cross3 (space (v p)) (space (w p)))) :=
    .pi (by
      intro i
      cases i using Fin.cases with
      | zero => exact .zero
      | succ j => simp only [vecT_succ]; exact hc.apply j)
  unfold vfBracket
  refine .sub (.sub (coeff_der hv hw) ?_) ?_
  · simpa only [mul_comm] using coeff_der hw hv
  · simpa only [one_mul] using (Coeff.const_std (2 : ℝ)).smul hc'

end

/-! ## Clock

Clock has size the radius, but each derivative has size O(1).
-/

def tick (d : Bool) : ℤ := if d then 1 else -1

section

variable [Period]

def phaseFn (d : Bool) (c : ℂ) (p : ESU) : ℂ :=
  c * tchar (tick d) p.1

def velocity (d : Bool) (i : Fin 4) : ℂ :=
  if i = 0 then -Complex.I * tau (tick d) else 0

theorem velocity_bd (d : Bool) (i : Fin 4) : ‖velocity d i‖ ≤ Period.rad⁻¹ := by
  unfold velocity
  split_ifs
  · have h := abs_of_pos Period.rad_pos
    cases d <;> simp [tau, tick, h]
  · simpa using (inv_nonneg.mpr Period.rad_pos.le)

variable [TimeAPI] (d : Bool)

theorem cm_phaseFn (c : ℂ) : Cm ESU ∞ (phaseFn d c) :=
  ESU.cm_fst.postcomp (contDiff_const.mul (contDiff_tchar _))

theorem ed_phaseFn (c : ℂ) (i : Fin 4) :
    Ederiv i (phaseFn d c) = phaseFn d (c * velocity d i) := by
  funext ⟨t, x⟩
  have h : CmAt ESU 1 (phaseFn d c) (t, x) :=
    (cm_phaseFn d c).cmAt.of_le (by simp)
  cases i using Fin.cases with
  | zero =>
    rw [Ederiv_time h]
    simpa only [phaseFn, velocity, ↓reduceIte, mul_assoc] using
      ((tchar_deriv (tick d) t).const_mul c).deriv
  | succ i =>
    rw [Ederiv_space h]
    simp only [phaseFn, velocity, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul]
    exact frD_const ..

theorem eds_phaseFn (l : List (Fin 4)) (c : ℂ) (p : ESU) :
    ‖Ederivs l (phaseFn d c) p‖ ≤ ‖c‖ := by
  induction l using List.reverseRecOn generalizing c with
  | nil => simp [phaseFn]
  | append_singleton l i ih =>
    rw [show Ederivs (l ++ [i]) _ = Ederivs l (Ederiv i (phaseFn d c)) from frDs_snoc ..,
      ed_phaseFn]
    apply (ih _).trans
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((velocity_bd d i).trans (inv_le_one_of_one_le₀ Period.valid))

end

theorem coeff_phaseFn [HPeriod] [TimeAPI] (d : Bool) (c : Hy ℂ) (hc : Ev (‖c‖ ≤ A)) :
    Coeff b A (phaseFn d c) where
  per := .of_forall fun p => congrArg (c * ·) (periodic_tchar (tick d) p.1)
  cm _ := .of_forall ((cm_phaseFn d c).of_le (WithTop.coe_le_coe.mpr le_top))
  bound l p := .of_le (.of_forall (norm_nonneg _))
    (hc.mono fun hc' => (eds_phaseFn d l c p).trans hc')

public theorem makeVector [LocalGeoAPI] [TimeAPI] [RoughCore.Coefficient] [RoughCore.Operations] :
    RoughCore.Vector where
  der := coeff_der
  mom := coeff_mom
  div := coeff_div
  bracket := coeff_bracket
  of_spatial := of_spatial
  of_time := of_time
  coeff_frameV _ := .const_std _
  coeff_coord := coord
  coeff_z := coeff_z
  coeff_omegaV := coeff_omegaV
  coeff_clockFn d := coeff_phaseFn d Period.rad
    (.of_forall (by intro; simp [abs_of_pos Period.rad_pos]))
  coeff_ederiv_clockFn := by
    intro _ b d i
    change Coeff b 1 (Ederiv i (phaseFn d Period.rad))
    simp only [ed_phaseFn]
    refine coeff_phaseFn d _ (.of_forall ?_)
    intro
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Period.rad_pos]
    exact (mul_le_mul_of_nonneg_left (velocity_bd d i) Period.rad_pos.le).trans
      (mul_inv_cancel₀ Period.rad_pos.ne').le
  conj_clockFn d x := by cases d <;> simp [clockFn]

/-! ## Brackets

Explicitly, in components, the bracket has the familiar two directional
derivative terms plus the frame bracket with constant coefficients
`bracketE i j k`. We verify both the action on fields and the
behavior of divergence. Each identity is checked collecting the terms
from each pair of input components. For the divergence calculation note
that our frame directions have divergence zero.
-/

theorem cross_bracket (v w : V 4) (k : Fin 4) :
    -(2 * vecT 0 (cross3 (space v) (space w)) k) =
    ∑ i, ∑ j, bracketE i j k • (v i * w j) := by
  have expand (x : V 4) : space x =
      ∑ i, x i.succ • (Pi.single i 1 : V 3) := by
    funext i
    simp [space, Pi.single_apply]
  cases k using Fin.cases with
  | zero => simp [vecT_zero, bracketE_zero_right]
  | succ k =>
    rw [vecT_succ, ← cross3L_apply, expand v, expand w]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, Finset.sum_apply, cross3L_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [Fin.sum_univ_succ (n := 3), bracketE_zero_left, bracketE_zero_mid,
      zero_mul, Finset.sum_const_zero, zero_add, bracketE_succ, eps3]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {v w : ESU → V 4} {f : ESU → E} {p : ESU}

theorem vfDer_coord (hw : Cm ESU 1 w) (k : Fin 4) :
    vfDer v w p k = vfDer v (fun q => w q k) p := by
  simp only [vfDer, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg _ (frD_apply _ hw.cmAt k i).symm

theorem bracket_coord (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) (k : Fin 4) :
    (fun p => vfBracket v w p k) =
    fun p =>
      vfDer v (fun q => w q k) p - vfDer w (fun q => v q k) p +
      ∑ i, ∑ j, bracketE i j k • (v p i * w p j) := by
  funext p
  simp only [vfBracket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vfDer_coord hv, vfDer_coord hw]
  rw [sub_eq_add_neg _ (2 * _), cross_bracket]
  rfl

public theorem ed_cm (hf : Cm ESU 2 f) (i : Fin 4) : Cm ESU 1 (Ederiv i f) :=
  hf.frD ESU.isDFrame i (by norm_num)

public theorem down (hf : Cm ESU 2 f) : Cm ESU 1 f :=
  hf.of_le (by norm_num)

public theorem der_cm (hv : Cm ESU 1 v) (hf : Cm ESU 2 f) :
    Cm ESU 1 (vfDer v f) := by
  unfold vfDer
  exact .sum fun i _ => (hv.apply i).smul (ed_cm hf i)

public theorem div_cm (hv : Cm ESU 2 v) : Cm ESU 1 (vfDiv v) := by
  unfold vfDiv
  exact .sum fun i _ => ed_cm (hv.apply i) i

theorem cterm_cm (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) (i j k : Fin 4) :
    Cm ESU 1 (fun p => bracketE i j k • (v p i * w p j)) :=
  cm_const.smul ((hv.apply i).mul (hw.apply j))

public theorem bracket_cm (hv : Cm ESU 2 v) (hw : Cm ESU 2 w) :
    Cm ESU 1 (vfBracket v w) := by
  apply cm_pi.mpr
  intro k
  rw [bracket_coord (down hv) (down hw)]
  exact .add ((der_cm (down hv) (hw.apply k)).sub (der_cm (down hw) (hv.apply k)))
    (.sum fun i _ => .sum fun j _ => cterm_cm (down hv) (down hw) i j k)

/-- Reindex the terms for both bracket calculations. -/
theorem collect {G : Type} [AddCommGroup G] {a b d e : I → I → G} {c : I → I → I → G}
    (h : ∀ i j, a i j - b j i + ∑ k, c i j k = d i j - e j i) :
    ∑ k, ((∑ i, a i k) - (∑ j, b j k) + ∑ i, ∑ j, c i j k) =
      (∑ i, ∑ j, d i j) - (∑ j, ∑ i, e j i) := by
  have hc : (∑ k, ∑ i, ∑ j, c i j k) = ∑ i, ∑ j, ∑ k, c i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm, hc,
    show (∑ j, ∑ i, e j i) = ∑ i, ∑ j, e j i from Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, h]

/-- Differentiate a direction: exposes a sum over components. -/
theorem ed_der (hv : Cm ESU 1 v) (hf : Cm ESU 2 f) (i : Fin 4) :
    Ederiv i (vfDer v f) p =
      ∑ j, (Ederiv i (fun q => v q j) p • Ederiv j f p + v p j • Ederiv i (Ederiv j f) p) := by
  unfold vfDer
  refine (frD_sum _ (fun j _ => ((hv.apply j).smul (ed_cm hf j)).cmAt) i).trans ?_
  exact Finset.sum_congr rfl fun j _ => frD_smul _ (hv.apply j).cmAt (ed_cm hf j).cmAt i

theorem der_bracket (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) (hf : Cm ESU 2 f) :
    vfDer (vfBracket v w) f = vfDer v (vfDer w f) - vfDer w (vfDer v f) := by
  funext p
  rw [Pi.sub_apply, vfDer, vfDer.eq_def v (vfDer w f), vfDer.eq_def w (vfDer v f)]
  simp only [ed_der hv hf, ed_der hw hf, Finset.smul_sum]
  have hk (k) := congrFun (bracket_coord hv hw k) p
  simp only [hk, vfDer, sub_smul, add_smul, Finset.sum_smul]
  apply collect
  intro i j
  have hc : (∑ k, (bracketE i j k • (v p i * w p j)) • Ederiv k f p) =
      (v p i * w p j) • (Ederiv i (Ederiv j f) p - Ederiv j (Ederiv i f) p) := by
    rw [Ederiv_bracket hf.cmAt, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm (bracketE i j k), mul_smul]
  rw [hc]
  module

theorem ed_bracket (hv : Cm ESU 2 v) (hw : Cm ESU 2 w) (k : Fin 4) :
    Ederiv k (fun q => vfBracket v w q k) p =
      Ederiv k (vfDer v (fun q => w q k)) p - Ederiv k (vfDer w (fun q => v q k)) p +
      ∑ i, ∑ j, Ederiv k (fun q => bracketE i j k • (v q i * w q j)) p := by
  have hvw := der_cm (down hv) (hw.apply k)
  have hwv := der_cm (down hw) (hv.apply k)
  have hc (i) := Cm.sum (I := Finset.univ) (fun j _ => cterm_cm (down hv) (down hw) i j k)
  rw [bracket_coord (down hv) (down hw)]
  unfold Ederiv
  rw [frD_add _ (hvw.sub hwv).cmAt (Cm.sum (fun i _ => hc i)).cmAt,
    frD_sub _ hvw.cmAt hwv.cmAt, frD_sum _ (fun i _ => (hc i).cmAt)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    frD_sum _ (fun j _ => (cterm_cm (down hv) (down hw) i j k).cmAt) k)

theorem ed_div (hv : Cm ESU 2 v) (i : Fin 4) :
    Ederiv i (vfDiv v) p = ∑ j, Ederiv i (Ederiv j (fun q => v q j)) p :=
  frD_sum _ (fun j _ => (ed_cm (hv.apply j) j).cmAt) i

theorem ed_structure {a b : ESU → ℝ} (ha : Cm ESU 2 a) (hb : Cm ESU 2 b) (i j : Fin 4) :
    ∑ k, Ederiv k (fun q => bracketE i j k • (a q * b q)) p =
    b p * (Ederiv i (Ederiv j a) p - Ederiv j (Ederiv i a) p) +
      a p * (Ederiv i (Ederiv j b) p - Ederiv j (Ederiv i b) p) := by
  rw [Ederiv_bracket ha.cmAt, Ederiv_bracket hb.cmAt, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Ederiv
  rw [frD_const_smul _ (down (ha.mul hb)).cmAt, frD_mul _ (down ha).cmAt (down hb).cmAt]
  simp only [smul_eq_mul]
  ring

theorem div_bracket (hv : Cm ESU 2 v) (hw : Cm ESU 2 w) :
    vfDiv (vfBracket v w) = vfDer v (vfDiv w) - vfDer w (vfDiv v) := by
  funext p
  rw [Pi.sub_apply, vfDiv]
  simp only [ed_bracket hv hw]
  simp only [ed_der (down hv) (hw.apply _), ed_der (down hw) (hv.apply _)]
  simp only [vfDer, ed_div hv, ed_div hw, Finset.smul_sum]
  apply collect
  intro i j
  rw [ed_structure (hv.apply i) (hw.apply j)]
  simp only [smul_eq_mul]
  ring

/-! ## Tangency -/

theorem wall (ht : IsTangent v) (hp : ESU.z p = 0) :
    vfDer v ESU.z p = 0 :=
  ht p hp

/-- The components of a tangent field give the same direction
in intrinsic wall frame; this calculation needs no regularity. -/
theorem wall_dir (ht : IsTangent v) (x : BCyl) :
    jac BCyl ESU BCyl.embed x *ᵥ BCyl.frame x *ᵥ v (BCyl.embed x) =
    ESU.frame (BCyl.embed x) *ᵥ v (BCyl.embed x) := by
  have hg : S3.xyz (BCyl.embed x).2 = x.2.val := S3.xyz_equator _
  have hz : x.2.val ⬝ᵥ space (v (BCyl.embed x)) = 0 := by
    rw [dotProduct_comm]
    simpa only [Fin.sum_univ_succ (n := 3), Ederiv_z, hg, vecT_zero, mul_zero, zero_add,
      vecT_succ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, dotProduct, space]
      using ht _ (BCyl.z_embed x)
  rw [BCyl.jac_embed, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (BCyl.coframe x),
    BCyl.coframe_mul_frame, ESU.spatialBlock_mulVec, ← Matrix.mulVec_mulVec,
    S2.coframe_frame, hz, zero_smul, sub_zero, vecT_space]

theorem tangent_der (ht : IsTangent v) (hf : Cm ESU 1 f)
    (hz : ∀ p, ESU.z p = 0 → f p = 0) (hp : ESU.z p = 0) :
    vfDer v f p = 0 := by
  have : ∃ x, p = BCyl.embed x := by
    obtain ⟨u, hu⟩ := S3.exists_equator hp
    exact ⟨(p.1, u), Prod.ext rfl hu⟩
  obtain ⟨x, rfl⟩ := this
  have he : f ∘ BCyl.embed = fun _ => 0 :=
    funext fun y => hz _ (BCyl.z_embed y)
  unfold vfDer Ederiv
  rw [← mderiv_mulVec_fr, ← wall_dir ht,
    ← mderiv_comp x hf.cmAt (BCyl.cd_embed x), he, mderiv_const]
  rfl

theorem tangent_bracket (h : IsTangent v) (g : IsTangent w)
    (hv : Cm ESU 1 v) (hw : Cm ESU 1 w) :
    IsTangent (vfBracket v w) := by
  intro p hp
  change vfDer (vfBracket v w) ESU.z p = 0
  rw [der_bracket hv hw ESU.cm_z, Pi.sub_apply,
    tangent_der h (der_cm hw ESU.cm_z) (fun _ => wall g) hp,
    tangent_der g (der_cm hv ESU.cm_z) (fun _ => wall h) hp, sub_self]

theorem tangent_omega (i : Omega) : IsTangent (omegaV i) := by
  intro p hp
  cases i with
  | time => simp [omegaV, Ederiv_z]
  | wall i => simp [omegaV, hp]
  | cross i j =>
    simp only [omegaV, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sub_eq_zero.mpr (mul_comm ..)

/-! ## Generating all tangent vector fields

Write the spatial normal components as n_i = E_i(z). Tangency says
n·v vanishes on z = 0. After division, d = (n·v)/z, write each
spatial component using z² + ∑ n_i² = 1. The coefficients of wall
and cross generators are respectively z v_i + d n_i and n_i v_j.
-/

def normal (i : Fin 3) (p : ESU) : ℝ := Ederiv i.succ ESU.z p

theorem normal_id (p : ESU) : (∑ i, normal i p ^ 2) + ESU.z p ^ 2 = 1 := by
  have h := S3.sq_xyz_add_sq_z p.2
  rw [rad_sq, pow_two] at h
  simp only [normal, Ederiv_z, vecT_succ, Pi.neg_apply, neg_mul_neg, pow_two]
  exact h

def split (v : ESU → V 4) : Omega → ESU → ℝ
  | .time => fun p => v p 0
  | .wall i => fun p => ESU.z p * v p i.succ + normal i p * wallDiv (vfDer v ESU.z) p
  | .cross i j => fun p => normal i p * v p j.succ

theorem sum_omega (a : Omega → ℝ) :
    ∑ i, a i = a .time + ((∑ i, a (.wall i)) + ∑ i, ∑ j, a (.cross i j)) := by
  let e : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) ≃ Omega :=
    { toFun := Sum.elim (fun _ => .time) (Sum.elim .wall (fun p => .cross p.1 p.2))
      invFun
        | .time => .inl ()
        | .wall i => .inr (.inl i)
        | .cross i j => .inr (.inr (i, j))
      left_inv := by rintro (_ | (_ | _)) <;> rfl
      right_inv := by intro i; cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_unique]
  rfl

theorem sum_omega_space (a : Omega → ℝ) (p : ESU) (k : Fin 3) :
    ∑ i, a i * omegaV i p k.succ =
    a (.wall k) * ESU.z p +
      ((∑ i, a (.cross i k) * normal i p) - ∑ j, a (.cross k j) * normal j p) := by
  rw [sum_omega]
  simp only [omegaV, normal, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte,
    mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, zero_add]
  rw [Finset.sum_comm]
  simp

theorem split_eq (h : IsTangent v) (p : ESU) :
    v p = ∑ i, split v i p • omegaV i p := by
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  cases k using Fin.cases with
  | zero =>
    rw [sum_omega]
    simp [omegaV, split, Ne.symm (Fin.succ_ne_zero _)]
  | succ k =>
    rw [sum_omega_space]
    have h₁ :
        ∑ i, split v (.cross i k) p * normal i p = (∑ i, normal i p ^ 2) * v p k.succ := by
      rw [Finset.sum_mul]
      simp only [split]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h₂ :
        ∑ j, split v (.cross k j) p * normal j p =
        normal k p * (ESU.z p * wallDiv (vfDer v ESU.z) p) := by
      rw [show ESU.z p * _ = _ from smul_wallDiv (wall h), vfDer, Fin.sum_univ_succ (n := 3),
        Ederiv_z, vecT_zero, smul_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [h₁, h₂, split,
      show (∑ i, normal i p ^ 2) = 1 - ESU.z p ^ 2 from eq_sub_of_add_eq (normal_id p)]
    ring

public theorem makeTangency [RoughCore.Coefficient] [RoughCore.Operations] [RoughCore.Vector] :
    RoughCore.Tangency where
  vfDer_bracket := der_bracket
  vfDiv_bracket := div_bracket
  isTangent_omegaV := tangent_omega
  add h g p hp := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h p hp, g p hp, add_zero]
  smul h f p hp := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h p hp, mul_zero]
  wall h _ hp := wall h hp
  der h _ hf hz _ hp := tangent_der h hf hz hp
  bracket := tangent_bracket
  omega_split := by
    intro _ b A v hv ht
    refine ⟨split v, ?_, ht.mono fun h => split_eq h⟩
    have hz : Coeff b 1 ESU.z := RoughCore.Vector.coeff_z
    have hn (i) : Coeff b 1 (normal i) := hz.ederiv i.succ
    have hd : Coeff b A (wallDiv (vfDer v ESU.z)) :=
      (show Coeff b A (vfDer v ESU.z) by simpa only [mul_one] using hv.der hz).divideWall
        (ht.mono fun h _ => wall h)
    intro i
    cases i with
    | time => exact hv.apply 0
    | wall i =>
      simpa only [split, one_mul] using (hz.mul (hv.apply i.succ)).add ((hn i).mul hd)
    | cross i j =>
      simpa only [split, one_mul] using (hn i).mul (hv.apply j.succ)

end

/-! ## Vector fields as differential operators

Implementation of the physical-action part; divergence-corrected, Hermitian
convention `momOp`. Matrix identities can be computed on the columns, using
the action on waves repeatedly; no associativity issues.
-/

open MeasureTheory Filter Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff

sb_fix_matrix

namespace Momentum

variable {I J : Type}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v w : ESU → V 4} {f : ESU → E}

theorem ed_cont (h : Cm ESU 1 f) (i : Fin 4) : Continuous (Ederiv i f) :=
  (show Cm ESU 0 _ from h.frD ESU.isDFrame i (by norm_num)).continuous

theorem der_cont (hv : Continuous v) (hf : Cm ESU 1 f) : Continuous (vfDer v f) := by
  change Continuous (fun p => ∑ i, v p i • Ederiv i f p)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hv).smul (ed_cont hf i)

public theorem div_cont (h : Cm ESU 1 v) : Continuous (vfDiv v) := by
  unfold vfDiv
  exact continuous_finsetSum _ fun i _ => ed_cont (h.apply i) i

section
variable [Period]

theorem dsmul (c : ℝ) (v : ESU → V 4) :
    diffOp (I := I) (c • v) = c • diffOp v := by
  rw [diffOp_def, diffOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MatOp.smul_mul, ← LinearMap.map_smul_of_tower]
  congr 2
  funext p
  simp [Complex.real_smul]

theorem msmul (c : ℝ) (v : ESU → V 4) :
    momOp (I := I) (c • v) = c • momOp v := by
  rw [momOp, momOp, dsmul, MatOp.dag_rsmul, ← smul_sub, smul_comm]

variable [BaseAPI]

theorem dframe (i : Fin 4) : diffOp (I := I) (frameV i) = frameOp i := by
  rw [diffOp_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [frameV, ↓reduceIte, Complex.ofReal_one]
    rw [scalarOp_const, one_smul, MatOp.one_mul]
  · intro j _ hj
    simp only [frameV, ite_eq_right hj, Complex.ofReal_zero]
    rw [scalarOp_const, zero_smul, MatOp.zero_mul]

theorem mframe (i : Fin 4) : momOp (I := I) (frameV i) = (-Complex.I) • frameOp i := by
  rw [momOp, dframe, dag_frameOp]
  module

theorem der_per (hv : Per v) (hf : Per f) (g : Cm ESU 1 f) : Per (vfDer v f) := by
  intro p
  rw [vfDer, vfDer, hv]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hf.ederiv g i p)

variable [Fintype I] [Fintype J]

theorem ddag (hv : Per v) (h : Cm ESU 1 v) :
    (diffOp (I := I) v)† = - diffOp v - scalarOp (fun p => vfDiv v p) := by
  let a (i : Fin 4) (p : ESU) : ℂ := v p i
  have hd : (fun p => (vfDiv v p : ℂ)) = ∑ i, Ederiv i (a i) := by
    funext p
    rw [vfDiv, Complex.ofReal_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (frD_clm _ (h.apply i).cmAt Complex.ofRealCLM i).symm
  rw [hd, diffOp_def, MatOp.dag_sum, map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : Per (a i) := fun p => congrArg (fun u : V 4 => (u i : ℂ)) (hv p)
  have hc : Cm ESU 1 (a i) := (cm_const (y := Complex.ofRealCLM)).clm_apply (h.apply i)
  rw [MatOp.dag_mul, dag_frameOp, dag_scalarOp, MatOp.neg_mul,
    ← comm_frameOp_scalarOp hp hc]
  simp only [Complex.conj_ofReal, a]
  abel

theorem m_eq (hv : Per v) (h : Cm ESU 1 v) :
    momOp (I := I) v = (-Complex.I) • (diffOp v + scalarOp (fun p => (vfDiv v p : ℂ) / 2)) := by
  rw [momOp, ddag hv h,
    show (fun p => (vfDiv v p : ℂ) / 2) = (2 : ℂ)⁻¹ • (fun p => (vfDiv v p : ℂ)) by
      funext p; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul],
    map_smul]
  module

theorem d_coeff {f : ESU → Arr I} (h : Continuous v) (hf : Per f) (g : Cm ESU 1 f) :
    diffOp v (coeff f) = coeff (vfDer v f) := by
  have hu : Fits (full 1) (coeff f) := by
    simpa only [Nat.cast_one] using fits_full_coeff hf (n := 1) (by simpa using g)
  have hsum : vfDer v f = ∑ i, fun p => (v p i : ℂ) • Ederiv i f p := by
    funext p
    rw [vfDer, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm
  rw [diffOp_def, MatOp.sum_ap, hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : Continuous (fun p => (v p i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp h)
  have hm : MMaps (full 1) 1 (frameOp (I := I) i) := by
    simpa only [SobWt.zero, zero_add] using (mbd_frameOp (I := I) i 0).maps
  rw [(mmaps_scalarOp (memLp_cylVol hc)).mul_ap hm hu, ← coeff_Ederiv hf g,
    scalarOp_coeff (memLp_cylVol hc) (memLp_cylVol (ed_cont g i))]

theorem m_coeff {f : ESU → Arr I} (hv : Per v) (h : Cm ESU 1 v)
    (hf : Per f) (g : Cm ESU 1 f) :
    momOp v (coeff f) = coeff (vfMom v f) := by
  have hc : Continuous fun p => (vfDiv v p : ℂ) / 2 :=
    (Complex.continuous_ofReal.comp (div_cont h)).div_const _
  rw [m_eq hv h, MatOp.smul_ap, MatOp.add_ap, d_coeff h.continuous hf g,
    scalarOp_coeff (memLp_cylVol hc) (memLp_cylVol g.continuous),
    ← map_add, ← map_smul]
  apply congrArg
  funext p
  rw [vfMom, Pi.smul_apply, Pi.add_apply, ← Complex.coe_smul (vfDiv v p / 2)]
  simp

theorem wave2 (p : CIdx × I) : Cm ESU 2 (cWave p) :=
  (cm_cWave p).of_le (by decide)

theorem d_col (h : Continuous v) (p : CIdx × I) :
    (diffOp v).col p = coeff (vfDer v (cWave p)) := by
  rw [← MatOp.ap_unit, ← coeff_cWave, d_coeff h (CRep.wave p).per (down (wave2 p))]

theorem m_col (hv : Per v) (h : Cm ESU 1 v) (p : CIdx × I) :
    (momOp v).col p = coeff (vfMom v (cWave p)) := by
  rw [← MatOp.ap_unit, ← coeff_cWave, m_coeff hv h (CRep.wave p).per (down (wave2 p))]

theorem d_comm [RoughCore.Tangency] (hv : Per v) (h : Cm ESU 2 v)
    (hw : Per w) (g : Cm ESU 2 w) :
    diffOp (I := I) v ⊚ diffOp w - diffOp w ⊚ diffOp v = diffOp (vfBracket v w) := by
  refine MatOp.ext_col fun p => ?_
  have hp := (CRep.wave p).per
  have hc := wave2 p
  rw [MatOp.sub_col, MatOp.mul_col, MatOp.mul_col,
    d_col h.continuous, d_col g.continuous, d_col (bracket_cm h g).continuous,
    d_coeff h.continuous (der_per hw hp (down hc)) (der_cm (down g) hc),
    d_coeff g.continuous (der_per hv hp (down hc)) (der_cm (down h) hc),
    vfDer_bracket (down h) (down g) hc, map_sub]

theorem d_plus (hv : Per v) (h : Cm ESU 1 v) :
    diffOp (I := I) v + (diffOp v)† = - scalarOp (fun p => vfDiv v p) := by
  rw [ddag hv h]
  abel

theorem m_comm [RoughCore.Tangency] (hv : Per v) (h : Cm ESU 2 v)
    (hw : Per w) (g : Cm ESU 2 w) :
    momOp (I := I) v ⊚ momOp w - momOp w ⊚ momOp v = (-Complex.I) • momOp (vfBracket v w) := by
  let X := diffOp (I := I) v
  let Y := diffOp (I := I) w
  let Z := X ⊚ Y - Y ⊚ X
  -- Each Hermitian part multiplies by a scalar; thus they commute.
  have hp : (X + X†) ⊚ (Y + Y†) - (Y + Y†) ⊚ (X + X†) = 0 := by
    have hv' : Continuous (fun p => (vfDiv v p : ℂ)) :=
      Complex.continuous_ofReal.comp (div_cont (down h))
    have hw' : Continuous (fun p => (vfDiv w p : ℂ)) :=
      Complex.continuous_ofReal.comp (div_cont (down g))
    rw [d_plus hv (down h), d_plus hw (down g), MatOp.neg_mul, MatOp.mul_neg,
      MatOp.neg_mul, MatOp.mul_neg, neg_neg, neg_neg,
      scalarOp_mul_scalarOp (memLp_cylVol hv') (memLp_cylVol hw'),
      scalarOp_mul_scalarOp (memLp_cylVol hw') (memLp_cylVol hv'), sub_eq_zero]
    exact congrArg _ (funext fun _ => mul_comm _ _)
  have hk : (X - X†) ⊚ (Y - Y†) - (Y - Y†) ⊚ (X - X†) =
      (Z - Z†) + (Z - Z†) := by
    conv_rhs => rw [← sub_zero ((Z - Z†) + (Z - Z†)), ← hp]
    simp only [Z, MatOp.dag_sub, MatOp.dag_mul, MatOp.add_mul, MatOp.mul_add, MatOp.sub_mul,
      MatOp.mul_sub]
    abel
  rw [momOp, momOp, momOp, MatOp.smul_mul, MatOp.mul_smul, MatOp.smul_mul, MatOp.mul_smul,
    ← smul_sub, ← smul_sub, hk, show Z = _ from d_comm hv h hw g]
  module

omit [Period] [BaseAPI] in
theorem mom_cont {f : ESU → Arr I} (h : Cm ESU 1 v) (g : Cm ESU 1 f) :
    Continuous (vfMom v f) :=
  (continuous_const (y := -Complex.I)).smul ((der_cont h.continuous g).add
    (((div_cont h).div_const 2).smul g.continuous))

theorem matrix {a : ESU → Matrix J I ℂ} (hv : Per v) (h : Cm ESU 1 v)
    (ha : Per a) (g : Cm ESU 1 a) :
    momOp v ⊚ matrixOp a - matrixOp a ⊚ momOp v = (-Complex.I) • matrixOp (vfDer v a) := by
  refine MatOp.ext_col fun p => ?_
  have hc := down (wave2 p)
  let μ : Matrix J I ℂ →L[ℝ] Arr I →L[ℝ] Arr J :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))
  have hp : Per (fun x => a x *ᵥ cWave p x) := by
    intro x
    dsimp only
    rw [ha, (CRep.wave p).per]
  have hm : Cm ESU 1 (fun x => a x *ᵥ cWave p x) :=
    ((cm_const (y := μ)).clm_apply g).clm_apply hc
  rw [MatOp.sub_col, MatOp.mul_col, MatOp.mul_col, MatOp.smul_col, m_col hv h,
    matrixOp_col_wave, matrixOp_col_wave, m_coeff hv h hp hm,
    matrixOp_coeff (memLp_cylVol g.continuous) (memLp_cylVol (mom_cont h hc)),
    ← map_sub, ← map_smul]
  apply congrArg
  funext x
  have hd : vfDer v (fun x => a x *ᵥ cWave p x) x =
      vfDer v a x *ᵥ cWave p x + a x *ᵥ vfDer v (cWave p) x := by
    rw [vfDer, vfDer, vfDer, Matrix.sum_mulVec, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_add]
    exact congrArg (fun z => v x i • z) (frD_bilin g.cmAt hc.cmAt μ i)
  rw [Pi.sub_apply, Pi.smul_apply, vfMom, vfMom, hd,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_assoc, smul_add, add_sub_cancel_right]

theorem scalar {a : ESU → ℂ} (hv : Per v) (h : Cm ESU 1 v) (ha : Per a) (g : Cm ESU 1 a) :
    momOp (I := I) v ⊚ scalarOp a - scalarOp a ⊚ momOp v =
    (-Complex.I) • scalarOp (vfDer v a) := by
  let L : ℂ →L[ℝ] Matrix I I ℂ :=
    LinearMap.toContinuousLinearMap (scalarMat.restrictScalars ℝ)
  have hp : Per (fun x => L (a x)) := fun x => congrArg _ (ha x)
  have hd : vfDer v (fun x => L (a x)) = fun x => L (vfDer v a x) := by
    funext x
    rw [vfDer, vfDer, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg _ (frD_clm _ g.cmAt L i)
  have e := matrix hv h hp (cm_const.clm_apply g)
  rw [hd] at e
  exact e

end

/-! ## Expressing tangential momentum in finite generators -/

variable [Fintype I]

def gap (v : ESU → V 4) (a : Omega → ESU → ℝ) (x : ESU) : ℂ :=
  (-Complex.I / 2) * ((vfDiv v x - ∑ i, a i x * vfDiv (omegaV i) x : ℝ) : ℂ)

theorem split_fn {a : Omega → ESU → ℝ} (he : ∀ x, v x = ∑ i, a i x • omegaV i x)
    (f : ESU → Arr I) (x : ESU) :
    vfMom v f x = (∑ i, (a i x : ℂ) • vfMom (omegaV i) f x) + gap v a x • f x := by
  have hd : vfDer v f x = ∑ i, a i x • vfDer (omegaV i) f x := by
    simp only [vfDer, he, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum,
      smul_assoc]
    rw [Finset.sum_comm]
  let c (i) := vfDiv (omegaV i) x
  have hsum : (∑ i, (a i x : ℂ) • vfMom (omegaV i) f x) =
      (-Complex.I) • (vfDer v f x + ((∑ i, a i x * c i) / 2) • f x) := by
    rw [hd, Finset.sum_div, Finset.sum_smul, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vfMom, Complex.coe_smul, smul_comm, smul_add (a i x), smul_smul, ← mul_div_assoc]
  rw [hsum, vfMom, gap, ← Complex.coe_smul (vfDiv v x / 2),
    ← Complex.coe_smul ((∑ i, a i x * c i) / 2)]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, c]
  module

variable [BaseAPI]

theorem split_op [Period] (hv : Per v) (h : Cm ESU 1 v)
    {a : Omega → ESU → ℝ} (ha : ∀ i, Continuous (a i))
    (ho : ∀ i, Per (omegaV i) ∧ Cm ESU 1 (omegaV i))
    (he : ∀ x, v x = ∑ i, a i x • omegaV i x) :
    momOp (I := I) v =
      (∑ i, scalarOp (fun x => a i x) ⊚ omegaOp i) + scalarOp (gap v a) := by
  refine MatOp.ext_col fun p => ?_
  have hl (i : Omega) : (scalarOp (fun x => a i x) ⊚ omegaOp i).col p =
      coeff (fun x => (a i x : ℂ) • vfMom (omegaV i) (cWave p) x) := by
    rw [MatOp.mul_col, omegaOp, m_col (ho i).1 (ho i).2]
    exact scalarOp_coeff (memLp_cylVol (Complex.continuous_ofReal.comp (ha i)))
      (memLp_cylVol (mom_cont (ho i).2 (down (wave2 p))))
  rw [m_col hv h, MatOp.add_col, MatOp.sum_col, scalarOp_col]
  simp only [hl, ← map_sum, ← map_add]
  apply congrArg
  funext x
  rw [Pi.add_apply, Finset.sum_apply]
  exact split_fn he _ x

end Momentum

open Momentum

/-- Physical-action part of the interface. -/
public theorem makePhysical [BaseAPI] [RoughCore.Coefficient] [RoughCore.Operations]
    [RoughCore.Vector] [RoughCore.Tangency] : RoughCore.Physical where
  diffOp_frameV := dframe
  momOp_frameV := mframe
  diffOp_smul := dsmul
  momOp_smul := msmul
  dag_diffOp := ddag
  momOp_eq := m_eq
  diffOp_coeff := d_coeff
  momOp_coeff := m_coeff
  momOp_comm_matrixOp := Momentum.matrix
  momOp_comm_scalarOp := scalar
  momOp_comm := m_comm
  mom_split := by
    intro _ _ _ b A v hv ht
    obtain ⟨a, ha, he⟩ := hv.omega_split ht
    refine ⟨fun i x => a i x, gap v a, fun i => (ha i).ofReal, ?_, ?_⟩
    · have hs : Coeff b A (fun x => ∑ i, a i x * vfDiv (omegaV i) x) :=
        .sum fun i _ => by simpa only [mul_one] using (ha i).mul (RM.coeff_omegaV i).div
      simpa only [one_mul] using!
        (Coeff.const_std (-Complex.I / 2)).mul (hv.div.sub hs).ofReal
    · have hc : Ev (∀ i, Continuous (a i)) := eventually_all.mpr fun i => (ha i).cont
      have ho : Ev (∀ i, Per (omegaV i) ∧ Cm ESU 1 (omegaV i)) :=
        eventually_all.mpr fun i => by
          have h := RM.coeff_omegaV (b := b) i
          exact h.per.and (by simpa only [Nat.cast_one] using h.cm 1)
      have h : Ev (Cm ESU 1 v) := by simpa only [Nat.cast_one] using hv.cm 1
      filter_upwards [hv.per, h, hc, ho, he] with _ hp hc' using split_op hp hc'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl
