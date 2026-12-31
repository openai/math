module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Primitive estimates

Short integrations of conormal fields, by logarithmic reparametrization
of the integration variable along a conormal interval. Then the
specialization to vertical integration across a pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.Grow Ultra.JGrow

open Ultra _root_.Filter Topology _root_.Set MeasureTheory Cyl
open scoped _root_.ContDiff FastInstances FastInstances.Normed

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {A r : Hy ℝ} {x : Hy D}

private def mix (a c : ℝ) (t : ℝ) : ℝ := (c - a)*t + a

private lemma mix_mem (a c : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    mix a c t ∈ uIcc a c := by
  unfold mix
  rcases le_total a c with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [ht.1, ht.2]

variable {u v : Hy (D → ℝ)} {f : Hy (D → ℝ → E)}

lemma jet_pair {t : Hy E} (hx : ‖x‖ ≲[b] 1) (ht : ‖t‖ ≲[b] 1) :
    AllJetAt b 1 (fun z => z) (x,t) := by
  have hp : Ev (‖(x,t)‖ ≤ ‖x‖ + ‖t‖) := .of_forall (by
    intro
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  exact .id (by ugrow [hx,ht,hp])

lemma jet_integral (hx : ‖x‖ ≲[b] 1)
    (hu : AllJetAt b 1 u x) (hv : AllJetAt b 1 v x)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ uIcc (u x) (v x)) →
      AllJetAt b A (Function.uncurry f) (x,t)) :
    AllJetAt b A (fun y => ∫ t in u y..v y, f y t) x := by
  have hj : AllJetAt b (A * volume.real (Icc (0:ℝ) 1))
      (fun y => ∫ t in Icc (0:ℝ) 1, f y (mix (u y) (v y) t)) x := by
    refine AllJetAt.setIntegral_compact (.of_forall (by intro; exact isCompact_Icc)) ?_
    intro t ht
    have ht' : Ev (‖t‖ ≤ 1) := ht.mono fun h => (Real.norm_of_nonneg h.1).le.trans h.2
    have hi := jet_pair hx (show ‖t‖ ≲[b] 1 by ugrow [ht'])
    have hm : AllJetAt b 1 (fun z => mix (u z.1) (v z.1) z.2) (x,t) := by
      unfold mix
      jgrow [hi.fst.comp_left hu, hi.fst.comp_left hv, hi.snd]
    exact (hi.fst.prodMk hm).comp_left (hf _ (ht.mono fun h => mix_mem _ _ h))
  refine (((hv.sub hu).smul hj).mono (by show _ ≲[b] A; ugrow [])).congr (.of_forall (Eventually.of_forall fun y => ?_))
  dsimp only [mix]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_add]
  simp

lemma jet_exp_inv (hu : AllJetAt b (Real.exp (u x)) (fun y => Real.exp (u y)) x)
    (hc : u x ≲[b] 1) :
    AllJetAt b 1 u x := by
  have hj : AllJetAt b 1 (fun y => Real.exp (u y - u x)) x := by
    simp only [Real.exp_sub]
    jgrow [hu]
  have hk := jet_post hj (.of_forall (by simp)) (Real.contDiffAt_log.mpr one_ne_zero)
  simpa only [Real.log_exp, sub_add_cancel] using
    hk.add (.const (show ‖u x‖ ≲[b] 1 from by ugrow [hc]))

private lemma jet_arsinh_nonneg (hu : AllJetAt b (1 + |u x|) u x)
    (hc : Real.arsinh (u x) ≲[b] 1) (hp : Ev (0 ≤ u x)) :
    AllJetAt b 1 (fun y => Real.arsinh (u y)) x := by
  refine jet_exp_inv ?_ hc
  simp only [Real.exp_arsinh]
  have h : Ev (0 < 1 + u x ^ 2 ∧ 1 ≤ 1 + u x ^ 2 ∧ u x ^ 2 ≤ 1 + u x ^ 2) := .of_forall (by
    intro; exact ⟨by positivity, by simp [sq_nonneg], by simp⟩)
  have hj : AllJetAt b ((1 + |u x|)^2) (fun y => 1 + u y ^ 2) x := by jgrow [hu]
  have hs : Ev (1 ≤ √(1 + u x ^ 2)) := h.mono fun h => Real.one_le_sqrt.mpr h.2.1
  jgrow [hu, hp, hs, jet_sqrt hj (h.mono fun h => h.1) (by ugrow [h])]

lemma jet_arsinh (hu : AllJetAt b (1 + |u x|) u x)
    (hc : Real.arsinh (u x) ≲[b] 1) :
    AllJetAt b 1 (fun y => Real.arsinh (u y)) x := by
  by_cases hp : Ev (0 ≤ u x)
  · exact jet_arsinh_nonneg hu hc hp
  have hn := jet_arsinh_nonneg (b := b) (u := fun y => -u y) (x := x)
    (by simpa only [abs_neg] using hu.neg) (by simp only [Real.arsinh_neg]; ugrow [hc])
    ((ev_not.mpr hp).mono fun h => neg_nonneg.mpr (not_le.mp h).le)
  simpa only [Real.arsinh_neg, neg_neg] using hn.neg

private lemma exp_sizes (t : ℝ) :
    Real.exp t ≤ 2 * (1 + |Real.sinh t|) ∧ Real.exp (-t) ≤ 2 * (1 + |Real.sinh t|) := by
  have e := Real.sinh_eq t
  have he := le_abs_self (Real.sinh t)
  have he' := neg_le_abs (Real.sinh t)
  rcases le_total t 0 with h|h
  · constructor <;> linarith [Real.exp_le_one_iff.mpr h]
  · constructor <;> linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]

private lemma jet_sinh_pair (hr : Ev (0 < r))
    (hu : AllJetAt b 1 u x) :
    AllJetAt b (r + |r * Real.sinh (u x)|) (fun y => r * Real.sinh (u y)) x ∧
    AllJetAt b (r + |r * Real.sinh (u x)|) (fun y => r * Real.cosh (u y)) x := by
  have he : Ev (Real.exp (u x) ≤ 2 * (1 + |Real.sinh (u x)|) ∧
      Real.exp (-u x) ≤ 2 * (1 + |Real.sinh (u x)|)) := .of_forall (exp_sizes _)
  have he' : Ev (0 < Real.exp (u x) ∧ 0 < Real.exp (-u x)) :=
    .of_forall ⟨Real.exp_pos _, Real.exp_pos _⟩
  have hp := jet_exp (hu.sub (.const hu.val))
  have hn := jet_exp (hu.neg.sub (.const hu.neg.val))
  constructor
  · have hs : AllJetAt b (1 + |Real.sinh (u x)|)
        (fun y => (Real.exp (u y) - Real.exp (-u y))/2) x := by jgrow [hp,hn,he,he']
    simp only [← Real.sinh_eq] at hs
    jgrow [hs,hr]
  · simp only [Real.cosh_eq]
    jgrow [hp,hn,he,he',hr]

lemma abs_uIcc {a c t : ℝ} (h : t ∈ uIcc a c) : |t| ≤ |a| + |c| := by
  apply abs_le.mpr
  refine uIcc_subset_Icc ?_ ?_ h
  · exact abs_le.mp (le_add_of_nonneg_right (abs_nonneg _))
  · exact abs_le.mp (le_add_of_nonneg_left (abs_nonneg _))

private lemma sinh_integral {r : ℝ} (hr : 0 < r) (a c : ℝ) (g : ℝ → E) :
    ∫ t in a..c, g t = ∫ t in Real.arsinh (a/r)..Real.arsinh (c/r),
      (r * Real.cosh t) • g (r * Real.sinh t) := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := Real.arsinh (a/r)) (b := Real.arsinh (c/r)) (g := g)
    (f := fun t => r * Real.sinh t) (f' := fun t => r * Real.cosh t)
    (continuous_const.mul Real.continuous_sinh).continuousOn
    (fun t _ => (Real.hasDerivAt_sinh t).const_mul r)
    (fun t _ => mul_nonneg hr.le (Real.cosh_pos t).le)
  simpa only [Function.comp_apply, Real.sinh_arsinh, mul_div_cancel₀ _ hr.ne'] using h.symm

lemma jet_arsinh_div
    (hu : AllJetAt b (r + |u x|) u x) (hc : Real.arsinh (u x/r) ≲[b] 1) :
    AllJetAt b 1 (fun y => Real.arsinh (u y/r)) x :=
  jet_arsinh (by jgrow [hu]) hc
/-- Log-cost interval integral, with a plotting hypothesis on the
integrand. Its last variable is differentiated on scale `r + |t|`.
The joint-jet hypothesis is only along the interval at `x` itself. -/
lemma jet_log_integral (hr : Ev (0 < r)) (hx : ‖x‖ ≲[b] 1)
    (hu : AllJetAt b (r + |u x|) u x)
    (hv : AllJetAt b (r + |v x|) v x)
    (hcu : Real.arsinh (u x/r) ≲[b] 1)
    (hcv : Real.arsinh (v x/r) ≲[b] 1)
    (hf : ∀ (t : Hy (D × ℝ → ℝ)) (w : Hy ℝ),
      AllJetAt b 1 Prod.fst (x,w) →
      Ev (t (x,w) ∈ uIcc (u x) (v x)) →
      AllJetAt b (r + |t (x,w)|) t (x,w) →
        AllJetAt b (A / (r + |t (x,w)|)) (fun y => f y.1 (t y)) (x,w)) :
    AllJetAt b A (fun y => ∫ t in u y..v y, f y t) x := by
  refine (jet_integral (A := A) (f := fun y t => (r * Real.cosh t) • f y (r * Real.sinh t)) hx
    (jet_arsinh_div hu hcu) (jet_arsinh_div hv hcv) ?_).congr (hr.mono fun hr =>
      Eventually.of_forall fun y => sinh_integral hr _ _ _)
  intro w hw
  have ht : Ev (r * Real.sinh w ∈ uIcc (u x) (v x)) := (hw.and hr).mono fun h => by
    have hm : Monotone (fun t => r * Real.sinh t) :=
      fun _ _ h' => mul_le_mul_of_nonneg_left (Real.sinh_strictMono.monotone h') h.2.le
    simpa only [Real.sinh_arsinh, mul_div_cancel₀ _ h.2.ne'] using hm.mapsTo_uIcc h.1
  have hw' : Ev (|w| ≤ |Real.arsinh (u x/r)| + |Real.arsinh (v x/r)|) :=
    hw.mono fun h => abs_uIcc h
  have hi := jet_pair hx (show ‖w‖ ≲[b] 1 by ugrow [hw',hcu,hcv])
  obtain ⟨hs,hc⟩ := jet_sinh_pair hr hi.snd
  exact (hc.smul (hf _ w hi.fst ht hs)).mono (by ugrow [hr])

local notation "X" => V 4

def vprim (h : Half) (o : X → ℝ) (g : X → E) (z : X) : E :=
  ∫ t in o z..s h z, g (setS h z t)

lemma sp_setS (h : Half) (z : X) (u : ℝ) : sp (setS h z u) = sp z := by
  simp [setS]

variable {h : Hy Half} {z : Hy X} {σ t : Hy ℝ}

lemma vert_size (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Ev (0 < r ∧ r + |s h z| ≤ 4 * d r z ∧ d r z ≤ 3 * (r + |s h z|)) :=
  (hr.and hc).mono fun h₀ => by
    refine ⟨h₀.1, ?_, (d_le_s h₀.1 h z).trans ?_⟩
    · have : r ≤ d r z := (le_abs_self _).trans (r_le_d ..)
      linarith [h₀.2.thin h₀.1]
    · exact mul_le_mul_of_nonneg_left
        (by simpa only [abs_of_pos h₀.1] using soft_le r (s h z)) (by norm_num)

lemma set_size (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (ht : Ev (OnCone h r (setS h z t))) :
    Ev (0 < r ∧ r + |t| ≤ 4 * d r (setS h z t) ∧ d r (setS h z t) ≤ 3 * (r + |t|) ∧
      0 < R r z ∧ R r z ≤ 3 * R r (setS h z t) ∧ R r (setS h z t) ≤ 3 * R r z) := by
  have hv := vert_size hr ht
  simp only [s_setS] at hv
  refine ((hv.and hc).and ht).mono ?_
  rintro _ ⟨⟨⟨hr,h₁,h₂⟩,hc⟩,ht⟩
  refine ⟨hr,h₁,h₂,R_pos hr _,hc.radial.trans ?_,ht.radial.trans ?_⟩
  · nth_rw 1 [← ρ_setS h z t]
    exact mul_le_mul_of_nonneg_left (ρ_le_R ..) (by norm_num)
  · rw [ρ_setS]
    exact mul_le_mul_of_nonneg_left (ρ_le_R ..) (by norm_num)

lemma Looks.vertical {p : Hy (D → X)} (hp : Looks b r σ z p x)
    (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (ht : Ev (OnCone h r (setS h z (u x))))
    (hu : AllJetAt b (r + |u x|) u x) :
    Looks b r σ (setS h z (u x)) (fun y => setS h (p y) (u y)) x where
  center := hp.center.mono fun e => by rw [e]
  space := by simp only [sp_setS]; exact hp.space.mono (by ugrow [set_size hr hc ht])
  thin := (hu.mono (by ugrow [set_size hr hc ht])).congr (ht.mono fun ht =>
    Eventually.of_forall fun y => by simp only [tick_cone ht, s_setS])
  cross := by simp only [sp_setS]; exact hp.cross.mono (by ugrow [set_size hr hc ht])

lemma lens_zero (r σ : ℝ) (z : X) : (lens r σ z).go 0 = z := (lens r σ z).center

variable {o : Hy (X → ℝ)} {g : Hy (X → E)}

lemma thin_vprim (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (hs' : σ ≲[b] 1)
    (hc : Ev (OnCone h r z)) (ho : ThinAt b r σ (r + |o z|) o z)
    (hco : Real.arsinh (o z/r) ≲[b] 1) (hcs : Real.arsinh (s h z/r) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ uIcc (o z) (s h z)) →
      Ev (OnCone h r (setS h z t)) ∧
      ThinAt b r σ (A / d r (setS h z t)) g (setS h z t)) :
    ThinAt b r σ A (vprim h o g) z := by
  have hp := looks_lens hr hs' z
  refine jet_log_integral
    (u := fun y => o ((lens r σ z).go y))
    (v := fun y => s h ((lens r σ z).go y))
    (f := fun y t => g (setS h ((lens r σ z).go y) t))
    hr (show ‖(0:X)‖ ≲[b] 1 by ugrow []) ?_ ?_ ?_ ?_ ?_
  · simpa only [lens_zero] using ho.jet
  · simp only [lens_zero]
    exact (hp.normal hc).mono (by ugrow [vert_size hr hc])
  · simpa only [lens_zero] using hco
  · simpa only [lens_zero] using hcs
  · intro t w hi hw ht
    simp only [lens_zero] at hw
    obtain ⟨ht',hj⟩ := hg _ hw
    exact (hj.plot hr hs ((hp.compose (by exact .of_forall rfl) hi).vertical hr hc ht' ht)).mono
      (by ugrow [set_size hr hc ht'])

lemma thin_vertical (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (hs' : σ ≲[b] 1)
    (hc : Ev (OnCone h r z)) (ho : ThinAt b r σ (r + |o z|) o z)
    (ht : Ev (OnCone h r (setS h z (o z)))) (hg : ThinAt b r σ A g (setS h z (o z))) :
    ThinAt b r σ A (fun y => g (setS h y (o y))) z := by
  have hp := (looks_lens hr hs' z).vertical (u := fun y => o ((lens r σ z).go y)) hr hc
    (by simpa only [lens_zero] using ht) (by simpa only [lens_zero] using ho.jet)
  simp only [lens_zero] at hp
  exact hg.plot hr hs hp

lemma in_span (ht : Ev (t ∈ uIcc 0 (s h z))) : Ev (|t| ≤ |s h z|) :=
  ht.mono fun ht => by simpa only [abs_zero, zero_add] using abs_uIcc ht

lemma set_inner (hc : Ev (OnCone h r z)) (ht : Ev (|t| ≤ |s h z|)) :
    Ev (OnCone h r (setS h z t)) :=
  (hc.and ht).mono fun h => h.1.setS_mem h.2

lemma inner_d (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) (ht : Ev (|t| ≤ |s h z|)) :
    d r (setS h z t) ≲[b] d r z := by
  ugrow [ht,vert_size hr hc,set_size hr hc (set_inner hc ht)]

lemma Opens.vertical (hs : Opens b h r z σ) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (ht : Ev (|t| ≤ |s h z|)) : Opens b h r (setS h z t) σ where
  pos := hs.pos
  upper := hs.upper
  thick := by ugrow [hs.thick, inner_d b hr hc ht, set_size hr hc (set_inner hc ht)]
  axial := by simpa only [bearing_setS] using hs.axial

lemma thin_vprim_zero (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (hs' : σ ≲[b] 1)
    (hc : Ev (OnCone h r z)) (hcs : Real.arsinh (s h z/r) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) →
      ThinAt b r σ (A / d r (setS h z t)) g (setS h z t)) :
    ThinAt b r σ A (vprim h (fun _ => 0) g) z :=
  thin_vprim hr hs hs' hc Seen.zero
    (by simp only [zero_div, Real.arsinh_zero]; ugrow []) hcs
    (fun t ht => ⟨set_inner hc (in_span ht), hg t (in_span ht)⟩)

lemma germ_interval {T : Type*} [TopologicalSpace T] {x : T} {u v : T → ℝ}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    {P : T → ℝ → Prop}
    (hP : ∀ t ∈ uIcc (u x) (v x), ∀ᶠ y in 𝓝 (x,t), P y.1 y.2) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc (u y) (v y), P y t := by
  simp only [← segment_eq_uIcc, segment_eq_image', forall_mem_image] at hP ⊢
  have h : {x} ×ˢ Icc (0:ℝ) 1 ⊆ interior {y | P y.1 (u y.1 + y.2 • (v y.1 - u y.1))} := by
    rintro ⟨y,t⟩ ⟨rfl : y = x, ht⟩
    have h : ContinuousAt (fun a : T × ℝ => (a.1, u a.1 + a.2 • (v a.1 - u a.1))) (y,t) :=
      continuousAt_fst.prodMk
        ((hu.comp (x := (y,t)) continuousAt_fst).add (continuousAt_snd.smul
          ((hv.sub hu).comp (g := v-u) (x := (y,t)) continuousAt_fst)))
    exact mem_interior_iff_mem_nhds.mpr (h.eventually (hP ht))
  obtain ⟨U,V,hU,-,hx,hV,hUV⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc isOpen_interior h
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with y hy t ht
  exact (Subset.trans hUV interior_subset (show (y,t) ∈ U ×ˢ V from ⟨hy,hV ht⟩))

lemma continuous_setS (h : Half) : Continuous (fun y : X × ℝ => setS h y.1 y.2) := by
  unfold setS
  exact (continuous_snd.add (continuous_const.mul (continuous_ρ.comp continuous_fst))).tx
    (continuous_sp.comp continuous_fst)

section
variable {h : Half} {z : X} {g : X → E} {o : X → ℝ}

lemma vertical_path (ho : ContinuousAt o z) {P : X → Prop}
    (hp : ∀ t ∈ uIcc (o z) (s h z), ∀ᶠ y in 𝓝 (setS h z t), P y) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc (o y) (s h y), P (setS h y t) :=
  germ_interval ho (continuous_s h).continuousAt
    (fun t ht => (continuous_setS h).continuousAt.eventually (hp t ht))

lemma vertical_cd (ho : ContinuousAt o z) {n : ℕ∞ω} (hn : n ≠ ∞)
    (hg : ∀ t ∈ uIcc (o z) (s h z), ContDiffAt ℝ n g (setS h z t)) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc (o y) (s h y), ContDiffAt ℝ n g (setS h y t) :=
  vertical_path ho (fun t ht => (hg t ht).eventually hn)

omit [NormedSpace ℝ E] in
lemma vertical_integrable
    (hg : ∀ t ∈ uIcc (o z) (s h z), ContinuousAt g (setS h z t)) :
    IntervalIntegrable (fun t => g (setS h z t)) volume (o z) (s h z) :=
  ContinuousOn.intervalIntegrable fun t ht =>
    ((hg t ht).comp (deriv_setS ..).continuousAt).continuousWithinAt

variable [CompleteSpace E]

lemma vprim_pd
    (hg : ∀ t ∈ uIcc (o z) (s h z), ContDiffAt ℝ 1 g (setS h z t)) :
    vprim h o (pd 0 g) z = g z - g (setS h z (o z)) := by
  unfold vprim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (setS h z t)), setS_self]
  · intro t ht
    simpa only [s_setS,setS_setS] using vertical_deriv ((hg t ht).differentiableAt one_ne_zero) h
  · exact vertical_integrable fun t ht =>
      ((hg t ht).pd 0 (m := 0) (by simp)).continuousAt

lemma pd_vprim
    (ho : ∀ t, o (setS h z t) = o z)
    (hg : ∀ t ∈ uIcc (o z) (s h z), ContDiffAt ℝ 0 g (setS h z t))
    (hd : DifferentiableAt ℝ (vprim h o g) z) :
    pd 0 (vprim h o g) z = g z := by
  have hv := vertical_deriv hd h
  simp only [vprim, s_setS,setS_setS,ho] at hv
  have hc : ContDiffAt ℝ 0 (fun t => g (setS h z t)) (s h z) :=
    (hg _ right_mem_uIcc).comp _ (contDiffAt_zero.mpr
      ⟨_,univ_mem,fun _ _ => (deriv_setS ..).continuousAt.continuousWithinAt⟩)
  obtain ⟨U,hU,hcont⟩ := contDiffAt_zero.mp hc
  have he := hv.unique (intervalIntegral.integral_hasDerivAt_right
    (vertical_integrable fun t ht => (hg t ht).continuousAt)
    ((hcont.mono interior_subset).stronglyMeasurableAtFilter
      isOpen_interior _ (mem_interior_iff_mem_nhds.mpr hU))
    hc.continuousAt)
  simpa only [setS_self] using he

end

variable [CompleteSpace E]

lemma germ_vprim_pd (ho : Ev (ContinuousAt o z))
    (hg : ∀ t : Hy ℝ, Ev (t ∈ uIcc (o z) (s h z)) →
      Ev (ContDiffAt ℝ 1 g (setS h z t))) :
    Ev ((fun y => g y - g (setS h y (o y))) =ᶠ[𝓝 z] vprim h o (pd 0 g)) := by
  have h' : Ev (∀ t ∈ uIcc (o z) (s h z), ContDiffAt ℝ 1 g (setS h z t)) :=
    ev_forall.mpr fun t => ev_imp.mpr (hg t)
  exact (ho.and h').mono fun h₀ => (vertical_cd h₀.1 (by decide) h₀.2).mono
    (fun _ hy => (vprim_pd hy).symm)

lemma germ_pd_vprim (ho : Ev (ContinuousAt o z))
    (he : Ev (∀ᶠ y in 𝓝 z, ∀ t, o (setS h y t) = o y))
    (hg : ∀ t : Hy ℝ, Ev (t ∈ uIcc (o z) (s h z)) →
      Ev (ContDiffAt ℝ 0 g (setS h z t)))
    (hd : Ev (ContDiffAt ℝ 1 (vprim h o g) z)) :
    Ev (pd 0 (vprim h o g) =ᶠ[𝓝 z] g) := by
  have h' : Ev (∀ t ∈ uIcc (o z) (s h z), ContDiffAt ℝ 0 g (setS h z t)) :=
    ev_forall.mpr fun t => ev_imp.mpr (hg t)
  refine (((ho.and he).and hd).and h').mono ?_
  rintro _ ⟨⟨⟨ho,he⟩,hd⟩,hg⟩
  filter_upwards [he,hd.eventually (by decide),vertical_cd ho (by decide) hg] with y he hd hg
  exact pd_vprim he hg (hd.differentiableAt one_ne_zero)

/-- Subtract the vertically constant extension off the characteristic surface. -/
def jump (h : Half) (g : X → E) : X → E :=
  fun y => g y - g (setS h y 0)

lemma thin_jump (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (hs' : σ ≲[b] 1)
    (hc : Ev (OnCone h r z)) (hcs : Real.arsinh (s h z/r) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) →
      Ev (ContDiffAt ℝ 1 g (setS h z t)) ∧
      ThinAt b r σ (A / d r (setS h z t)) (pd 0 g) (setS h z t)) :
    ThinAt b r σ A (jump h g) z :=
  (thin_vprim_zero hr hs hs' hc hcs fun t ht => (hg t ht).2).congr
    (germ_vprim_pd (z := z) (.of_forall (by intro; exact continuousAt_const))
      (fun t ht => (hg t (in_span ht)).1))

lemma ax_jump (hr : Ev (0 < r)) (hs : Opens b h r z σ)
    (hc : Ev (OnCone h r z)) (hcs : Real.arsinh (s h z/r) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) →
      Ax b r A g (setS h z t)) :
    ThinAt b r σ (A * σ^2) (jump h g) z :=
  thin_jump hr hs.pos hs.upper hc hcs fun t ht =>
    ⟨(hg t ht).thin.cd hr 1,
      (hg t ht).derivative hr (set_inner hc ht) (hs.vertical hr hc ht)⟩

lemma reg_jump (hr : Ev (0 < r))
    (hc : Ev (OnCone h r z)) (hcs : Real.arsinh (s h z/r) ≲[b] 1)
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) →
      Reg b r A g (setS h z t)) :
    Thin b r (A * d r z / R r z) (jump h g) z :=
  thin_jump hr (.of_forall zero_lt_one) (by ugrow []) hc hcs fun t ht =>
    ⟨(hg t ht).cd hr 1,
      (((hg t ht).pd hr 0).thin hr).mono
        (by ugrow [inner_d b hr hc ht, set_size hr hc (set_inner hc ht), positive_d hr z])⟩

omit [CompleteSpace E] in
lemma pd_jump {h : Half} {z : X} {g : X → E}
    (hg : DifferentiableAt ℝ g z) (hj : DifferentiableAt ℝ (jump h g) z) :
    pd 0 (jump h g) z = pd 0 g z := by
  have hv := vertical_deriv hj h
  simp only [jump, setS_setS] at hv
  exact hv.unique ((vertical_deriv hg h).sub_const _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
