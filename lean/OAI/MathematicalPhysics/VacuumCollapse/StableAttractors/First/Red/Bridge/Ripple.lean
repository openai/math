module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Oscillatory estimates on a leg amplitude
A leg (or an assembly of legs and smoother terms as in RecipeRaw) is built
from operators of the form
`act A f x = ∫∫ f(x - t len(x) v) A(x,t,v) dv dt`.
This file treats such an amplitude abstractly.

* `Body`: continuous, support in bounded velocity, reads only comparable
  radii (and zero at the origin).
* `Ripple n r A a`: ordinary gauge estimates through n derivatives in x,v,
  size `a * t^r` and velocity support.
* `Glide`: both.
* `mark`: left symbol; `Ripple.marked` estimates it, of order `-r-1` in ξ.
  Fourier decay in v outside `t br(ξ) ≤ 1` trades for the cost of modulation
  and symbol seminorms.
* `Joint.marked_re`: for amplitude with t derivatives and odd t-zero part,
  the real part is of one lower order (the principal order is imaginary).
* `Body.op_diff`: Fourier inversion formula accounting for DSS kernel mask;
  remainder amplitude smooths (`Glide.tail`).
* `Glide.early`, `Glide.later`: short/long travel decomposition for a sup
  estimate.
* `Ripple.coeff_decay`: matrix coefficient bound on annuli, used for the
  actual (finite order) Sobolev bounds to follow.
* `Upgrade`, `Glide.upgrade`: Sobolev estimates with derivative gain.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open scoped EO Est Price

open Filter Topology MeasureTheory

open Torus

section

variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Finite ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cbd_of_sym {n : ℕ} {f : ℋ (E → F)} {a : ℋ ℝ}
    (hf : ∀ x : ℋ E, ordinary.Sym n f x (fun _ => 1) a) :
    ∃ b : ℋ ℝ, ordinary.Dom b a ∧ Ev (CBd n f b) := by
  refine Exists.elim (Gauge.Dom.underspill (G := ordinary) (p := fun c => CBd n f (c * |a|)) ?_)
    (fun c ⟨hc, h⟩ =>
      ⟨c * |a|, (hc.mul Gauge.Dom.refl.abs_left).congr_right (Ev.all (one_mul _)), h.mono (·.2)⟩)
  intro c hc hc'
  have hr : Ev (∀ x, CAt n f x) := Ev.forall_iff.mpr fun x => (hf x).uc n le_rfl
  have hb (w : List ι) (hw : w.length ≤ n) :
      Ev (∀ x, ‖pds w f x‖ ≤ c * |a|) := by
    refine Ev.forall_iff.mpr fun x => ?_
    have := (hf x).bound w (by exact_mod_cast hw)
    simp [List.map_const'] at this
    evt [hc', this.factor_big hc] with h g
    rwa [abs_of_pos (one_pos.trans_le h)] at g

  have hu : Ev (∀ w : List ι, w.length ≤ n → ∀ x, ‖pds w f x‖ ≤ c * |a|) := by
    exact (List.finite_length_le ι n).eventually_all.mpr hb
  evt [hr, hu]
  exact ⟨by simpa using contDiff_iff_contDiffAt.mpr hr, hu⟩

end

theorem dom_ft {n : ℕ} {f : ℋ (X 4 → ℂ)} {a : ℋ ℝ}
    (hf : ∀ v : ℋ (X 4), ordinary.Sym n f v (fun _ => 1) a)
    {s : Set (X 4)} (hs : IsCompact s) (hc : Ev (Function.support f ⊆ s))
    (ξ : ℋ (X 4)) :
    ordinary.Dom (ft f ξ) (a * (br ξ ^ n)⁻¹) := by
  obtain ⟨b, hb, h⟩ := cbd_of_sym hf
  obtain ⟨C, _, hC⟩ := norm_ft_decay 4 n
  apply (((hb.const_mul (volume.real s)).const_mul C).mul_right _).mono_left
  evt [h, hc]
  refine (hC h.reg ?_ ξ).trans (le_abs_self _)
  intro w hw

  have hcont := (h.pds (l := 0) w (by simpa)).continuous
  have hzero : ∀ v, v ∉ s → pds w f v = 0 := by
    intro v hv
    have he : f =ᶠ[𝓝 v] fun _ => 0 := (hs.isClosed.isOpen_compl.eventually_mem hv).mono
      fun _ hu => by_contra fun h => hu (hc h)
    simpa using pds_congr w he
  refine ⟨(hcont.continuousOn.integrableOn_compact hs).integrable_of_forall_notMem_eq_zero
    hzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    (fun v hv => by simp [hzero v hv]), ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono (hcont.norm.continuousOn.integrableOn_compact hs)
    (integrableOn_const hs.measure_lt_top.ne) (h.bound w hw)

theorem sym_ft {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] {n m : ℕ} {f : ℋ (E × X 4 → ℂ)}
    {a : ℋ ℝ} {c : ℋ (ι → ℝ)} {x : ℋ E}
    (ξ : ℋ (X 4))
    (hf : ∀ v : ℋ (X 4), ordinary.Sym (n+m) f (x, v) (Sum.elim c (fun _ => 1)) a)
    (hc : Ev (∀ᶠ z in 𝓝 x, Function.support (fun v => f (z, v)) ⊆ wide))
    (hu : UCAt n (fun z => ft (fun v => f (z, v)) ξ) x) :
    ordinary.Sym n (fun z => ft (fun v => f (z, v)) ξ) x c (a * (br ξ ^ m)⁻¹) := by
  refine ⟨hu, fun w hw _ => ?_⟩
  have hr : Ev (∀ v, CAt w.length f (x, v)) :=
    Ev.forall_iff.mpr fun v => (hf v).uc _ (by enat_omega)
  let g : ℋ (X 4 → ℂ) := fun v => pds (w.map Sum.inl) f (x, v)
  have hg : ordinary.Dom (ft g ξ) (a * (w.map c).prod * (br ξ ^ m)⁻¹) := by
    refine dom_ft (fun v => ?_) wide_cpt ?_ _
    · have := (hf v).pds (l := m) (w.map Sum.inl) (by rw [List.length_map]; enat_omega)
      simpa [Function.comp_def] using this.comp (f := fun t => (x, t)) (x := v)
        (c := fun _ => 1) (m := ⊤) (.prodMk (.const _) .id)
    · evt [hr, hc]
      intro v hv
      by_contra h
      apply hv
      dsimp [g]
      rw [← pds_left w (hr v), pds_congr w (g := fun _ => 0) _, pds_zero]
      exact hc.mono fun _ hz => by_contra fun he => h (hz he)
  refine (hg.congr_right (Ev.all (mul_right_comm ..))).congr ?_
  evt [hr, hc]
  rw [pds_param_ft w hr ⟨_, wide_cpt, hc⟩]
  simp_rw [fun v => pds_left w (hr v)]
  rfl

/-! ## Velocity-frequency estimate

Freeze the oscillatory factor at the base frequency. Parameter derivatives
then see smooth modulation with cost t per frequency derivative. Fourier
decay absorbs powers of t br ξ, also allowing vanishing order r at t=0.
-/

abbrev Signal := X 4 → ℝ → X 4 → ℝ

abbrev cost (x : X 4) (t : ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim (fun _ => (len x)⁻¹) (fun _ => t)

structure SignalOK (n : ℕ) (A : Signal) : Prop where
  reg {x} : x ≠ 0 → ∀ t v, CAt n (fun z : X 4 × ℝ × X 4 => A z.1 z.2.1 z.2.2) (x, t, v)
  vel {x t v} : t ∈ unitInterval → A x t v ≠ 0 → v ∈ wide

structure Ripple (n r : ℕ) (A : ℋ Signal) (a : ℋ ℝ) : Prop where
  ok : Ev (SignalOK n A)
  jet {x v : ℋ (X 4)} {t : ℋ ℝ} : Ev (x ≠ 0) → Ev (t ∈ unitInterval) → Ev (v ∈ wide) →
    ordinary.Sym n (fun z => A z.1 t z.2) (x, v) (cost x 1) (a * t^r)

def osc (A : Signal) (z : X 4 × X 4) (t : ℝ) : ℂ :=
  ∫ v in wide, wave (-(t • z.2)) v * A z.1 t v

def driftWave (t : ℝ) (ξ : X 4) (A : Signal) (p : (X 4 × X 4) × X 4) : ℂ :=
  wave (t • ξ - t • p.1.2) p.2 * A p.1.1 t p.2

section

variable {n r j : ℕ}

section

variable {A : Signal} {t : ℝ}

theorem SignalOK.lower (h : SignalOK n A) (hn : j ≤ n) : SignalOK j A where
  reg hx t v := (h.reg hx t v).lower (by exact_mod_cast hn)
  vel := h.vel

theorem driftWave_support (h : SignalOK n A) (ht : t ∈ unitInterval) (ξ z) :
    Function.support (fun v => driftWave t ξ A (z, v)) ⊆ wide := by
  intro v hv
  exact h.vel ht (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hv))

theorem driftWave_ft (h : SignalOK n A) (ht : t ∈ unitInterval) (ξ z) :
    osc A z t = ft (fun v => driftWave t ξ A (z, v)) (t•ξ) := by
  unfold ft
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := wide)]
  · simp [driftWave, ← mul_assoc, ← wave_add_left, sub_eq_add_neg, osc]
  · intro v hv
    exact by_contra fun he => hv (driftWave_support h ht ξ z (right_ne_zero_of_mul he))

theorem osc_reg (h : SignalOK n A) {z : X 4 × X 4} (hz : z.1 ≠ 0) (t : ℝ) :
    CAt n (Function.uncurry (osc A)) (z, t) := by
  unfold osc Function.uncurry
  refine (intJet_compact wide_cpt (fun v _ => ?_)).reg
  unfold Function.uncurry
  refine ContDiffAt.mul (contDiffAt_wave (by fun_prop) (by fun_prop)) ?_
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((h.reg hz t v).chain (x := ((z, t), v)) (f := fun q : ((X 4 × X 4) × ℝ) × X 4 =>
      (q.1.1.1, q.1.2, q.2)) (by est))

end

/- Projection bookkeeping -/

section

variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
    {k : ℕ∞} {x : ℋ (E × F)} {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)}

theorem fits_fst : ordinary.Fits k Prod.fst x (Sum.elim c d) c := by
  have h : ordinary.Fits k (fun z => z) x (Sum.elim c d) (Sum.elim c d) := .id
  exact .of_scaled (h.uc.clm (.fst ℝ E F)) fun i => h.scaled (.inl i)

theorem fits_snd : ordinary.Fits k Prod.snd x (Sum.elim c d) d := by
  have h : ordinary.Fits k (fun z => z) x (Sum.elim c d) (Sum.elim c d) := .id
  exact .of_scaled (h.uc.clm (.snd ℝ E F)) fun i => h.scaled (.inr i)

theorem drift_scale {p : ℋ ℝ} {x : ℋ E} :
    ordinary.Drift k (fun z : E => p • z) x (fun _ => p) 1 := by
  refine .of_linear (p • ContinuousLinearMap.id ℝ E) (fun i => ?_)
  simpa using (Gauge.Dom.refl (G := ordinary) (a := p)).smul
    (Gauge.Dom.const (axis E i))

end

theorem drift_id {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] {k : ℕ∞} {x : ℋ E} :
    ordinary.Drift k (fun z => z) x (fun _ => 1) 1 := by
  simpa using drift_scale (k := k) (p := 1) (x := x)

section

variable {A : ℋ Signal} {a t : ℋ ℝ} {x ξ : ℋ (X 4)}

theorem Ripple.drift (h : Ripple n r A a) (hx : Ev (x ≠ 0)) (ht : Ev (t ∈ unitInterval))
    (v : ℋ (X 4)) :
    ordinary.Sym n (driftWave t ξ A) ((x, ξ), v)
      (Sum.elim (cost x t) (fun _ => 1)) (a * t^r) := by
  by_cases hv : Ev (v ∈ wide)
  swap
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hv, h.ok, ht] with hv h ht
    filter_upwards [continuous_snd.continuousAt.eventually
      (wide_cpt.isClosed.isOpen_compl.eventually_mem hv)] with p hp
    exact by_contra fun he => hp (driftWave_support h ht ξ p.1 he)
  let z : ℋ ((X 4 × X 4) × X 4) := ((x, ξ), v)
  let c : ℋ _ := Sum.elim (cost x t) (fun _ : Fin 4 => (1 : ℝ))
  have hf : ordinary.Fits n Prod.fst z c (cost x t) := fits_fst
  have hs : ordinary.Fits n Prod.snd z c (fun _ => 1) := fits_snd
  have h₁ := (h.jet hx ht hv).comp (f := fun p => (p.1.1, p.2)) (x := z)
    ((fits_fst.comp hf).prodMk hs)
  have hd : ordinary.Drift n (fun p => t • ξ - t • p.1.2) z c 1 :=
    .sub (.const _) (drift_scale.comp (fits_snd.comp hf))
  have hw : ordinary.Sym n (fun p => wave (t • ξ - t • p.1.2) p.2) z c 1 :=
    (hd.prodMk (drift_id.comp hs)).smooth
      (g := fun p => wave p.1 p.2) (fun _ _ => contDiffAt_wave (by fun_prop) (by fun_prop))
      (.of_compact ((isCompact_singleton (x := (0 : X 4))).prod wide_cpt)
        (hv.mono fun hv => ⟨by simp [z], hv⟩))
  simpa only [one_mul] using! hw.mul (h₁.clm Complex.ofRealCLM)

theorem Ripple.slice (h : Ripple n r A a) (hx : Ev (x ≠ 0)) (ht : Ev (t ∈ unitInterval))
    {m} (hj : j + m ≤ n) :
    ordinary.Sym j (fun z => osc A z t) (x, ξ) (cost x t)
      (a * t^r * (br (t•ξ)^m)⁻¹) := by
  have he : Ev (∀ z, osc A z t =
      ft (fun v => driftWave t ξ A (z, v)) (t•ξ)) :=
    (h.ok.and ht).mono fun e => driftWave_ft e.1 e.2 ξ
  refine (sym_ft (t•ξ) (fun v => (h.drift hx ht v).lower (by exact_mod_cast hj)) ?_ ?_).congr
    (he.mono fun e => .of_forall e)
  · exact (h.ok.and ht).mono fun e => .of_forall (driftWave_support e.1 e.2 ξ)
  · intro l hl
    evt [he, h.ok, hx] with he h hx
    simp_rw [← he]
    exact ((osc_reg h (z := (x, ξ)) hx t).chain (f := fun z => (z, t)) (x := (x, ξ)) (by est)).lower
      (by enat_omega)

theorem br_small {t : ℝ} (ht : t ∈ unitInterval) (ξ : X 4) :
    t ≤ br (t•ξ) * (br ξ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (br_pos _)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_br, sq_br, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  nlinarith [ht.1, ht.2]

theorem Ripple.wave (h : Ripple n r A a) (hx : Ev (x ≠ 0)) (ht : Ev (t ∈ unitInterval))
    (hj : j+j+r+2 ≤ n) :
    ordinary.Sym j (fun z => osc A z t) (x, ξ) (cost x (br ξ)⁻¹)
      (a * (br ξ ^ r)⁻¹ * (br (t•ξ)^2)⁻¹) := by
  refine ⟨(h.slice (m := 0) hx ht (by omega)).uc, fun w hw _ => ?_⟩
  have hd : ordinary.Dom t (br (t•ξ) * (br ξ)⁻¹) :=
    .of_le (ht.mono fun ht => by
      rw [Real.norm_of_nonneg ht.1]; exact (br_small ht ξ).trans (le_abs_self _))
  have hc (i) : ordinary.Dom (cost x t i) (br (t•ξ) * cost x (br ξ)⁻¹ i) := by
    cases i
    · refine .of_le (.all ?_)
      intro
      rw [Real.norm_eq_abs, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) ((le_brR ..).trans (le_abs_self _))
    · exact hd
  have hm := h.slice (j := j) (m := w.length+r+2) (ξ := ξ) hx ht (by norm_cast at hw; omega)
  refine (((hm.cost hc).mono (((hd.pow r).mul_left a).mul_right _)).bound w hw).congr_right (.all ?_)
  intro
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, mul_pow, inv_pow, pow_add, pow_add]
  field_simp

private theorem ripple_integral (ξ : X 4) :
    (∫ t in unitInterval, (br (t•ξ)^2)⁻¹) ≤ 4 * (br ξ)⁻¹ := by
  let b := br ξ
  have hb : 0 < b := by positivity
  unfold unitInterval
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hp {t : ℝ} (ht : t ∈ Set.uIcc 0 1) : 0 < 1+t*b := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have := ht.1
    positivity
  have hi : IntervalIntegrable (fun t => 4 / (1+t*b)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := exact fun t ht => (pow_pos (hp ht) _).ne')
  have hd : ∀ t ∈ Set.uIcc 0 1, HasDerivAt (fun t => 4*t/(1+t*b)) (4 / (1+t*b)^2) t := by
    intro t ht
    convert! ((hasDerivAt_id' t).const_mul 4).div
      (((hasDerivAt_id' t).mul_const b).const_add 1) (hp ht).ne' using 1
    ring
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop (disch := intro; positivity)) ..) hi ?_)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    change _ ≤ 4 * b⁻¹
    price only [hb]
  · intro t ht
    have h₁ : 1 ≤ br (t•ξ) := le_brR ..
    have h₂ : 1+t*b ≤ 2*br (t•ξ) := by
      price only [h₁, hb, show t ≤ br (t•ξ) * b⁻¹ from br_small ht ξ]
    have h := hp (t := t) (by rwa [Set.uIcc_of_le zero_le_one])
    field_simp
    linarith only [pow_le_pow_left₀ h.le h₂ 2]

theorem Ripple.marked (h : Ripple n r A a) (hx : Ev (x ≠ 0))
    (hj : j+j+r+2 ≤ n) :
    ordinary.Sym j (mark A) (x, ξ) (cost x (br ξ)⁻¹)
      (a * (br ξ ^ (r+1))⁻¹) := by
  refine Gauge.sym_integral_of_jet_on (f := osc A) (μ := volume.restrict unitInterval)
    (p := fun t => t ∈ unitInterval)
    (a := fun t => a * (br ξ ^ r)⁻¹ * (br (t•ξ)^2)⁻¹)
    ?_ (.all (ae_restrict_mem measurableSet_Icc)) ?_ (fun _ ht => h.wave hx ht hj)
  · intro l hl
    evt [h.ok, hx] with h hx
    exact intJet_compact isCompact_Icc (fun t _ => (osc_reg h hx t).lower (by enat_omega))
  · refine ⟨.all ((Continuous.continuousOn (by fun_prop (disch := intro; positivity))).integrableOn_compact
      isCompact_Icc), .of_const (C := 4) (.all ?_)⟩
    intro
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
      abs_of_pos (br_pos _), integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (ripple_integral ξ) (by positivity)).trans
      (le_of_eq (by rw [pow_succ, mul_inv]; ring))

/-! ## Principal cancellation -/
theorem shift_sym {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f : ℋ (E → F)} {x y : ℋ E} {c : ℋ (ι → ℝ)}
    (h : ordinary.Sym k f x c a) (he : Ev (y = x)) :
    ordinary.Sym k f y c a where
  uc n hn := by evt [he, h.uc n hn] with he hr; rwa [he]
  bound w hw _ := (h.bound w hw).congr (he.mono fun he => by rw [he])

theorem sym_path_diff {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f : ℋ (E × ℝ → F)} {x : ℋ E} {c : ℋ (ι → ℝ)}
    (h : ∀ s : ℋ ℝ, Ev (s ∈ segment ℝ 0 t) →
      ordinary.Sym (k+1) f (x, s) (Sum.elim c (fun _ => 1)) a) :
    ordinary.Sym k (fun z => f (z, t) - f (z, 0)) x c (a*t) := by
  refine Gauge.sym_comp_sub (a := fun z => (z, t)) (b := fun z => (z, 0))
    (e := Sum.elim (fun _ => 0) (fun _ => t))
    (g := f) (d := Sum.elim c (fun _ => 1)) (s := a) ?_ (.prodMk .id (.const _))
    (.prodMk .id (.const _)) ?_ ?_
  · intro y hy
    have he : Ev (y = (x, y.2) ∧ y.2 ∈ segment ℝ 0 t) := by
      evt [hy]
      rcases hy with ⟨a, b, ha, hb, hab, e⟩
      rw [← e]
      exact ⟨Prod.ext (by simp [← add_smul, hab]) rfl, a, b, ha, hb, hab, rfl⟩
    exact (shift_sym (h y.2 (he.mono (·.2))) (he.mono (·.1))).drift
  · rintro (i|i)
    · simp only [Prod.mk_sub_mk, sub_self, sub_zero, Axes.coord_inl, map_zero]
      exact .zero
    · simp only [Prod.mk_sub_mk, sub_self, sub_zero, Axes.coord_inr, Axes.coord_real]
      exact .const .refl
  · rintro (i|i)
    · simp only [Sum.elim_inl, zero_mul]; exact .zero
    · simp only [Sum.elim_inr, mul_one]; exact Gauge.Dom.refl.congr (Ev.all (mul_comm ..))

abbrev unroll (A : Signal) (p : (X 4 × X 4) × ℝ) := A p.1.1 p.2 p.1.2

structure Joint (n : ℕ) (A : ℋ Signal) (a : ℋ ℝ) : Prop where
  ok : Ev (SignalOK n A)
  jet {x v : ℋ (X 4)} {t : ℋ ℝ} : Ev (x ≠ 0) → Ev (t ∈ unitInterval) → Ev (v ∈ wide) →
    ordinary.Sym n (unroll A) ((x, v), t) (Sum.elim (cost x 1) (fun _ => 1)) a

theorem Joint.ripple (h : Joint n A a) : Ripple n 0 A a where
  ok := h.ok
  jet {x v t} hx ht hv := by
    simpa using! (h.jet hx ht hv).comp (x := (x, v)) (f := fun z => (z, t)) (m := ⊤)
      (.prodMk .id (.const _))

section

variable {A B : Signal} {x ξ : X 4}

theorem SignalOK.sub (h : SignalOK n A) (h' : SignalOK n B) :
    SignalOK n (A-B) where
  reg hx t v := (h.reg hx t v).sub (h'.reg hx t v)
  vel {y t v} ht hn := by
    by_cases ha : A y t v = 0
    · exact h'.vel (x := y) ht (fun hb => hn (by simp [ha, hb]))
    · exact h.vel ht ha

theorem SignalOK.osc_ft (h : SignalOK n A) {t} (ht : t ∈ unitInterval) :
    osc A (x, ξ) t = ft (fun v => A x t v) (t•ξ) := by
  simpa [driftWave] using driftWave_ft h ht ξ (x, ξ)

theorem SignalOK.int (h : SignalOK n A) (hx : x ≠ 0) {t} (ht : t ∈ unitInterval) :
    Integrable (fun v => (A x t v : ℂ)) := by
  have hc : Continuous (fun v => A x t v) := continuous_iff_continuousAt.mpr
    fun v => (h.reg hx t v).continuousAt.comp
      (f := fun v => (x, t, v)) (by fun_prop)
  exact (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact wide_cpt fun _ hv => h.vel ht
      (Complex.ofReal_ne_zero.mp hv))

theorem SignalOK.osc_int (h : SignalOK n A) (hx : x ≠ 0) :
    IntegrableOn (osc A (x, ξ)) unitInterval := by
  suffices Continuous (osc A (x, ξ)) from this.continuousOn.integrableOn_compact isCompact_Icc
  exact continuous_iff_continuousAt.mpr fun t =>
    (osc_reg h (z := (x, ξ)) hx t).continuousAt.comp (f := fun t => ((x, ξ), t)) (by fun_prop)

theorem SignalOK.mark_sub (h : SignalOK n A) (h' : SignalOK n B) (hx : x ≠ 0) :
    mark (A-B) (x, ξ) = mark A (x, ξ) - mark B (x, ξ) := by
  change (∫ t in unitInterval, osc (A-B) (x, ξ) t) = (∫ t in unitInterval, osc A (x, ξ) t) -
    (∫ t in unitInterval, osc B (x, ξ) t)
  rw [← integral_sub (h.osc_int hx) (h'.osc_int hx)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [(h.sub h').osc_ft ht, h.osc_ft ht, h'.osc_ft ht]
  simp [ft_sub (h.int hx ht) (h'.int hx ht)]

open scoped ComplexConjugate

theorem mark_conj (A : Signal) (x ξ) :
    mark A (x, -ξ) = conj (mark A (x, ξ)) := by
  simp only [smul_neg, neg_neg, map_mul, Complex.conj_ofReal, mark, ← integral_conj, conj_wave]

theorem SignalOK.odd (h : SignalOK n A)
    (ho : ∀ t v, A x t (-v) = -A x t v) :
    (mark A (x, ξ)).re = 0 := by
  have he : conj (mark A (x, ξ)) = -mark A (x, ξ) := by
    rw [← mark_conj]
    change (∫ t in unitInterval, osc A (x, -ξ) t) = -∫ t in unitInterval, osc A (x, ξ) t
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [h.osc_ft ht, h.osc_ft ht, smul_neg]
    have := congrFun (ft_reflect (fun v => (A x t v : ℂ))) (t•ξ)
    simpa [ho, ft, integral_neg] using this.symm
  price only [show (mark A (x, ξ)).re = -(mark A (x, ξ)).re from congrArg Complex.re he]

def snap (A : Signal) (x : X 4) (_ : ℝ) := A x 0

theorem SignalOK.snapshot (h : SignalOK n A) : SignalOK n (snap A) where
  reg {x} hx t v := (h.reg hx 0 v).chain
    (f := fun z => (z.1, 0, z.2.2)) (x := (x, t, v)) (by est)
  vel _ := h.vel (Set.left_mem_Icc.mpr zero_le_one)

end

theorem Joint.diff (h : Joint n A a) (hj : j + 1 ≤ n) :
    Ripple j 1 (A - snap A) a where
  ok := h.ok.mono fun h => (h.sub h.snapshot).lower (by omega)
  jet {x v t} hx ht hv := by
    simp only [pow_one]
    refine sym_path_diff (f := unroll A) (fun s hs => (h.jet hx ?_ hv).lower (by enat_omega))
    evt [ht, hs]
    exact (convex_Icc 0 1).segment_subset (Set.left_mem_Icc.mpr zero_le_one) ht hs

theorem Joint.marked_re (h : Joint n A a) (hx : Ev (x ≠ 0))
    (ho : Ev (∀ᶠ y in 𝓝 x, ∀ v, A y 0 (-v) = -A y 0 v))
    (hj : j+j+4 ≤ n) :
    ordinary.Sym j (fun z => (mark A z).re) (x, ξ) (cost x (br ξ)⁻¹)
      (a * (br ξ ^ 2)⁻¹) := by
  refine (((h.diff (j := n-1) (by omega)).marked (j := j) (ξ := ξ) hx (by omega)).clm
    Complex.reCLM).congr ?_
  evt [hx, ho, h.ok] with hx ho h
  filter_upwards [continuous_fst.continuousAt.eventually ((eventually_ne_nhds hx).and ho)]
  rintro ⟨y, z⟩ ⟨hy, hoy⟩
  rw [h.mark_sub h.snapshot hy]
  have : (mark (snap A) (y, z)).re = 0 := h.snapshot.odd (fun _ => hoy)
  simp [this]

end

/-! ## The integral operator -/

abbrev fog : Measure (ℝ × X 4) :=
  (volume.restrict unitInterval).prod (volume.restrict wide)

abbrev land := unitInterval ×ˢ wide

theorem fog_eq : fog = (volume.prod volume).restrict land := Measure.prod_restrict ..

theorem land_cpt : IsCompact land := isCompact_Icc.prod wide_cpt

theorem fog_mem : ∀ᵐ p ∂fog, p ∈ land :=
  fog_eq ▸ ae_restrict_mem land_cpt.measurableSet

section

variable {F : Type} [NormedAddCommGroup F]

theorem fog_integrable {f : ℝ × X 4 → F} (hf : ContinuousOn f land) :
    Integrable f fog :=
  fog_eq ▸ hf.integrableOn_compact land_cpt

variable [NormedSpace ℝ F]

structure Body (A : X 4 → ℝ → X 4 → F) : Prop where
  cont {x} : x ≠ 0 → ∀ t v, CAt 0
    (fun z : X 4 × ℝ × X 4 => A z.1 z.2.1 z.2.2) (x, t, v)
  zero (t v) : A 0 t v = 0
  reach {x t v} : t ∈ unitInterval → A x t v ≠ 0 → RangeOK x t v

variable {A : X 4 → ℝ → X 4 → F}

theorem Body.origin (h : Body A) (f) : act A f 0 = 0 := by simp [act, h.zero]

abbrev Soft (f : X 4 → F) := ∀ x, x ≠ 0 → CAt 0 f x

variable {f g : X 4 → ℝ}

theorem Body.plugged (h : Body A) (hf : Soft f) {x} (hx : x ≠ 0) :
    ∃ g : X 4 → ℝ, (∀ z, CAt 0 g z) ∧ ∀ᶠ y in 𝓝 x, ∀ p ∈ land,
      f (foot y p.1 p.2) • A y p.1 p.2 = g (foot y p.1 p.2) • A y p.1 p.2 := by
  obtain ⟨g, hg, he⟩ := plug hf hx
  refine ⟨g, hg, ?_⟩
  filter_upwards [he] with y hy p hp
  by_cases ha : A y p.1 p.2 = 0
  · simp [ha]
  rw [hy _ (h.reach hp.1 ha).lower]

theorem Body.carries_reg (h : Body A) (hf : ∀ z, CAt 0 f z) {x} (hx : x ≠ 0) (p) :
    CAt 0 (fun z : X 4 × ℝ × X 4 => f (foot z.1 z.2.1 z.2.2) • A z.1 z.2.1 z.2.2) (x, p) := by
  have hl : CAt 0 len x := contDiffAt_len hx
  exact ContDiffAt.smul (by change CAt 0 _ _; unfold foot; est) (h.cont hx p.1 p.2)

theorem Body.int (h : Body A) (hf : Soft f) (x) :
    Integrable (fun p => f (foot x p.1 p.2) • A x p.1 p.2) fog := by
  by_cases hx : x = 0
  · simp [hx, h.zero]
  obtain ⟨g, hg, he⟩ := h.plugged hf hx
  refine (fog_integrable (f := fun p => g (foot x p.1 p.2) • A x p.1 p.2)
    (fun p _ => ((h.carries_reg hg hx p).continuousAt.comp
      (f := fun p => (x, p)) (by fun_prop)).continuousWithinAt)).congr ?_
  filter_upwards [fog_mem] with p hp using (he.self_of_nhds p hp).symm

theorem Body.action (h : Body A) (hf : Soft f) (x) :
    act A f x = ∫ p, f (foot x p.1 p.2) • A x p.1 p.2 ∂fog :=
  (integral_prod _ (h.int hf x)).symm

theorem Body.soft [CompleteSpace F] (h : Body A) (hf : Soft f) : Soft (act A f) := by
  intro x hx
  obtain ⟨g, hg, he⟩ := h.plugged hf hx
  let G := fun y (p : ℝ × X 4) => g (foot y p.1 p.2) • A y p.1 p.2
  have hi : CAt 0 (fun y => ∫ p, G y p ∂fog) x := by
    rw [fog_eq]
    exact (intJet_compact land_cpt (fun p _ => h.carries_reg hg hx p)).reg
  refine hi.congr ?_
  filter_upwards [he] with y hy
  rw [h.action hf]
  refine integral_congr_ae ?_
  filter_upwards [fog_mem] with p hp using hy p hp

theorem Body.lin (h : Body A) (hf : Soft f) (hg : Soft g) (s t : ℝ) :
    act A (s • f + t • g) = s • act A f + t • act A g := by
  funext x
  have hs : Soft (s • f + t • g) := fun x hx =>
    (contDiffAt_const.smul (hf x hx)).add (contDiffAt_const.smul (hg x hx))
  simp only [Pi.add_apply, Pi.smul_apply, h.action hs, h.action hf, h.action hg,
    add_smul, smul_eq_mul, mul_smul]
  rw [← integral_smul, ← integral_smul]
  exact integral_add ((h.int hf x).smul s) ((h.int hg x).smul t)

theorem Body.sub {B} (h : Body A) (h' : Body B) : Body (A-B) where
  cont hx t v := (h.cont hx t v).sub (h'.cont hx t v)
  zero t v := by simp [h.zero, h'.zero]
  reach {x t v} ht hn := by
    by_cases he : A x t v = 0
    · exact h'.reach ht (fun hb => hn (by simp [he, hb]))
    · exact h.reach ht he

theorem Body.act_sub {B} (h : Body A) (h' : Body B) (hf : Soft f) :
    act (A-B) f = act A f - act B f := by
  funext x
  simp only [Pi.sub_apply, (h.sub h').action hf, h.action hf, h'.action hf, smul_sub]
  exact integral_sub (h.int hf x) (h'.int hf x)

theorem Body.clm (h : Body A) (L : F →L[ℝ] ℝ) : Body (fun x t v => L (A x t v)) where
  cont hx t v := L.contDiff.contDiffAt.comp _ (h.cont hx t v)
  zero t v := by simp [h.zero]
  reach ht hn := h.reach ht (fun he => hn (by simp [he]))

theorem Body.act_clm [CompleteSpace F] (h : Body A) (L : F →L[ℝ] ℝ) (hf : Soft f) (x) :
    L (act A f x) = act (fun y t v => L (A y t v)) f x := by
  rw [h.action hf, (h.clm L).action hf, ← L.integral_comp_comm (h.int hf x)]
  simp

end

structure Glide (n r : ℕ) (A : ℋ Signal) (a : ℋ ℝ) : Prop extends Ripple n r A a where
  body : Ev (Body A)

def cut (A : Signal) (g : ℝ × X 4 → ℝ) : Signal :=
  fun y t v => g (t, v) * A y t v

theorem Body.cut_ok {A : Signal} (h : Body A) {g : ℝ × X 4 → ℝ} (hg : ∀ z, CAt 0 g z) :
    Body (cut A g) where
  cont {x} hx t v :=
    ((hg _).comp (f := Prod.snd) (x, t, v) contDiffAt_snd).mul (h.cont hx t v)
  zero t v := by simp [cut, h.zero]
  reach ht hn := h.reach ht (right_ne_zero_of_mul hn)

theorem Glide.cutoff {A : ℋ Signal} {a b : ℋ ℝ}
    (h : Glide n 0 A a) {g : ℋ (ℝ × X 4 → ℝ)} (hg : Ev (∀ z, CAt n g z))
    (hb : ∀ {t : ℋ ℝ} {v : ℋ (X 4)}, Ev (t ∈ unitInterval) → Ev (v ∈ wide) →
      ordinary.Sym n (fun v => g (t, v)) v (fun _ => 1) (b * t^r)) :
    Glide n r (cut A g) (b*a) where
  body := (h.body.and hg).mono fun e => e.1.cut_ok (fun _ => (e.2 _).lower bot_le)
  ok := by
    evt [h.ok, hg] with h hg
    refine ⟨?_, fun ht hn => h.vel ht (right_ne_zero_of_mul hn)⟩
    intro x hx t v
    exact ((hg _).comp (f := Prod.snd) (x, t, v) contDiffAt_snd).mul (h.reg hx t v)
  jet {x v t} hx ht hv := by
    have h₁ := (hb ht hv).comp (f := Prod.snd) (x := (x, v)) (c := cost x 1) fits_snd
    refine (h₁.mul (h.jet hx ht hv)).mono ?_
    exact Gauge.Dom.refl.congr_right (Ev.all (by intro; ring))

/-! ## Compatibility with left quantization -/

def offset (p : ℝ × X 4) := -(p.1 • p.2)

theorem offset_eq (x : X 4) (p) :
    x + len x • offset p = foot x p.1 p.2 := by
  simp [foot, offset, smul_comm (len x), sub_eq_add_neg]

def tailFactor (p : ℝ × X 4) := 1 - DSS.mask (offset p)

theorem mask_outer {z : X 4} (h : 0.001 ≤ len z) : DSS.mask z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem mask_inner {z : X 4} (h : len z ≤ 0.0005) : DSS.mask z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem mask_reg {k : ℕ∞} (z : X 4) : CAt k DSS.mask z := by
  by_cases hz : z = 0
  · subst z
    refine CAt.congr (f := fun _ => 1) contDiffAt_const ?_
    filter_upwards [continuous_len.continuousAt.eventually
      (ge_mem_nhds (show len (0 : X 4) < 0.0005 by norm_num))] with _ hz using mask_inner hz
  · unfold DSS.mask DSS.bump
    exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_len hz)))

theorem tail_reg {k : ℕ∞} (p) : CAt k tailFactor p := by
  have hm (z) : CAt k DSS.mask z := mask_reg z
  unfold tailFactor offset; est

theorem Glide.tail {A : ℋ Signal} {a : ℋ ℝ} (h : Glide n 0 A a) :
    Glide n r (cut A tailFactor) a := by
  suffices Glide n r (cut A tailFactor) (1 * a) by simpa
  refine h.cutoff (.all tail_reg) ?_
  intro t v ht hv
  by_cases hd : ordinary.Dom (1 : ℋ ℝ) t
  · have hf := (Gauge.Safe.of_compact (G := ordinary) land_cpt (x := (t, v)) (ht.and hv)).sym
      (k := (n : ℕ∞)) (f := tailFactor) (fun _ _ => tail_reg _)
    -- compose via Drift.fits_one
    refine (hf.comp (x := v) (f := fun v => (t, v))
      ((Gauge.Drift.const _).prodMk drift_id).fits_one).mono ?_
    simpa using hd.pow r
  · have hc : Cv t 0 := cv_zero_iff.mpr fun hh => hd (hh.mono (.all (by simp)))
    obtain ⟨w, _, hw⟩ := exists_cv_mem wide_cpt hv
    have he : tailFactor =ᶠ[𝓝 (0, w)] fun _ => 0 := by
      have hq : Continuous (fun p : ℝ × X 4 => len (-(p.1 • p.2))) := by fun_prop
      filter_upwards [hq.continuousAt.eventually (ge_mem_nhds (a := (0.0005 : ℝ)) (by norm_num))]
        with p hp using sub_eq_zero.mpr (mask_inner hp).symm
    have hp : Cv (t, v) (0, w) := hc.prodMk_nhds hw
    refine Gauge.Sym.zero.congr ?_
    evt [hp.ev (eventually_eventually_nhds.mpr he)] with he
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually he

section

variable {A : Signal}

theorem Body.fixed_cont (h : Body A) (x) : Continuous (fun p : ℝ × X 4 => A x p.1 p.2) := by
  by_cases hx : x = 0
  · simp [hx, h.zero, continuous_const]
  · exact continuous_iff_continuousAt.mpr fun p =>
      (h.cont hx p.1 p.2).continuousAt.comp (f := fun p => (x, p)) (by fun_prop)

theorem Body.mark_fog (h : Body A) (x ξ) :
    mark A (x, ξ) = ∫ p, wave ξ (offset p) * A x p.1 p.2 ∂fog := by
  unfold fog
  rw [integral_prod]
  · simp only [mark, offset, wave_neg, wave_smul, smul_neg]
  · apply fog_integrable
    apply Continuous.continuousOn
    exact (continuous_wave continuous_const (by unfold offset; fun_prop)).mul
      (Complex.continuous_ofReal.comp (h.fixed_cont x))

def peek (x : X 4) (f : X 4 → ℝ) (z : X 4) : ℂ :=
  Complex.ofReal (DSS.mask z * f (x+len x • z))

theorem peek_cpt (x f) : HasCompactSupport (peek x f) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 0.001) ?_
  intro z hz
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  exact hz (by simp [peek, mask_outer (h.le.trans (norm_le_len _))])

variable {x : X 4} {f : X 4 → ℝ}

theorem peek_reg (hx : x ≠ 0) (hf : ∀ y, y ≠ 0 → CAt 5 f y) :
    ContDiff ℝ (4+1 : ℕ) (peek x f) := by
  suffices ∀ z, CAt 5 (peek x f) z from contDiff_iff_contDiffAt.mpr this
  intro z
  by_cases hz : 0.001 < len z
  · refine CAt.congr (f := fun _ => 0) (by est) ?_
    filter_upwards [continuous_len.continuousAt.eventually (le_mem_nhds hz)] with z hz
    simp [peek, mask_outer hz]
  have hn : x + len x • z ≠ 0 := by
    intro he
    have hp := len_pos.mpr hx
    have he := congrArg len (show x = -(len x • z) from eq_neg_of_add_eq_zero_left he)
    rw [len_neg, len_smul, abs_of_pos hp] at he
    push Not at hz
    price only [hp, he, hz]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((mask_reg _).mul ((hf _ hn).chain (f := fun z => x+len x • z) (x := z) (by est)))

private theorem req {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ}
    (hf : Integrable f μ) :
    (∫ y, (f y).re ∂μ) = (∫ y, f y ∂μ).re := integral_re hf

/-- Test the symbol against Fourier data of a sufficiently regular function.
Fourier inversion localizes to the offsets reached by the amplitude. -/
theorem Body.pair (h : Body A) (x : X 4) {F : X 4 → ℂ}
    (hi : Integrable F) (ht : Integrable (ft F)) (hc : Continuous F) :
    cvol 4 • (∫ ξ, (mark A (x, ξ) * ft F ξ).re) =
    ∫ p, (F (offset p) * A x p.1 p.2).re ∂fog := by
  let K := fun ξ p => wave ξ (offset p) * ft F ξ * A x p.1 p.2
  have ha := Complex.continuous_ofReal.comp (h.fixed_cont x)
  have hK : Continuous (Function.uncurry K) := by
    unfold Function.uncurry K
    refine Continuous.mul (Continuous.mul (continuous_wave continuous_fst ?_)
      ((continuous_ft hi).comp continuous_fst)) (ha.comp continuous_snd)
    unfold offset; fun_prop
  have hiK : Integrable (Function.uncurry K) (volume.prod fog) :=
    (ht.mul_prod (fog_integrable ha.continuousOn)).mono hK.aestronglyMeasurable
      (.of_forall (by simp [Function.uncurry, K]))
  have eq : (∫ ξ, (mark A (x, ξ) * ft F ξ).re) = ∫ ξ, ∫ p, (K ξ p).re ∂fog := by
    refine integral_congr_ae ?_
    filter_upwards [hiK.prod_right_ae] with ξ hiξ
    rw [req (show Integrable (K ξ) fog from hiξ), h.mark_fog, ← integral_mul_const]
    simp_rw [mul_right_comm _ _ (ft F ξ)]
    rfl
  rw [eq, integral_integral_swap (f := fun ξ p => (K ξ p).re) hiK.re, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hiK.prod_left_ae] with p hip
  rw [req (show Integrable (fun ξ => K ξ p) volume from hip)]
  unfold K
  rw [integral_mul_const, ← Complex.smul_re, ← smul_mul_assoc, ← ift, ift_ft hi ht hc]

theorem Body.op_diff (h : Body A) (hf : ∀ x, x ≠ 0 → CAt 5 f x) (x : X 4) :
    act A f x - DSS.op (mark A) f x = act (cut A tailFactor) f x := by
  have hb := h.cut_ok tail_reg
  by_cases hx : x = 0
  · subst x; rw [h.origin, hb.origin]; simp [DSS.op]
  have hc := (peek_reg hx hf).continuous
  have hi : Integrable (peek x f) volume := hc.integrable_of_hasCompactSupport (peek_cpt ..)
  have ht := integrable_ft_compact (peek_reg hx hf) (peek_cpt ..)
  have hξ (ξ) :
      (∫ z, ((mark A (x, ξ) * wave (-ξ) z).re * DSS.mask z) • f (x + len x • z)) =
      (mark A (x, ξ) * ft (peek x f) ξ).re := by
    unfold ft
    rw [← integral_const_mul, ← req ((integrable_wave hi _).const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc]
    simp [peek, ← mul_assoc]
  have hs : Soft f := fun x hx => (hf x hx).lower bot_le
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add,
    h.action hs, hb.action hs, ← integral_sub (h.int hs x) (hb.int hs x)]
  rw [DSS.op, ite_eq_right hx]
  simp_rw [hξ]
  rw [h.pair x hi ht hc]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [cut, tailFactor, peek, offset_eq, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end

/-! ## Long/short splitting -/

def late (ε : ℝ) (p : ℝ × X 4) := Real.smoothTransition (2*p.1/ε - 1)

theorem late_reg {k : ℕ∞} (ε p) : CAt k (late ε) p := by
  unfold late
  exact Real.smoothTransition.contDiff.contDiffAt.comp _ (by fun_prop)

theorem Glide.later {A : ℋ Signal} {a : ℋ ℝ} (h : Glide n 0 A a) (ε : ℋ ℝ) :
    Glide n r (cut A (late ε)) (ε⁻¹ ^ r * a) := by
  refine h.cutoff (.all (late_reg _)) ?_
  intro t v ht hv
  dsimp only [late]
  refine .const (.of_const (C := (2 : ℝ)^r) (.all ?_))
  intro
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases hz : 2*t/ε - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hz]
    positivity
  · have hq : 1 ≤ 2 * (ε⁻¹*t) := by price only [not_le.mp hz]
    have hp := one_le_pow₀ (n := r) hq
    rw [mul_pow, mul_pow] at hp
    exact (Real.smoothTransition.le_one _).trans (hp.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

theorem Body.early {A : Signal} {f : X 4 → ℝ} (h : Body A) (hf : Soft f)
    {M ε B : ℝ} (hf' : ∀ x, ‖f x‖ ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    {x} (hb : ∀ t ∈ unitInterval, ∀ v ∈ wide, ‖A x t v‖ ≤ B) :
    ‖act A f x - act (cut A (late ε)) f x‖ ≤ volume.real wide * B * (ε * M) := by
  rw [← Pi.sub_apply, ← h.act_sub (h.cut_ok (late_reg ε)) hf]
  have hs : Set.Icc 0 ε ⊆ unitInterval := Set.Icc_subset_Icc_right he'
  unfold act
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hs]
  swap
  · rintro t ⟨ht, ht'⟩
    have htε : ε < t := not_le.mp fun h => ht' ⟨ht.1, h⟩
    have hq : 1 ≤ 2*t/ε - 1 := by price only [he, htε]
    simp [cut, late, Real.smoothTransition.one_of_one_le hq]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun t ht => norm_setIntegral_le_of_norm_le_const (C := M*B) wide_cpt.measure_lt_top
      (fun v hv => ?_))).trans ?_
  swap
  · rw [Real.volume_real_Icc_of_le he.le]
    exact le_of_eq (by ring)
  · rw [norm_smul]
    apply mul_le_mul (hf' _) _ (norm_nonneg _) ((norm_nonneg _).trans (hf' x))
    change ‖A x t v - late ε (t, v) * A x t v‖ ≤ B
    rw [← one_sub_mul, norm_mul]
    have h₁ : 0 ≤ late ε (t, v) := Real.smoothTransition.nonneg _
    have h₂ : late ε (t, v) ≤ 1 := Real.smoothTransition.le_one _
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb t (hs ht) v hv)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h₂)]
    exact sub_le_self _ h₁

theorem Glide.early {A : ℋ Signal} (h : Glide n 0 A 1)
    {f : ℋ (X 4 → ℝ)} (hf : Ev (Soft f)) {ε M : ℋ ℝ} (he : Ev (0 < ε ∧ ε ≤ 1))
    (hf' : Ev (∀ x, ‖f x‖ ≤ M)) (x : ℋ (X 4)) :
    ordinary.Dom (act A f x - act (cut A (late ε)) f x) (ε * M) := by
  by_cases hx : Ev (x ≠ 0)
  swap
  · apply Gauge.Dom.zero.congr
    evt [h.body, Ev.not_iff.mpr hx] with h hx
    rw [not_not.mp hx, h.origin, (h.cut_ok (late_reg ε)).origin, sub_zero]
  have hu (p : ℋ (ℝ × X 4)) (hp : Ev (p ∈ land)) :
      ordinary.Dom (A x p.1 p.2) 1 := by
    simpa using (h.jet hx (hp.mono (·.1)) (hp.mono (·.2))).val
  obtain ⟨c, hc, hc'⟩ := Gauge.Dom.uniform (p := fun p => p ∈ land)
    (x := fun p => A x p.1 p.2) (a := fun _ => 1) hu
  refine (hc.const_mul (volume.real wide)).apply ?_
  evt [h.body, hf, he, hf', hc'] with h hf he hf' hc'
  rw [abs_of_nonneg (mul_nonneg he.1.le ((norm_nonneg _).trans (hf' 0)))]
  exact h.early hf hf' he.1 he.2
    (fun t ht v hv => by simpa only [abs_one, mul_one] using hc'.2 (t, v) ⟨ht, hv⟩)

/-! ## Matrix decay at any scale -/

def reply (φ : X 4 → ℝ) (A : Signal) (b : ℝ) (q : Torus.Z 4) (x : X 4) : ℂ :=
  φ x * mark A (b•x, len x • lat q)

def coeff (φ : X 4 → ℝ) (A : Signal) (b : ℝ) (p q : Torus.Z 4) : ℂ :=
  cvol 4 • ft (reply φ A b q) (lat (p-q))

theorem window_cpt {φ : X 4 → ℝ} (hw : DSS.Window φ) :
    IsCompact (tsupport φ) :=
  (isCompact_closedBall (0 : X 4) Real.pi).of_isClosed_subset (isClosed_tsupport _)
    (fun _ hx => mem_closedBall_zero_iff.mpr (hw.supp hx).1.le)

variable {A : ℋ Signal} {a b : ℋ ℝ} {φ : X 4 → ℝ}

theorem Ripple.reply_jet (h : Ripple n r A a) (hb : Ev (0 < b))
    (hw : DSS.Window φ) (hj : j+j+r+2 ≤ n) (q : ℋ (Torus.Z 4)) (x : ℋ (X 4)) :
    ordinary.Sym j (reply φ A b q) x (fun _ => 1) (a * (wt q ^ (r+1))⁻¹) := by
  by_cases hm : Ev (x ∈ tsupport φ)
  swap
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hm] with hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with x hx
    simp [reply, hx]
  -- On the compact annulus; `len x` and inverse uniformly bounded.
  have hx := Gauge.Safe.of_compact (G := ordinary) (window_cpt hw) hm
  have hn : Ev (x ≠ 0) := hm.mono fun hx => (hw.supp hx).2
  have hh : ordinary.Dom (len x)⁻¹ 1 :=
    (hx.sym (k := ⊤) (f := fun y => (len y)⁻¹) (fun _ hy =>
      (contDiffAt_len (hw.supp hy).2).inv (len_ne_zero.mpr (hw.supp hy).2))).val
  have hc : ordinary.Dom (wt q) (br (len x • lat q)) := by
    have hd := (Gauge.Dom.refl.max hh.abs_left).mul_right (br (len x • lat q))
    simp only [one_mul] at hd
    apply hd.mono_left
    evt [hn]
    rw [Real.norm_of_nonneg (wt_nonneg _)]
    apply le_trans _ (le_abs_self _)
    simpa only [inv_smul_smul₀ (len_ne_zero.mpr hn), wt, br] using
      br_smul_le (len x)⁻¹ (len x • lat q)
  -- Compose the marked estimate: each differentiated input map can
  -- pay the corresponding inverse scale in the symbol estimate.
  have h₁ : ordinary.Sym j (fun y => b • y) x (fun _ => 1) b := by
    simpa using (Gauge.Sym.const Gauge.Dom.refl).smul (drift_id.sym hx.dom)
      (s := b) (k := j)
  have h₂ : ordinary.Sym j (fun y => len y • lat q) x (fun _ => 1) (wt q) := by
    have hl := hx.sym (k := j) (f := len) (fun y hy => contDiffAt_len (hw.supp hy).2)
    have hd : ordinary.Dom (lat q) (wt q) :=
      .of_le (.all ((norm_le_br (lat q)).trans (le_abs_self _)))
    simpa using hl.smul (.const hd)
  have hz := h.marked (x := b•x) (ξ := len x • lat q)
    ((hb.and hn).mono fun e => smul_ne_zero e.1.ne' e.2) hj
  have hp := hx.sym (k := j) (f := φ) (fun _ _ => (CAt.lower (k := ⊤)
    hw.smooth.contDiffAt le_top))
  refine ((hp.clm Complex.ofRealCLM).mul (hz.comp
    (f := fun y => (b•y, len y • lat q)) (x := x)
    ((h₁.drift.fits ?_).prodMk (h₂.drift.fits ?_)))).mono ?_
  · intro; apply hh.congr
    evt [hb]
    rw [len_smul, abs_of_pos hb, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  · intro
    exact (hc.mul_left _).congr_right (.all (inv_mul_cancel₀ (br_pos _).ne'))
  · simp only [one_mul]
    exact ((hc.pow _).inv_real (.all (pow_ne_zero _ (wt_pos _).ne'))).mul_left _

/-- Enough finite symbol orders to gain `r+1` through output Sobolev order `s`. -/
def slots (s : ℝ) (r : ℕ) := 2 * (⌈|s|⌉₊ + 5) + r + 2

theorem Ripple.coeff_decay (h : Ripple n r A a) (hb : Ev (0 < b))
    (hw : DSS.Window φ) {s : ℝ} (hs : slots s r ≤ n) (p q : ℋ (Torus.Z 4)) :
    ordinary.Dom (wt p ^ s * ‖coeff φ A b p q‖)
      (a * wt (p-q) ^ (-5 : ℝ) * wt q ^ (s - ((r+1 : ℕ) : ℝ))) := by
  let j := ⌈|s|⌉₊ + 5
  have hsup : Ev (Function.support (reply φ A b q) ⊆ tsupport φ) :=
    .all (by intro _ x hx; exact subset_tsupport _ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)))
  have hd : ordinary.Dom (coeff φ A b p q)
      (a * (wt q ^ (r+1))⁻¹ * (wt (p-q) ^ j)⁻¹) :=
    ((Gauge.Dom.const (cvol 4)).smul (dom_ft
      (h.reply_jet hb hw (j := j) (by unfold slots at hs; omega) q)
      (window_cpt hw) hsup _)).congr_right (.all (one_mul _))
  have hp : ordinary.Dom (wt p ^ s) (wt (p-q)^⌈|s|⌉₊ * wt q ^ s) := by
    refine .of_const (C := (2 : ℝ)^|s|) (.all ?_)
    intro
    rw [Real.norm_of_nonneg (by positivity),
        abs_of_pos (show 0 < wt (p-q)^⌈|s|⌉₊ * wt q ^ s by positivity), ← mul_assoc]
    apply (wt_shift p q s).trans
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_brR ..) (Nat.le_ceil _))
      (by positivity)) (by positivity)
  refine (hp.mul hd.norm).congr_right (.all ?_)
  intro
  rw [Real.rpow_sub (wt_pos _), Real.rpow_natCast, Real.rpow_neg (wt_nonneg _)]
  unfold j
  rw [Real.rpow_ofNat, pow_add _ _ 5]
  field_simp

end

/-! ## A single output patch -/

/- Extend the symbol test to Fourier series on a torus. A cutoff `φ` isolates the output
of `act` well inside the fundamental domain. For an input admitting a local periodic
representative `g`, each Fourier coefficient of that patch is an integral jointly in
position, time and velocity against `g` at the landing point; `tin_int` shows integrability.
This lets us plug in the Fourier series of `g` termwise, giving exactly the matrix above. -/

abbrev Lattice := Torus.Z 4

private abbrev tin := (μ 4).prod fog

private def integrand (φ : X 4 → ℝ) (A : Signal) (i : ℤ) (p : Lattice)
    (F : X 4 → ℂ) (q : X 4 × ℝ × X 4) : ℂ :=
  (wave (-lat p) q.1 * φ q.1 * A ((2 : ℝ)^i • q.1) q.2.1 q.2.2) *
    F (foot q.1 q.2.1 q.2.2)

section

variable {φ : X 4 → ℝ} {A : Signal} (h : Body A) (hw : DSS.Window φ) (i : ℤ) (p : Lattice)
include h hw

private theorem tin_int {F : X 4 → ℂ} (hc : Continuous F) :
    Integrable (integrand φ A i p F) tin := by
  have hc' : Continuous (integrand φ A i p F) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z.1 ∈ tsupport φ
    · refine ContinuousAt.mul (.mul (.mul ?_ ?_) ?_) ?_
      · exact (continuous_wave continuous_const continuous_fst).continuousAt
      · exact (Complex.continuous_ofReal.comp
          (hw.smooth.continuous.comp continuous_fst)).continuousAt
      · exact Complex.continuous_ofReal.continuousAt.comp
          ((h.cont (smul_ne_zero (by positivity) (hw.supp hz).2) _ _).continuousAt.comp
            (f := fun z : X 4 × ℝ × X 4 => ((2 : ℝ)^i • z.1, z.2)) (by fun_prop))
      · unfold foot; fun_prop
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)] with z hz
      simp [integrand, hz]
  have hk := (isCompact_closedBall (0 : X 4) Real.pi).prod land_cpt
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := tin) (s := Metric.closedBall 0 Real.pi ×ˢ land)]
  · exact hc'.continuousOn.integrableOn_compact hk
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cube 4),
      Measure.quasiMeasurePreserving_snd.ae fog_mem] with z hz hp
    exact ⟨cube_subset_ball _ hz, hp⟩

private theorem integral_wave (q : Lattice) :
    (∫ z, integrand φ A i p (wave (lat q)) z ∂tin) = coeff φ A ((2 : ℝ)^i) p q := by
  rw [integral_prod _ (tin_int h hw i p (continuous_wave_right _))]
  let G := fun x => wave (-lat (p-q)) x * reply φ A ((2 : ℝ)^i) q x
  trans ∫ x, G x ∂μ 4
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [G, reply]
    rw [h.mark_fog, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [integrand]
    rw [← offset_eq x z, wave_add, wave_smul, lat_sub, neg_sub, sub_eq_add_neg, wave_add_left]
    ring
  · rw [integral_μ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro x hx
      have : φ x = 0 := by_contra fun e => hx (hw.in_cube (subset_tsupport _ e))
      simp [G, reply, this]

private theorem integral_series {u : Lattice → ℂ} (hu : Summable u) :
    (∫ z, integrand φ A i p (syn u) z ∂tin) =
      ∑' q, coeff φ A ((2 : ℝ)^i) p q * u q := by
  simp_rw [← integral_wave h hw, ← integral_mul_const]
  rw [integral_tsum_of_summable_integral_norm
    (fun q => (tin_int h hw i p (continuous_wave_right _)).mul_const (u q))]
  · simp [integrand, syn, mul_assoc, tsum_mul_left]
  · simp only [norm_mul, integrand, norm_wave, mul_one, integral_mul_const]
    exact hu.norm.mul_left _

theorem patch_matrix {f g : X 4 → ℝ} (hf : Soft f) (hg : Has 6 g)
    (he : ∀ x, φ x ≠ 0 → ∀ t v, RangeOK x t v →
      DSS.patch i f (foot x t v) = g (foot x t v)) :
    fcr (DSS.loc φ i (act A f)) p = ∑' q, coeff φ A ((2 : ℝ)^i) p q * fcr g q := by
  have hs := hg.fcr.tor_summable (by norm_num)
  have hc := Complex.continuous_ofReal.comp hg.cont
  have hsyn : syn (fcr g) = Complex.ofReal ∘ g :=
    syn_fc (fun x k => by simp [hg.per x k]) hc hs
  rw [← integral_series h hw _ _ hs, hsyn, integral_prod _ (tin_int h hw _ _ hc)]
  unfold fcr fc
  refine integral_congr_ae ?_
  filter_upwards [ae_cube 4] with x hx
  let b := (2 : ℝ)^i
  have hb : 0 < b := by positivity
  rw [hw.loc_apply _ _ hx, DSS.patch, h.action hf]
  rw [smul_eq_mul, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [fog_mem] with q hq
  dsimp only [integrand, Function.comp_apply]
  by_cases hp : φ x = 0
  · simp [hp]
  by_cases ha : A ((2 : ℝ)^i • x) q.1 q.2 = 0
  · simp [ha]
  have hr := h.reach hq.1 ha
  have hr' : RangeOK x q.1 q.2 := by
    obtain ⟨h₁, h₂, h₃⟩ := hr
    rw [foot_scale hb, len_smul, len_smul, abs_of_pos hb] at h₂ h₃
    exact ⟨h₁, le_of_mul_le_mul_left (h₂.trans_eq (mul_left_comm ..)) hb,
      le_of_mul_le_mul_left (h₃.trans_eq (mul_left_comm ..)) hb⟩
  rw [← he x hp _ _ hr', DSS.patch, foot_scale hb, smul_eq_mul, Complex.ofReal_mul]
  ring

end

/-- Output window: dyadic translates square-sum to one. So far inside
the cube that the input window can cover all permissible landing locations. -/
def petal (x : X 4) : ℝ := DSS.χ ((10000 : ℝ) • x)

/-- Input window. -/
def pod (x : X 4) : ℝ :=
  DSS.mask ((0.001 : ℝ) • x) * (1 - DSS.mask ((10000 : ℝ) • x))

theorem petal_size {x : X 4} (h : petal x ≠ 0) :
    len x ∈ Set.Icc 0.00005 0.0002 := by
  have hh : len ((10000 : ℝ) • x) ∈ Set.Ioo (1/2) 2 :=
    DSS.tsupport_χ (subset_tsupport _ h)
  rw [len_smul, abs_of_pos (by norm_num)] at hh
  constructor <;> linarith [hh.1, hh.2]

theorem window_rule {f : X 4 → ℝ} (hc : ∀ x, CAt ⊤ f x) {a : ℝ} (ha : 0 < a)
    (hs : ∀ x, f x ≠ 0 → len x ∈ Set.Icc a 1) : DSS.Window f := by
  refine ⟨contDiff_iff_contDiffAt.mpr hc, fun x hx => ?_⟩
  have h : len x ∈ Set.Icc a 1 :=
    closure_minimal (s := Function.support f) (fun x => hs x)
      (isClosed_Icc.preimage continuous_len) hx
  exact ⟨((norm_le_len x).trans h.2).trans_lt (by linarith [Real.two_le_pi]),
    len_pos.mp (ha.trans_le h.1)⟩

theorem petal_win : DSS.Window petal :=
  window_rule (fun x => DSS.window_χ.smooth.contDiffAt.comp x (by fun_prop))
    (a := 0.00005) (by norm_num) fun _ hx =>
      ⟨(petal_size hx).1, (petal_size hx).2.trans (by norm_num)⟩

theorem pod_win : DSS.Window pod := by
  refine window_rule ?_ (a := 0.00000001) (by norm_num) ?_
  · intro x
    have hm (x) : CAt ⊤ DSS.mask x := mask_reg x
    unfold pod; est
  · intro x hx
    constructor
    · by_contra h
      apply right_ne_zero_of_mul hx
      rw [mask_inner, sub_self]
      rw [len_smul, abs_of_pos (by norm_num)]
      linarith
    · by_contra h
      apply left_ne_zero_of_mul hx
      apply mask_outer
      rw [len_smul, abs_of_pos (by norm_num)]
      linarith

theorem read_foot (f : X 4 → ℝ) (i) (x) (hx : petal x ≠ 0) (t v) (hr : RangeOK x t v) :
    DSS.patch i f (foot x t v) = DSS.loc pod i f (foot x t v) := by
  have hw : pod (foot x t v) = 1 := by
    unfold pod
    rw [mask_inner, mask_outer]
    · norm_num
    · rw [len_smul, abs_of_pos (by norm_num)]
      linarith [(petal_size hx).1, hr.lower]
    · rw [len_smul, abs_of_pos (by norm_num)]
      linarith [(petal_size hx).2, hr.upper]
  rw [pod_win.loc_apply _ _ (pod_win.in_cube (subset_tsupport _ (ne_zero_of_eq_one hw))),
    hw, one_smul]

theorem assemble {u : X 4 → ℝ} (hu : u 0 = 0) :
    DSS.glue petal (fun i => DSS.loc petal i u) = u := by
  funext x
  by_cases hx : x = 0
  · rw [hx, petal_win.glue_zero, hu]
  let c := (10000 : ℝ)
  have h : (∑' i : ℤ, petal ((2 : ℝ)^(-i) • x)^2) = 1 := by
    simp_rw [petal, fun b : ℝ => smul_comm (10000 : ℝ) b x]
    exact ((Equiv.neg ℤ).tsum_eq (fun i => DSS.patch i DSS.χ (c • x)^2)).trans
      (DSS.sum_patch_χ_sq (smul_ne_zero (by unfold c; norm_num) hx))
  trans ∑' i : ℤ, petal ((2 : ℝ)^(-i) • x)^2 * u x
  · refine tsum_congr fun i => ?_
    unfold DSS.patch
    dsimp only
    by_cases hw : petal ((2 : ℝ)^(-i) • x) = 0
    · rw [hw]; simp
    rw [petal_win.loc_apply _ _ (petal_win.in_cube (subset_tsupport _ hw)),
      DSS.patch, zpow_neg, smul_inv_smul₀ (by positivity)]
    simp [sq, mul_assoc]
  · rw [tsum_mul_right, h, one_mul]

/-- Scalar transfer property for a fixed gain. `uloc` here means uniformly
local, without square summation in scale. -/
structure Upgrade (A : Signal) (s t C : ℝ) : Prop where
  total {k f r} : DSS.Has k 6 f → DSS.Per k (act A f) →
    DSS.Bd k s f r → DSS.Bd k t (act A f) (C * r)
  uloc {k f r} : DSS.Has k 6 f → DSS.Ub s f r → DSS.Ub t (act A f) (C * r)

section

variable {s t : ℝ}

theorem soft_of_has {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : X 4 → F} (hf : DSS.Has k s f) : Soft f := by
  intro x hx
  exact contDiffAt_zero.mpr ⟨{y | y ≠ 0}, eventually_ne_nhds hx,
    fun x hx => (hf.cont x hx).continuousWithinAt⟩

private theorem local_act {A : Signal} (h : Body A) {C : ℝ} {i : ℤ}
    (hm : HScale.MatOp wt s wt t (coeff petal A ((2 : ℝ)^i)) C)
    {k f} (hf : DSS.Has k 6 f) {r} (hb : Bd s (DSS.loc pod i f) r) :
    Bd t (DSS.loc petal i (act A f)) (C * r) := by
  have hsoft := soft_of_has hf
  refine HScale.Bd.torus_real ?_ (DSS.per_loc _ _ _)
    (petal_win.continuous_loc i (fun x hx => ((h.soft hsoft) x hx).continuousAt))
  rw [show fcr _ = HScale.mv _ _ from funext (fun p =>
    patch_matrix h petal_win i p hsoft (hf.loc pod_win i) (read_foot f i))]
  exact ⟨hm.sq hb.fcr.toSq, trivial⟩

private theorem upgrade_of_matrix (s t : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (A : Signal), Body A → ∀ C : ℝ,
      (∀ i : ℤ, HScale.MatOp wt s wt t (coeff petal A ((2 : ℝ)^i)) C) →
      Upgrade A s t (L * C) := by
  obtain ⟨P, hP, h₁⟩ := pod_win.stripNorm_bound (E := ℝ) s
  obtain ⟨Q, hQ, h₂⟩ := petal_win.bd_glue (E := ℝ) t
  obtain ⟨U, hU, h₃⟩ := pod_win.loc_ub (E := ℝ) s
  obtain ⟨V, hV, h₄⟩ := petal_win.ub_glue (E := ℝ) t
  refine ⟨max (Q * P) (V * U), by positivity, ?_⟩
  intro A h C hm
  have hc := (hm 0).nonneg
  constructor
  · intro k f r hf hp hb
    have hout (i) := local_act h (hm i) hf (hb.1.loc pod_win i).bd
    have he := h₂ (hp.loc_periodic petal) (fun i => (hout i).1)
    rw [assemble (h.origin f)] at he
    apply he.mono
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hQ.le)
      (show Q * (C * (P*r)) ≤ _ by
        price only [hc, hb.nonneg, le_max_left (Q*P) (V*U)])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁ hb) hc)
    rw [← abs_of_nonneg hc, ← DSS.periodNorm_mul]
    exact DSS.periodNorm_mono k (fun _ => hnorm_nonneg ..) (fun i => (hout i).2)
  · intro k f r hf hb
    have he := h₄ (u := fun i => DSS.loc petal i (act A f))
      (fun i => local_act h (hm i) hf (h₃ hb i))
    rw [assemble (h.origin f)] at he
    apply he.mono
    price only [hc, hb.nonneg, le_max_right (Q*P) (V*U)]

variable {A : ℋ Signal} {a : ℋ ℝ} {n r : ℕ}

theorem Upgrade.change {A : Signal} {C C' s' t'} (h : Upgrade A s t C)
    (hs : s ≤ s') (ht : t' ≤ t) (hc : C ≤ C') : Upgrade A s' t' C' where
  total hf hp hb := ((h.total hf hp (hb.lower hs)).lower ht).mono (mul_le_mul_of_nonneg_right hc hb.nonneg)
  uloc hf hb := ((h.uloc hf (hb.lower hs)).lower ht).mono (mul_le_mul_of_nonneg_right hc hb.nonneg)

theorem Glide.upgrade (h : Glide n r A a) (hs : t ≤ s + r + 1)
    (ht : slots t r ≤ n) :
    ∃ K : ℝ, 0 ≤ K ∧ Ev (Upgrade A s t (K * |a|)) := by
  let u := t - ((r+1 : ℕ) : ℝ)
  let g : Lattice → ℝ := fun p => wt p ^ (-5 : ℝ)
  have hg : Summable g := summable_wt (by norm_num)
  have hn (p) : 0 ≤ g p := by unfold g; positivity
  have hsum : 0 ≤ ∑' p, g p := tsum_nonneg hn
  obtain ⟨L, hL, hU⟩ := upgrade_of_matrix u t
  obtain ⟨c, ⟨d, hd⟩, hc⟩ := Gauge.Dom.uniform
    (I := ℤ × Lattice × Lattice) (p := fun _ => True)
    (x := fun z => wt z.2.1 ^ t * ‖coeff petal A ((2 : ℝ)^z.1) z.2.1 z.2.2‖)
    (a := fun z => a * g (z.2.1-z.2.2) * wt z.2.2 ^ u)
    (fun z _ => h.coeff_decay (.all (by intro; positivity)) petal_win ht _ _)
  refine ⟨L * |d| * ∑' p, g p, by positivity, ?_⟩
  evt [hd, hc, h.body] with hd hc h
  refine (hU _ h (|d| * |a| * ∑' p, g p) (fun i => ?_)).change
    (by unfold u; push_cast; linarith only [hs]) le_rfl (le_of_eq (by ring))
  refine HScale.matOp_conv (fun _ => le_brR ..) (fun _ => le_brR ..)
    (fun p => |d| * |a| * g p) ?_ ?_
  · intro p q
    have hh := hc.2 (i, p, q) trivial
    dsimp only at hh
    rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg (hn _),
      abs_of_nonneg (show 0 ≤ wt q ^ u by positivity)] at hh
    have hl : c ≤ |d| := by
      apply (le_abs_self _).trans
      simpa using hd.trans (le_abs_self _)
    exact hh.trans ((mul_le_mul_of_nonneg_right hl
      (mul_nonneg (mul_nonneg (abs_nonneg _) (hn _)) (by positivity))).trans_eq (by ring))
  · intro w
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => hn _)) (by positivity)

end

theorem Glide.suppoint {A : ℋ Signal} {n : ℕ} (h : Glide n 0 A 1) (hn : slots 3 20 ≤ n)
    {f : ℋ (X 4 → ℝ)} {k : ℋ ℕ} {M u ε : ℋ ℝ}
    (hf : Ev (DSS.Has k 6 f)) (hb : Ev (DSS.Ub (-1) f u))
    (hm : Ev (∀ x, ‖f x‖ ≤ M)) (he : Ev (0 < ε ∧ ε ≤ 1)) (x : ℋ (X 4)) :
    ordinary.Dom (act A f x) (ε * M + ε⁻¹ ^ 20 * u) := by
  have hearly := h.early (hf.mono fun hf => soft_of_has hf) he hm x
  obtain ⟨K, hK, hup⟩ := (h.later (r := 20) ε).upgrade (s := (-1)) (t := 3)
    (by norm_num) hn
  obtain ⟨C, hC, heval⟩ := DSS.ub_eval (d := 4) (E := ℝ) 3 (by norm_num)
  have hl : ordinary.Dom (act (cut A (late ε)) f x) (ε⁻¹ ^ 20 * u) := by
    refine .of_const (C := C*K) ?_
    evt [h.body, hup, hf, hb] with h hu hf hb
    by_cases hx : x = 0
    · rw [hx, (h.cut_ok (late_reg ε)).origin, norm_zero]
      positivity
    apply (heval (hu.uloc hf hb) hx).trans
    rw [mul_one, abs_mul, abs_of_nonneg hb.nonneg]
    exact le_of_eq (by ring)
  refine ((hearly.add_max hl).mono ?_).congr (.all (sub_add_cancel ..))
  evt [he, hb, hm]
  have h₁ := mul_nonneg he.1.le ((norm_nonneg _).trans (hm 0))
  have h₂ := mul_nonneg (pow_nonneg (inv_nonneg.mpr he.1.le) 20) hb.nonneg
  rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg (h₁.trans (le_max_left _ _))]
  exact (max_le (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁)).trans (le_abs_self _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge
