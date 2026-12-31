module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.Asymptotics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectCheck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Making probes

ADS, the test-side differential identity
and choice of localized tests with vanishing moments.
Given the weak transport recurrence for pairing against
a prelimit signal (`Recurs`),
we apply the differential polynomial argument of
the previous module to get surjectivity in the limit,
with exact moments.

* `Recurs.wide`: arbitrary limiting probe response, simultaneously
  on the signal and any finite list of odd moments. Use
  `Drive.dresses` to make the probe by applying (the transpose
  of) the annihilating polynomial in transport to a fixed shape.
* `Wide.realize`: small linear system for exact responses.
* `Listens.paint`: mixed probes give the detection lower bound; then
  use saturation, letting support and smooth norms grow more slowly
  than any power as the number of moments goes to infinity.

Still required for application:
the concrete weak recurrence on tests and the comparison `Listens`
between actual and model readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra.Extensions

open Ultra Filter MeasureTheory
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E]

/-- Local uniform limit of continuous functions. -/
structure Approaches (f : Hy (ℝ → E)) (f₀ : ℝ → E) : Prop where
  cont : Ev (Continuous f)
  cont₀ : Continuous f₀
  near {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y → Near (𝓝 (f₀ y₀)) (f y)

/-- Smooth convergence. -/
structure Flows (f : Hy (ℝ → ℝ)) (f₀ : ℝ → ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  smooth₀ : ContDiff ℝ ∞ f₀
  jet (j : ℕ) {y : Hy ℝ} {y₀ : ℝ} : Near (𝓝 y₀) y →
    Near (𝓝 (iteratedDeriv j f₀ y₀)) (iteratedDeriv j f y)

/-- Also keep an ordinary compact carrier for the varying probes. -/
structure Floats (f : Hy (ℝ → ℝ)) (f₀ : ℝ → ℝ) : Prop where
  flows : Flows f f₀
  probe : Ev (Probe f)
  probe₀ : Probe f₀
  carrier : ∃ r > 0, Ev (∀ y, r < |y| → f y = 0) ∧ (∀ y, r < |y| → f₀ y = 0)

theorem tiny_setIntegral [NormedSpace ℝ E] {s : Set ℝ} (hs : IsCompact s)
    {f : Hy (ℝ → E)}
    (hf : ∀ y : Hy ℝ, Ev (y ∈ s) → Near (𝓝 0) (f y)) :
    Near (𝓝 0) (∫ y in s, f y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < volume.real s + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hp' := div_pos hε hp
  have h : Ev (∀ y ∈ s, ‖f y‖ ≤ ε / (volume.real s + 1)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hz := (hf y hy).norm
    rw [norm_zero] at hz
    exact hz.ev (ge_mem_nhds hp')
  filter_upwards [h] with i hi
  rw [dist_zero_right]
  exact (norm_setIntegral_le_of_norm_le_const hs.measure_lt_top hi).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) hp').trans_eq (div_mul_cancel₀ _ hp.ne'))

section
variable {f : Hy (ℝ → E)} {f₀ : ℝ → E}

theorem Approaches.bound (hf : Approaches f f₀) (r : ℝ) :
    ∃ C ≥ 0, Ev (∀ y : ℝ, |y| ≤ r → ‖f y‖ ≤ C) := by
  have hs : IsCompact (Set.Icc (-r) r) := isCompact_Icc
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn hf.cont₀.continuousOn
  refine ⟨max (C+1) 0, le_max_right ..,
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_⟩
  obtain ⟨y₀, hy₀, h⟩ := hs.exists_near (x := y)
    (by filter_upwards [hy] with i hi using abs_le.mp hi)
  exact (hf.near h).norm.ev (ge_mem_nhds
    (((hc _ hy₀).trans_lt (lt_add_one _)).trans_le (le_max_left ..)))

variable [NormedSpace ℝ E]

theorem Approaches.smul (hf : Approaches f f₀) {g : Hy (ℝ → ℝ)} {g₀ : ℝ → ℝ}
    (hg : Approaches g g₀) :
    Approaches (fun y => g y • f y) (fun y => g₀ y • f₀ y) :=
  { cont := by filter_upwards [hg.cont, hf.cont] with _ h h' using h.smul h'
    cont₀ := hg.cont₀.smul hf.cont₀
    near h := (hg.near h).smul (hf.near h) }

theorem Approaches.integrate (hf : Approaches f f₀) {s : Set ℝ} (hs : IsCompact s) :
    Near (𝓝 (∫ y in s, f₀ y)) (∫ y in s, f y) := by
  have h (y : Hy ℝ) (hy : Ev (y ∈ s)) : Near (𝓝 0) (f y - f₀ y) := by
    obtain ⟨_, _, h⟩ := hs.exists_near hy
    simpa only [sub_self] using (hf.near h).sub (h.map_nhds hf.cont₀.continuousAt)
  have ht := (tiny_setIntegral hs (f := fun y => f y - f₀ y) h).add
    (Near.const (∫ y in s, f₀ y))
  rw [zero_add] at ht
  apply ht.congr
  filter_upwards [hf.cont] with i hi
  rw [integral_sub (hi.continuousOn.integrableOn_compact hs)
    (hf.cont₀.continuousOn.integrableOn_compact hs), sub_add_cancel]
end

theorem approaches_const {f : ℝ → E} (hf : Continuous f) : Approaches f f :=
  ⟨.of_forall hf, hf, fun h => h.map_nhds hf.continuousAt⟩

variable {f g v q : Hy (ℝ → ℝ)} {f₀ g₀ v₀ q₀ : ℝ → ℝ}

theorem Flows.approaches (hf : Flows f f₀) : Approaches f f₀ :=
  { cont := by filter_upwards [hf.smooth] with _ h using h.continuous
    cont₀ := hf.smooth₀.continuous
    near h := by simpa only [iteratedDeriv_zero] using hf.jet 0 h }

theorem Flows.diff (hf : Flows f f₀) : Flows (deriv f) (deriv f₀) :=
  { smooth := by
      filter_upwards [hf.smooth] with _ h using (contDiff_infty_iff_deriv.mp h).2
    smooth₀ := (contDiff_infty_iff_deriv.mp hf.smooth₀).2
    jet j _ _ h := by simpa only [iteratedDeriv_succ'] using hf.jet (j+1) h }

private theorem cdj {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) {j : ℕ} {y : ℝ} :
    ContDiffAt ℝ j f y :=
  (h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem Flows.add (hf : Flows f f₀) (hg : Flows g g₀) :
    Flows (f + g) (f₀ + g₀) where
  smooth := by filter_upwards [hf.smooth, hg.smooth] with _ h k using h.add k
  smooth₀ := hf.smooth₀.add hg.smooth₀
  jet j y y₀ hy := by
    rw [iteratedDeriv_add (cdj hf.smooth₀) (cdj hg.smooth₀)]
    apply ((hf.jet j hy).add (hg.jet j hy)).congr
    filter_upwards [hf.smooth, hg.smooth] with _ h k using
      (iteratedDeriv_add (cdj h) (cdj k)).symm

theorem Flows.sub (hf : Flows f f₀) (hg : Flows g g₀) :
    Flows (f - g) (f₀ - g₀) where
  smooth := by filter_upwards [hf.smooth, hg.smooth] with _ h k using h.sub k
  smooth₀ := hf.smooth₀.sub hg.smooth₀
  jet j y y₀ hy := by
    rw [iteratedDeriv_sub (cdj hf.smooth₀) (cdj hg.smooth₀)]
    apply ((hf.jet j hy).sub (hg.jet j hy)).congr
    filter_upwards [hf.smooth, hg.smooth] with _ h k using
      (iteratedDeriv_sub (cdj h) (cdj k)).symm

theorem Flows.mul (hf : Flows f f₀) (hg : Flows g g₀) :
    Flows (f * g) (f₀ * g₀) where
  smooth := by filter_upwards [hf.smooth, hg.smooth] with _ h k using h.mul k
  smooth₀ := hf.smooth₀.mul hg.smooth₀
  jet j y y₀ hy := by
    rw [iteratedDeriv_mul (cdj hf.smooth₀) (cdj hg.smooth₀)]
    have ht : Near (𝓝 (∑ i ∈ Finset.range (j+1),
        j.choose i * iteratedDeriv i f₀ y₀ * iteratedDeriv (j-i) g₀ y₀))
        (∑ i ∈ Finset.range (j+1),
        j.choose i * iteratedDeriv i f y * iteratedDeriv (j-i) g y) :=
      tendsto_finsetSum _ fun i _ =>
        ((Near.const _).mul (hf.jet i hy)).mul (hg.jet _ hy)
    apply ht.congr
    filter_upwards [hf.smooth, hg.smooth] with _ h k using
      (iteratedDeriv_mul (cdj h) (cdj k)).symm

theorem flows_const (hf : ContDiff ℝ ∞ f₀) : Flows f₀ f₀ :=
  { smooth := .of_forall hf
    smooth₀ := hf
    jet j _ _ h := h.map_nhds
      (hf.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).continuousAt }

theorem flows_scalar {c : Hy ℝ} {c₀ : ℝ} (h : Near (𝓝 c₀) c) :
    Flows (fun _ => c) (fun _ => c₀) :=
  { smooth := .of_forall contDiff_const
    smooth₀ := contDiff_const
    jet j _ _ _ := by
      simp only [iteratedDeriv_const]
      by_cases hj : j = 0
      · simpa only [ite_eq_left hj]
      · simp only [ite_eq_right hj]; exact Near.const 0 }

def sound [NormedSpace ℝ E] (s : ℝ → E) (f : ℝ → ℝ) : E :=
  ∫ y, f y • s y

theorem sound_eq [NormedSpace ℝ E]
    (s : ℝ → E) (f : ℝ → ℝ) {r : ℝ} (h : ∀ y, r < |y| → f y = 0) :
    sound s f = ∫ y in Set.Icc (-r) r, f y • s y := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [h y (lt_of_not_ge (fun h => hy (abs_le.mp h))), zero_smul]

theorem sound_near [NormedSpace ℝ E] {s : Hy (ℝ → E)} {s₀ : ℝ → E}
    (hs : Approaches s s₀) (hf : Floats f f₀) :
    Near (𝓝 (sound s₀ f₀)) (sound s f) := by
  obtain ⟨r, _, h, h₀⟩ := hf.carrier
  rw [sound_eq _ _ h₀]
  apply ((hs.smul hf.flows.approaches).integrate isCompact_Icc).congr
  filter_upwards [h] with _ h using (sound_eq _ _ h).symm

theorem sound_sum {ι : Type*} [NormedSpace ℝ E] {s : ℝ → E} (hs : Continuous s)
    (t : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ t, Probe (f i)) :
    sound s (fun y => ∑ i ∈ t, c i * f i y) = ∑ i ∈ t, c i • sound s (f i) := by
  simp_rw [sound, Finset.sum_smul, mul_smul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  · intro i hi
    have h := hf i hi
    have hi : Integrable (fun y => f i y • s y) :=
      (h.smooth.continuous.smul hs).integrable_of_hasCompactSupport h.supp.smul_right
    exact hi.smul (c i)

theorem deriv_out {f : ℝ → ℝ} {r : ℝ} (h : ∀ y, r < |y| → f y = 0)
    (j : ℕ) (y : ℝ) (hy : r < |y|) : iteratedDeriv j f y = 0 := by
  have he : f =ᶠ[𝓝 y] (fun _ => 0) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hy)).mono h
  rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_self]

theorem turn_out (v q : ℝ → ℝ) {f : ℝ → ℝ} {r : ℝ}
    (h : ∀ y, r < |y| → f y = 0)
    (y : ℝ) (hy : r < |y|) : turn v q f y = 0 := by
  have hh y (hy : r < |y|) : (f*v) y = 0 := by rw [Pi.mul_apply, h y hy, zero_mul]
  have hd := deriv_out hh 1 y hy
  rw [iteratedDeriv_one] at hd
  rw [turn, Pi.sub_apply, Pi.mul_apply, h y hy, hd, zero_mul, sub_zero]

theorem Probe.floats (hf : Probe f₀) : Floats f₀ f₀ := by
  obtain ⟨r, hr⟩ := (IsCompact.isBounded hf.supp).subset_closedBall 0
  have h y (hy : max r 1 < |y|) : f₀ y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hh := Metric.mem_closedBall.mp (hr hz)
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    exact (hh.trans (le_max_left ..)).not_gt hy
  exact ⟨flows_const hf.smooth, .of_forall hf, hf, max r 1,
    zero_lt_one.trans_le (le_max_right ..), .of_forall h, h⟩

theorem Floats.add (hf : Floats f f₀) (hg : Floats g g₀) :
    Floats (f + g) (f₀ + g₀) := by
  refine ⟨hf.flows.add hg.flows, ?_, hf.probe₀.add hg.probe₀, ?_⟩
  · filter_upwards [hf.probe, hg.probe] with _ hf hg using hf.add hg
  obtain ⟨r, hr, h, h₀⟩ := hf.carrier
  obtain ⟨s, _, k, k₀⟩ := hg.carrier
  refine ⟨max r s, hr.trans_le (le_max_left ..), ?_, ?_⟩
  · filter_upwards [h, k] with _ h k y hy
    rw [Pi.add_apply, h y (max_lt_iff.mp hy).1, k y (max_lt_iff.mp hy).2, add_zero]
  · intro y hy
    rw [Pi.add_apply, h₀ y (max_lt_iff.mp hy).1, k₀ y (max_lt_iff.mp hy).2, add_zero]

theorem Floats.scale (hf : Floats f f₀) {c : Hy ℝ} {c₀ : ℝ} (hc : Near (𝓝 c₀) c) :
    Floats (fun y => c * f y) (fun y => c₀ * f₀ y) := by
  obtain ⟨r, hr, h, h₀⟩ := hf.carrier
  refine ⟨(flows_scalar hc).mul hf.flows, ?_, hf.probe₀.scale _, r, hr, ?_, ?_⟩
  · filter_upwards [hf.probe] with _ hf using hf.scale _
  · filter_upwards [h] with _ h y hy
    rw [h y hy, mul_zero]
  · intro y hy
    rw [h₀ y hy, mul_zero]

theorem floats_sum {ι : Type*} (s : Finset ι) {f : Hy (ι → ℝ → ℝ)} {f₀ : ι → ℝ → ℝ}
    (h : ∀ i, Floats (f i) (f₀ i)) :
    Floats (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, f₀ i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact probe_zero.floats
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Flows.jet_approaches (hf : Flows f f₀) (j : ℕ) :
    Approaches (iteratedDeriv j f) (iteratedDeriv j f₀) :=
  { cont := by
      filter_upwards [hf.smooth] with _ h using
        h.continuous_iteratedDeriv _ (WithTop.coe_le_coe.mpr le_top)
    cont₀ := hf.smooth₀.continuous_iteratedDeriv _ (WithTop.coe_le_coe.mpr le_top)
    near := hf.jet j }

theorem Floats.bound (hf : Floats f f₀) (j : ℕ) :
    ∃ C ≥ 0, Ev (∀ y, |iteratedDeriv j f y| ≤ C) := by
  obtain ⟨r, _, h, _⟩ := hf.carrier
  obtain ⟨C, hc, hb⟩ := (hf.flows.jet_approaches j).bound r
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, hb] with _ h hb y
  rcases le_or_gt |y| r with hy | hy
  · rw [← Real.norm_eq_abs]
    exact hb y hy
  · rw [deriv_out h _ _ hy, abs_zero]; exact hc

/-- Smooth coefficient convergence needed on the probe side.
Can use an idealization of the coefficients of the actual drift. -/
structure Drive (v q : Hy (ℝ → ℝ)) (v₀ : ℝ → ℝ) : Prop where
  drift : Flows v v₀
  fade : Flows q 0
  odd : Ev (Function.Odd v)
  even : Ev (Function.Even q)
  odd₀ : Function.Odd v₀

theorem Drive.turns (h : Drive v q v₀) (hf : Floats f f₀) :
    Floats (turn v q f) (turn v₀ 0 f₀) := by
  obtain ⟨r, hr, hw, hw₀⟩ := hf.carrier
  refine ⟨(hf.flows.mul h.fade).sub (hf.flows.mul h.drift).diff, ?_,
    hf.probe₀.turn' h.drift.smooth₀ h.fade.smooth₀ h.odd₀ (fun _ => rfl),
    r, hr, ?_, turn_out _ _ hw₀⟩
  · filter_upwards [hf.probe, h.drift.smooth, h.fade.smooth, h.odd, h.even]
      with _ hf hv hq ho he using hf.turn' hv hq ho he
  · filter_upwards [hw] with _ hw using turn_out _ _ hw

theorem Drive.turns_iter (h : Drive v q v₀) (hf : Floats f f₀) (j : ℕ) :
    Floats (turned v q j f) (turned v₀ 0 j f₀) := by
  induction j with
  | zero => exact hf
  | succ j ih => simp only [turned_succ]; exact h.turns ih

theorem Drive.dresses (h : Drive v q v₀) (hf : Floats f f₀)
    (l : ℕ) (p : Hy (ℕ → ℝ)) (p₀ : ℕ → ℝ) (hp : ∀ j, Near (𝓝 (p₀ j)) (p j)) :
    Floats (dress v q l p f) (dress v₀ 0 l p₀ f₀) :=
  floats_sum _
    (f := fun j y => p j * turned v q j f y)
    (f₀ := fun j y => p₀ j * turned v₀ 0 j f₀ y)
    fun j => (h.turns_iter hf j).scale (hp j)

open Matrix

variable {κ : Type} [Fintype κ]

/-- Pairing against the signal, and odd moments of orders through `2k-1`. -/
def response (k : ℕ) (s : ℝ → κ → ℝ) (g : ℝ → ℝ) : κ ⊕ Fin k → ℝ :=
  Sum.elim (sound s g) (fun j => sound (fun y => y ^ (2*j.val+1)) g)

theorem response_sum {ι : Type} [Fintype ι] (k : ℕ) {s : ℝ → κ → ℝ} (hs : Continuous s)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Probe (f i)) (j : κ ⊕ Fin k) :
    response k s (fun y => ∑ i, c i * f i y) j =
      ∑ i, c i * response k s (f i) j := by
  cases j with
  | inl j =>
    have h := congrFun (sound_sum hs Finset.univ c f (fun i _ => hf i)) j
    rw [Finset.sum_apply] at h
    exact h
  | inr j =>
    exact sound_sum (continuous_id.pow (2*j.val+1)) Finset.univ c f (fun i _ => hf i)

/-- Weak recurrence for all smoothly converging tests, with source `f₀`. -/
structure Recurs (v q : Hy (ℝ → ℝ)) (B : Hy (Matrix κ κ ℝ))
    (f₀ : ℝ → κ → ℝ) (s : Hy (ℝ → κ → ℝ)) : Prop where
  cont : Ev (Continuous s)
  step (g : Hy (ℝ → ℝ)) (g₀ : ℝ → ℝ) : Floats g g₀ →
    Near (𝓝 (-sound f₀ g₀)) (sound s (turn v q g) - B *ᵥ sound s g)

/-- Availability of convergent responses on a prelimit signal. -/
def Wide (s : Hy (ℝ → κ → ℝ)) : Prop :=
  ∀ (k : ℕ) (t : κ ⊕ Fin k → ℝ),
    ∃ (g : Hy (ℝ → ℝ)) (g₀ : ℝ → ℝ),
      Floats g g₀ ∧ Near (𝓝 t) (response k s g)

theorem Recurs.wide [DecidableEq κ] {B : Hy (Matrix κ κ ℝ)} {B₀ : Matrix κ κ ℝ}
    {s : Hy (ℝ → κ → ℝ)} {F : ℝ → κ → ℝ}
    (hs : Recurs v q B F s) (hd : Drive v q v₀)
    (hB : Near (𝓝 B₀) B) (hn : B₀.det ≠ 0)
    (hf : Free F B₀ v₀) : Wide s := by
  obtain ⟨n, p, hp, hm, hp0, ha⟩ := annihilators (κ := κ)
  intro k t
  obtain ⟨g, hg, hit, mom⟩ := hf n (p B₀) (hp0 _ hn)
    (t ∘ Sum.inl) k (t ∘ Sum.inr)
  have hw := hd.dresses hg.floats (n+2) (p B) (p B₀)
    (fun j => hB.map_nhds (hp j).continuousAt)
  have hS := recurrence_hit hB.tendsto p hp n hm ha
    (fun i j => sound (@s i) (turned (@v i) (@q i) j g))
    (readings F v₀ g)
    (fun j => by
      simp only [turned_succ]
      exact hs.step _ _ (hd.turns_iter hg.floats j))
    (t ∘ Sum.inl) hit
  have hb : Ev (∀ j ∈ Finset.range (n+2+1), Probe (turned v q j g)) := by
    apply (eventually_all_finset _).mpr
    exact fun j _ => (hd.turns_iter hg.floats j).probe
  have hS' : Near (𝓝 (t ∘ Sum.inl))
      (sound s (dress v q (n+2) (p B) g)) := by
    apply hS.congr'
    filter_upwards [hs.cont, hb] with _ hc hb
    exact (sound_sum hc _ (p B) _ hb).symm
  refine ⟨_, _, hw, near_pi.mpr ?_⟩
  rintro (i | m)
  · exact hS'.apply i
  · have hfinal : sound (fun y => y ^ (2*m.val+1))
        (dress v₀ 0 (n+2) (p B₀) g) = t (.inr m) := mom m
    rw [← hfinal]
    exact sound_near (approaches_const (continuous_id.pow _)) hw

private theorem adjust [DecidableEq κ] {B : Hy (Matrix κ κ ℝ)}
    (hB : Near (𝓝 (1 : Matrix κ κ ℝ)) B) (t : κ → ℝ) :
    ∃ c : Hy (κ → ℝ), Near (𝓝 t) c ∧ Ev (B *ᵥ c = t) := by
  have hd : Near (𝓝 1) (det B) := by
    simpa only [id_eq, det_one] using hB.map_nhds continuous_id.matrix_det.continuousAt
  have hinv := hB.map_nhds (continuousAt_matrix_inv _ (by
    rw [det_one, show Ring.inverse = _ from funext (@Ring.inverse_eq_inv ℝ _)]
    exact continuousAt_inv₀ one_ne_zero))
  refine ⟨B⁻¹ *ᵥ t, ?_, ?_⟩
  · have hc : Continuous (fun M : Matrix κ κ ℝ => M *ᵥ t) :=
      continuous_id.matrix_mulVec continuous_const
    simpa only [inv_one, one_mulVec] using hinv.map_nhds hc.continuousAt
  · filter_upwards [hd.ev_pos zero_lt_one] with _ h
    rw [mulVec_mulVec, mul_nonsing_inv _ (IsUnit.mk0 _ h.ne'), one_mulVec]

theorem Wide.realize {s : Hy (ℝ → κ → ℝ)}
    (h : Wide s) (hs : Ev (Continuous s)) (k : ℕ) (t : κ ⊕ Fin k → ℝ) :
    ∃ (g : Hy (ℝ → ℝ)) (g₀ : ℝ → ℝ),
      Floats g g₀ ∧ Ev (response k s g = t) := by
  classical
  let ι := κ ⊕ Fin k
  have hall (j : ι) := h k (fun i => (1 : Matrix ι ι ℝ) i j)
  choose g g₀ hg hh using hall
  let B : Hy (Matrix ι ι ℝ) := Matrix.of (fun i j => response k s (g j) i)
  have hB : Near (𝓝 1) B := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hh j).apply i
  obtain ⟨c, hc, he⟩ := adjust hB t
  refine ⟨fun y => ∑ j, c j * g j y, fun y => ∑ j, t j * g₀ j y, ?_, ?_⟩
  · exact floats_sum Finset.univ (f := fun j y => c j * g j y)
      (f₀ := fun j y => t j * g₀ j y) (fun j => (hg j).scale (hc.apply j))
  have hp : Ev (∀ j, Probe (g j)) := by
    apply eventually_all.mpr
    exact fun j => (hg j).probe
  filter_upwards [hs, hp, he] with _ hs hp he
  apply Eq.trans _ he
  funext i
  rw [response_sum _ hs c _ hp]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem Wide.single {s : Hy (ℝ → κ → ℝ)}
    (h : Wide s) (hs : Ev (Continuous s)) (k : ℕ) (d : κ → ℝ) :
    ∃ (g : Hy (ℝ → ℝ)) (g₀ : ℝ → ℝ),
      Floats g g₀ ∧ Ev (sound s g = d ∧ ∀ n ≤ k, ∫ y, y ^ n * g y = 0) := by
  obtain ⟨g, g₀, hg, he⟩ := h.realize hs k (Sum.elim d 0)
  refine ⟨g, g₀, hg, ?_⟩
  filter_upwards [he, hg.probe] with _ he hg
  refine ⟨funext (fun i => congrFun he (.inl i)), fun n hn => ?_⟩
  rcases n.even_or_odd with h | ⟨m,rfl⟩
  · have he' := integral_neg_eq_self (fun y => y ^ n * g y) volume
    simp_rw [h.neg_pow, hg.odd _, mul_neg, integral_neg] at he'
    exact neg_eq_self.mp he'
  · simp_rw [mul_comm _ (g _)]
    have hm : m < k := by omega
    exact congrFun he (.inr ⟨m, hm⟩)

/-! ## Detection criterion

To actually test, choose a probe per coordinate so that the *prelimit*
model pairing gives the identity. The comparison estimate is needed
only for the mixed probe with a unit input.
-/

open Years
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design] [Dial]

abbrev StepType := S2 → ℝ → S2 → ℝ → Prop
abbrev Logbook := ℕ → S2 → Dial.V

structure Trial [Moment] [Tempo] (step : StepType) (T : ℝ → S2 → Dial.V)
    (h : Logbook) (n : ℕ) : Prop where
  cont : ∀ j : ℕ, (j : ℝ) ≤ listenHi → Continuous (h j)
  admits : Admits step T h
  lo : listenLo ≤ n
  hi : n ≤ listenHi

theorem reading_scale [Moment] [Tempo]
    (A : Dial.V →L[ℝ] Dial.V) (h : Logbook) (n : ℕ)
    (p : Palette) (a : ℝ) (u : Dial.V) :
    reading A h n (p.mix (a • u)) = a • reading A h n (p.mix u) := by
  have he (y : ℝ) : p.mix (a • u) y = a * p.mix u y := by
    rw [Palette.mix, Palette.mix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc a (u i) _
  simp only [reading, he, mul_smul, integral_smul, map_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

def unitTest [Moment] [Tempo] (step : StepType) (A : Dial.V →L[ℝ] Dial.V)
    (T : ℝ → S2 → Dial.V) (p : Palette) : Prop :=
  ∀ (h : Logbook) (n : ℕ), Trial step T h n →
    ∀ u : Dial.V, ‖u‖ = 1 → 1 ≤ cost * ‖reading A h n (p.mix u)‖

theorem detects_of_unit [Moment] [Tempo]
    {step : StepType} {A : Dial.V →L[ℝ] Dial.V}
    {T : ℝ → S2 → Dial.V} {p : Palette}
    (ht : unitTest step A T p) :
    Detects step A T p := by
  intro h hc had n lo hi u
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · exact hu.ge.trans (mul_nonneg cost_pos.le (norm_nonneg _))
  have hu' : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  have H := ht h n ⟨hc, had, lo, hi⟩ _ hu'
  rw [reading_scale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu),
    mul_left_comm cost, inv_mul_eq_div] at H
  exact (one_le_div₀ hu).mp H

abbrev Coords := Fin Dial.size → ℝ

variable [Scene] [Pace]
variable {s : Hy (ℝ → Coords)} {step : Hy StepType}
  {A : Hy (Dial.V →L[ℝ] Dial.V)} {T : Hy (ℝ → S2 → Dial.V)}

/-- Comparison: if observed response tiny then signal pairing infinitesimal. -/
def Listens (step : Hy StepType) (A : Hy (Dial.V →L[ℝ] Dial.V))
    (T : Hy (ℝ → S2 → Dial.V)) (s : Hy (ℝ → Coords)) : Prop :=
  ∀ (h : Hy Logbook) (n : Hy ℕ), Ev (Trial step T h n) →
    ∀ (g : Hy (ℝ → ℝ)) (g₀ : ℝ → ℝ), Floats g g₀ →
      Ev (cost * ‖reading A h n g‖ ≤ 1) → Near (𝓝 0) (sound s g)

theorem Listens.detects
    (hl : Listens step A T s) (hs : Ev (Continuous s))
    (p : Hy Palette) (p₀ : Palette) (hp : ∀ i, Floats (p i) (p₀ i))
    (hid : ∀ i, Ev (sound s (p i) = Pi.single i 1)) :
    Ev (Detects step A T p) := by
  suffices ht : Ev (unitTest step A T p) by
    filter_upwards [ht] with _ ht using detects_of_unit ht
  unfold unitTest
  refine ev_forall.mpr fun h => ev_forall.mpr fun n => ev_imp.mpr fun htr =>
    ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨u₀, hu₀, hun⟩ := (isCompact_sphere (0 : Dial.V) 1).exists_near (x := u)
    (by simpa only [Metric.mem_sphere, dist_zero_right] using hu)
  have hi i : Near (𝓝 (u₀ i)) (u i) :=
    hun.map_nhds (EuclideanSpace.proj i).continuous.continuousAt
  have hw : Floats (p.mix u) (p₀.mix u₀) :=
    floats_sum Finset.univ (f := fun i y => u i * p i y)
      (f₀ := fun i y => u₀ i * p₀ i y)
      fun i => (hp i).scale (hi i)
  by_contra hno
  have hsmall : Ev (cost * ‖reading A h n (p.mix u)‖ ≤ 1) := by
    filter_upwards [ev_not.mpr hno] with _ hno using (lt_of_not_ge hno).le
  have hh := hl _ _ htr _ _ hw hsmall
  have he : u₀ = 0 := by
    ext j
    refine Near.unique (hi j) ((Near.apply hh j).congr ?_)
    have hp' : Ev (∀ i, Probe (p i)) := by
      apply eventually_all.mpr
      exact fun i => (hp i).probe
    have hid' : Ev (∀ i, sound s (p i) = Pi.single i 1) := by
      apply eventually_all.mpr
      exact hid
    filter_upwards [hs, hp', hid'] with _ hs hp hid
    rw [show p.mix u = fun y => ∑ i, u i * p i y from rfl,
      sound_sum hs Finset.univ _ _ (fun i _ => hp i), Finset.sum_apply]
    simp only [hid, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [he, Metric.mem_sphere, dist_self] at hu₀
  exact zero_ne_one hu₀

/-! ## Saturating the moment orders -/

private def allowance [Moment] (k : ℕ) : ℝ := d ^ (-(1 / (k+1 : ℝ)))

omit [Dial] [Pace] in
private theorem large (k : ℕ) (C : ℝ) : Ev (C < allowance k) := by
  have hn : Near (𝓝 0) d := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [d_small.lt_mul hε] with _ h
    simpa only [abs_one, mul_one, Real.dist_eq, sub_zero] using h
  have hk : 0 < (k:ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  exact ((hn.within (s := Set.Ioi 0) (.of_forall d_pos)).map
    (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (one_div_pos.mpr hk)))).ev
    (eventually_gt_atTop C)

private structure ShapeTest [Moment] (k : ℕ) (f : ℝ → ℝ) : Prop where
  probe : Probe f
  supp : ∀ y, allowance k ≤ |y| → f y = 0
  tame : ∀ n ∈ Finset.range (k+1), ∀ y, |iteratedDeriv n f y| ≤ allowance k
  vanish : ∫ y, y ^ k * f y = 0

omit [Dial] [Pace] in
private theorem shape_test (hf : Floats f f₀) (k : ℕ)
    (h : Ev (∫ y, y ^ k * f y = 0)) : Ev (ShapeTest k f) := by
  obtain ⟨r, _, hr, _⟩ := hf.carrier
  have ht : Ev (∀ n ∈ Finset.range (k+1), ∀ y, |iteratedDeriv n f y| ≤ allowance k) := by
    apply (eventually_all_finset _).mpr
    intro n _
    obtain ⟨C, _, hC⟩ := hf.bound n
    filter_upwards [hC, large k C] with _ hC hl y using (hC y).trans hl.le
  filter_upwards [hf.probe, hr, large k r, ht, h] with _ hp hr hl ht h
  exact ⟨hp, fun y hy => hr y (hl.trans_le hy), ht, h⟩

omit [Dial] [Pace] in
private theorem choose_order (n : ℕ) (q : ℝ) (hq : 0 < q) :
    ∃ k : ℕ, n ≤ k ∧ Ev (allowance k ≤ d ^ (-q)) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hq
  have h : 1 / ((max n m : ℕ) + 1 : ℝ) ≤ q :=
    (one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one)
      (add_le_add_left (Nat.cast_le.mpr (le_max_right ..)) _)).trans hm.le
  exact ⟨_, le_max_left .., .of_forall
    (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (neg_le_neg h))⟩

omit [Pace] in
private theorem painted (p : Hy Palette) (h : ∀ k, Ev (∀ i, ShapeTest k (p i))) :
    WellPainted p := by
  refine @PaintOK.mk _ _ _ _ ⟨@p⟩ ?_ ?_ ?_ ?_
  · filter_upwards [h 0] with _ h i using ⟨(h i).probe.smooth, (h i).probe.odd⟩
  · intro q hq
    obtain ⟨k, _, hk⟩ := choose_order 0 q hq
    filter_upwards [h k, hk] with _ h hk i y hy using (h i).supp y (hk.trans hy)
  · intro q hq n
    obtain ⟨k, hn, hk⟩ := choose_order n q hq
    have hn' := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    filter_upwards [h k, hk] with _ h hk i y using ((h i).tame n hn' y).trans hk
  · intro n
    filter_upwards [h n] with _ h i using (h i).vanish

theorem Listens.paint (hl : Listens step A T s) (hs : Ev (Continuous s))
    (hw : Wide s) :
    ∃ p : Hy Palette, WellPainted p ∧ Ev (Detects step A T p) := by
  let test : Hy (ℕ → Palette → Prop) := fun k p =>
    Detects step A T p ∧ ∀ i, ShapeTest k (p i)
  have h (n : ℕ) : Ev (∃ p, ∀ k ≤ n, test k p) := by
    choose p p₀ hp hh using (fun i => hw.single hs n (Pi.single i 1))
    let u : Hy Palette := fun i => p i
    have hd := hl.detects hs u p₀ hp (fun i => (ev_and.mp (hh i)).1)
    have ht : Ev (∀ k ∈ Finset.range (n+1), ∀ i, ShapeTest k (p i)) := by
      apply (eventually_all_finset _).mpr
      intro k hk
      apply eventually_all.mpr
      intro i
      refine shape_test (hp i) k ?_
      filter_upwards [hh i] with _ hi using hi.2 k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    filter_upwards [hd, ht] with _ hd ht
    exact ⟨u, fun k hk => ⟨hd, ht k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩⟩
  obtain ⟨p, hp⟩ := sat test h
  exact ⟨p, painted p (fun k => (ev_and.mp (hp k)).2), (ev_and.mp (hp 0)).1⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect
