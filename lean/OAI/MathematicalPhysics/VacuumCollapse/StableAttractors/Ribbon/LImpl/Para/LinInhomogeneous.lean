module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinStage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

/-!
# Inhomogeneous paraxial solver

Circular Fourier expansion of vector data, truncated to nonzero modes up to B,
propagated mode-by-mode by Stage's `emit` (using transport-composed polarizations).
Endpoint and equation errors are negligible by quadratic beam estimates and
Fourier inversion. Working in contexts with time measured at the observation end,
all the test-function estimates include parameter derivatives.

* `Loop` shows Fourier truncation errors negligible even with parameters.
* `Active` pays angle costs from decay of the inputs in the frequency.
* `Datum` gives the deterministic harmonic Duhamel equations to be tested.
* `Problem` estimates solutions and errors on any site.
* Standard tests used in Lin.Theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance

open Filter MeasureTheory
open scoped Topology
open Complex (I)

/-! ## Fourier truncation -/

lemma mem_modes {s : Span} {j : Freq} : j ∈ modes s ↔ j ≠ 0 ∧ ‖j‖ ≤ s.B := by
  simp [modes]

lemma mode_bounds {s : Span} {j : Freq} (hj : j ∈ modes s) : 1 ≤ |tone j| ∧ |tone j| ≤ s.B := by
  obtain ⟨h0, hB⟩ := mem_modes.mp hj
  have h : j 0 ≠ 0 := fun hj ↦ h0 (funext fun i ↦ Subsingleton.elim 0 i ▸ hj)
  constructor
  · unfold tone
    exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr h)
  · simpa [tone, Int.norm_eq_abs] using (norm_le_pi_norm j 0).trans hB

lemma modes_card {s : Span} (h : 1 ≤ s.B) : ((modes s).card : ℝ) ≤ 3 * s.B := by
  have hb : 0 ≤ s.B := zero_le_one.trans h
  refine (Torus.card_lat hb 0 _ (fun j hj => ?_)).trans ?_
  · simpa [Torus.norm_lat] using (mem_modes.mp hj).2
  · rw [pow_one]; linarith

lemma modes_complete (s : Span) (j : Freq) (hj : ‖j‖ ≤ s.B * 1) : j ∈ insert 0 (modes s) := by
  rw [mul_one] at hj
  by_cases e : j = 0 <;> simp [mem_modes, hj, e]

section Circle

open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cmean (f : ℝ → E) : E := (2*π)⁻¹ • ∫ t in (0:ℝ)..(2*π), f t

lemma fc_mean {g : ℝ → ℂ} (hp : Function.Periodic g (2*π)) :
    Torus.fc (fun ψ : X 1 ↦ g (ψ 0)) 0 = cmean g := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hs : Torus.cube 1 = e ⁻¹' Set.Ioc (-π) π := by
    ext x
    change (∀ i, x i ∈ Set.Ioc (-π) π) ↔ x 0 ∈ Set.Ioc (-π) π
    exact ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩
  have he : (∫ x in Torus.cube 1, g (x 0)) = ∫ t in -π..π, g t := by
    rw [hs, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      e.measurableEmbedding g _
  rw [Torus.fc_apply_zero, Torus.μ, Torus.cvol, pow_one]
  rw [integral_smul_measure, he, ENNReal.toReal_ofReal (by positivity), cmean]
  have h := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at h
  rw [h]

lemma wave_eq (j : Freq) (x : X 1) : Torus.wave (Torus.lat j) x = wave j (x 0) := by
  simp [wave, tone, Torus.wave, dotProduct, Torus.lat, mul_assoc]

lemma wave_periodic (j : Freq) : Function.Periodic (wave j) (2*π) := by
  intro ψ
  simpa [wave_eq, Torus.step] using Torus.per_wave j (fun _ ↦ ψ) (fun _ ↦ 1)

variable [FiniteDimensional ℝ E]

theorem Datum.solve_osc (d : Datum E) :
    Cyc.Per d.solve ∧ ∀ x, Cyc.mean d.solve x = 0 := by
  refine ⟨fun x ψ ↦ by simp only [solve, fun j => wave_periodic j ψ], ?_⟩
  intro x
  let μ := volume.restrict (Set.Ioc 0 (2*π))
  have hn : 0 ≤ 2*π := by positivity
  have h j (hj : j ∈ modes d.s) : HasIntegral μ (wave j) 0 := by
    have e : cmean (wave j) = 0 := by
      rw [← fc_mean (wave_periodic j), ← funext (wave_eq j), Torus.fc_wave,
        Pi.single_eq_of_ne (mem_modes.mp hj).1.symm]
    have hc : Continuous (wave j) := by unfold wave; fun_prop
    refine ⟨hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self, ?_⟩
    simpa [μ, cmean, intervalIntegral.integral_of_le hn, smul_eq_zero, Real.pi_ne_zero] using e
  let := FiniteDimensional.complete ℝ E
  rw [Cyc.mean, intervalIntegral.integral_of_le hn]
  unfold solve
  rw [(HasIntegral.sum (s := Finset.univ) fun i _ ↦
      HasIntegral.sum fun j hj ↦ (h j hj).clm (d.response i j x)).eq]
  simp

def trig (i : Idx E) (j : Freq) (f : ℝ → E) : Pol E :=
  twist (outC i) (coeff i j f)

def tailC (s : Span) (i : Idx E) (f : ℝ → E) (ψ : ℝ) : ℂ :=
  inC i (f ψ) - ∑ j ∈ insert 0 (modes s),
    Torus.wave (Torus.lat j) (fun _ ↦ ψ) * coeff i j f

lemma trig_sum (s : Span) {f : ℝ → E}
    (hp : Function.Periodic f (2*π)) (hf : IntervalIntegrable f volume 0 (2*π))
    (ψ : ℝ) :
    (∑ i, ∑ j ∈ modes s, trig i j f (wave j ψ)) - (f ψ - cmean f) =
      ∑ i, outC i (-tailC s i f ψ) := by
  let := FiniteDimensional.complete ℝ E
  have nz : 0 ∉ modes s := Finset.notMem_erase _ _
  have h (i : Idx E) :
      outC i (-tailC s i f ψ) =
      (∑ j ∈ modes s, trig i j f (wave j ψ)) - Auer.incl E i (Auer.proj E i (f ψ - cmean f)) := by
    change _ = _ - outC i (inC i (f ψ - cmean f))
    have c : coeff i 0 f = inC i (cmean f) := by
      refine (fc_mean (hp.comp (inC i))).trans ?_
      rw [cmean, cmean, map_smul, ← (inC i).intervalIntegral_comp_comm hf]
      rfl
    have w0 : wave 0 ψ = 1 := by simp [wave, tone]
    simp only [tailC, wave_eq, Finset.sum_insert nz, c, w0, one_mul,
      map_sub, map_add, map_neg, map_sum, trig, twist_apply]
    abel
  simp only [h, Finset.sum_sub_distrib, Auer.sum]

end Circle

variable {ι E : Type} {K : Scale}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section

open scoped Real

structure Loop (D : Box K ι) (f : ℋ (D.E → ℝ → E)) (a : ℋ ℝ) : Prop where
  per : D.Near (fun z ↦ Function.Periodic (f z) (2*π))
  reg : ∀ r : ℋ ℝ, (D.more r (fun _ ↦ 1)).S (Function.uncurry f) a

namespace Loop

variable {D : Box K ι} {f : ℋ (D.E → ℝ → E)} {a : ℋ ℝ} (h : Loop D f a)
include h

lemma cont : D.Near (fun z ↦ IntervalIntegrable (f z) volume 0 (2*π)) := by
  have c := D.near_compact (p := fun z r ↦ CAt 0 (f z) r) (fun _ ↦ 1)
    (U := Set.uIcc 0 (2*π)) (by evt []; exact isCompact_uIcc)
    (fun r _ ↦ D.near_slice 0 _ (f := Function.uncurry f) (h.reg r).uc)
  exact c.imp (.all fun _ hz ↦ ContinuousOn.intervalIntegrable
    (fun r hr ↦ (hz r hr).continuousAt.continuousWithinAt))

variable [FiniteDimensional ℝ E]

lemma per1 (i : Idx E) : D.Near (fun z ↦ Torus.Per (fun ψ : X 1 ↦ inC i (f z (ψ 0)))) := by
  apply h.per.imp
  evt []
  intro z hz x j
  apply congrArg
  simpa only [Pi.add_apply, Torus.step, Pi.smul_apply, Torus.lat,
    smul_eq_mul, mul_comm (2*π), zsmul_eq_mul] using hz.zsmul (j 0) (x 0)

lemma reg1 (i : Idx E) (y : ℋ (X 1)) :
    (D.more y (fun _ ↦ 1)).S (fun z ↦ inC i (f z.1 (z.2 0))) a := by
  have d : (D.more y (fun _ ↦ 1)).D (fun z ↦ z.2 0) 1 :=
    D.fresh_coord 0 (by dominance only)
  exact (((D.drop _ _).pair (Ev.all rfl) d.fits_one).pull (h.reg _)).clm _

lemma coeff_sym (i : Idx E) {j : ℋ Freq} (hj : Ev (tone j ≠ 0)) (n : ℕ) :
    D.S (fun z ↦ coeff i j (f z)) (a / tone j ^ n) := by
  have g := Torus.sym_param_fc 1 (Ev.all fun _ ↦ one_pos)
    (f := fun z ↦ inC i (f z.1 (z.2 0))) (h.per1 i) (h.reg1 i) j n
  simp only [div_one] at g
  apply g.mono
  have l : Ev (|tone j| ≤ Torus.br (Torus.lat j)) := .all (Torus.abs_apply_le_wt j 0)
  dominance only [l, hj]

lemma tail_sym (s : ℋ Span) (hs : Ev (0 < s.B)) (i : Idx E)
    {ψ : ℋ (D.E → ℝ)} (d : D.D ψ 1) (n : ℕ) :
    D.S (fun z ↦ tailC s i (f z) (ψ z)) (a / s.B ^ n) := by
  let y : ℋ (X 1) := fun _ ↦ ψ D.x
  have g := Torus.sym_partial_series 1 (Ev.all le_rfl)
    (f := fun z ↦ inC i (f z.1 (z.2 0))) (h.per1 i) (h.reg1 i) (insert 0 (modes s))
    hs (Ev.all (modes_complete s)) y n
  have m : D.Map (D.more y (fun _ ↦ 1)) (fun z ↦ (z, fun _ ↦ ψ z)) := by
    have d' : D.D (fun z (_ : Fin 1) ↦ ψ z) 1 := Gauge.Drift.pi (fun _ ↦ d)
    exact D.refl.pair (Ev.all rfl) d'.fits_one
  exact m.pull (g.mono (by dominance only))

lemma reconstruction (s : ℋ Span) (hs : Ev (0 < s.B)) (hb : ¬ K.g.Dom s.B 1)
    {ψ : ℋ (D.E → ℝ)} (d : D.D ψ 1) :
    D.Tiny (fun z ↦ (∑ i, ∑ j ∈ modes s, trig i j (f z) (wave j (ψ z))) -
      (f z (ψ z) - cmean (f z))) a := by
  apply Box.Tiny.decay s.B hb
  intro n
  have g : D.S (fun z ↦ ∑ i, outC i (-tailC s i (f z) (ψ z))) (a / s.B ^ n) :=
    Gauge.Sym.sum _ (f := fun i z ↦ outC i (-tailC s i (f z) (ψ z)))
      fun i _ ↦ (h.tail_sym s hs i d n).neg.clm _
  apply g.congr
  evt [h.per, h.cont] with hp hc
  exact (hp.and hc).mono fun z hz ↦ trig_sum s hz.1 hz.2 _

end Loop
end

open Box hiding br
open Stage

variable {T : Test ι} {D : Box T.K ι}

/-! ## Costs of a mode -/

structure Active (T : Test ι) (j : ℋ Freq) : Prop where
  v : T.Valid
  mem : Ev (j ∈ modes T.s)

namespace Active
variable {j : ℋ Freq} (a : Active T j)
include a

lemma bounds : Ev (1 ≤ |tone j|) ∧ Ev (|tone j| ≤ T.s.B) :=
  ⟨a.mem.mono fun h ↦ (mode_bounds h).1, a.mem.mono fun h ↦ (mode_bounds h).2⟩

lemma nz : Ev (tone j ≠ 0) := by dominance only [a.bounds]

lemma lo : T.K.g.Dom (1 : ℋ ℝ) (tone j) := by dominance only [a.bounds]

lemma scale : ScaleOK T (T.s.B / tone j) :=
  ⟨by dominance only [a.bounds], by dominance only [a.bounds]⟩

lemma modt : T.K.Modt (tone j) := by dominance only [a.bounds, a.v.B_modt]

lemma speed_ne : Ev (speed T.s j ≠ 0) := by
  unfold speed
  dominance only [a.nz, a.v.lam_pos]

variable {ψ : ℋ (D.E → ℝ)} (d : D.D ψ 1)
include d

lemma wave_up : (D.up (tone j)).S (fun z ↦ wave j (ψ z)) 1 := by
  have d' : (D.up (tone j)).D ψ (tone j)⁻¹ := drift_up d a.lo (by dominance only [a.lo])
  have p : (D.up (tone j)).D (fun z ↦ tone j * ψ z) 1 :=
    drift_smul d' (a := tone j) (by dominance only)
  refine p.phase.congr ?_
  evt []
  filter_upwards with z
  rw [wave, Complex.ofReal_mul, mul_assoc, mul_comm I]

variable {b : ℋ (D.E → Pol E)} {s : ℋ ℝ}

lemma wave_tiny (hb : D.Tiny b s) : D.Tiny (fun z ↦ b z (wave j (ψ z))) s := by
  apply Tiny.down (tone j) a.modt
  intro ε hε
  exact (((D.pay_up a.lo).pull (hb ε hε)).eval (a.wave_up d)).mono (by dominance only)

lemma wave_sym (hb : ∀ n : ℕ, D.S b (s / tone j^n)) : D.S (fun z ↦ b z (wave j (ψ z))) s := by
  exact absorb (tone j) fun n ↦
    (((D.pay_up a.lo).pull (hb n)).eval (a.wave_up d)).mono (by dominance only)

end Active

lemma modes_sum_sym (v : T.Valid) {s : ℋ ℝ} (g : ℋ (Idx E → Freq → D.E → E))
    (h : ∀ i {j : ℋ Freq}, Active T j → D.S (g i j) s) :
    D.S (fun z ↦ ∑ i, ∑ j ∈ modes T.s, g i j z) (T.s.B * s) := by
  apply Gauge.Sym.sum _ (f := fun i z ↦ ∑ j ∈ modes T.s, g i j z)
  intro i _
  have a := Gauge.sym_finsetSum_card (modes T.s) (f := fun z j ↦ g i j z)
    (fun _ hj ↦ h i ⟨v, hj⟩)
  refine a.mono ?_
  have b : Ev (1 ≤ T.s.B) := by dominance only [v.B_pos, v.B_wide]
  have c : T.K.g.Dom ((modes T.s).card : ℋ ℝ) (3 * T.s.B) := by
    apply Gauge.Dom.of_le
    evt [b]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (modes_card b).trans (le_abs_self _)
  dominance +defeq only [c]

/-- Reconstruct even after termwise perturbation of polarizations by tiny. -/
lemma Loop.reconstruction' [FiniteDimensional ℝ E] (v : T.Valid)
    {f : ℋ (D.E → ℝ → E)} {ψ : ℋ (D.E → ℝ)} {s : ℋ ℝ} (h : Loop D f s) (d : D.D ψ 1)
    (g : ℋ (Idx E → Freq → D.E → Pol E))
    (hg : ∀ (i : Idx E) {j : ℋ Freq}, Active T j →
      D.Tiny (fun z ↦ g i j z - trig i j (f z)) s) :
    D.Tiny (fun z ↦ (∑ i, ∑ j ∈ modes T.s, g i j z (wave j (ψ z))) -
      (f z (ψ z) - cmean (f z))) s := by
  let r : ℋ (Idx E → Freq → D.E → E) :=
    fun i j z ↦ (g i j z - trig i j (f z)) (wave j (ψ z))
  have e : D.Tiny (fun z ↦ ∑ i, ∑ j ∈ modes T.s, r i j z) s := by
    intro ε hε
    have ne : ¬ T.K.Negl (ε / T.s.B) := by dominance only [v.B_pos, v.B_modt, hε]
    exact (modes_sum_sym v r (fun i _ a ↦ a.wave_tiny d (hg i a) _ ne)).mono (by dominance only)
  refine (e.add (h.reconstruction T.s v.B_pos v.B_wide d)).congr ?_
  evt []
  filter_upwards with z
  simp only [r, sub_apply, Finset.sum_sub_distrib, sub_add_sub_cancel]

/-! ## The exact equations to test -/

variable [FiniteDimensional ℝ E]

namespace Datum

open Duhamel (harm response_apply)
variable (d : Datum E) (i : Idx E) (j : Freq)

def sol := harm (tone j) (d.response i j)

/-- Endpoint term after Duhamel. -/
def endpt (x : X 4) : Pol E :=
  twist (d.v i j (x 3) x) (d.ν j x)

def solves (x : X 4) : Prop :=
  ∀ ψ, CAt 2 (d.sol i j) (x, ψ) ∧
    d.H.apply d.s (d.sol i j) (x, ψ) = d.endpt i j x (wave j ψ)

def homogeneous (g : X 4 → Pol E) (x : X 4) : Prop :=
  ∀ ψ, d.H.apply d.s (harm (tone j) g) (x, ψ) = 0

lemma solves_of {x : X 4}
    (hu : CAt 2 (d.u i j) x)
    (pu : d.homogeneous j (d.u i j) x)
    (hv : ∀ r ∈ Set.uIcc d.s.lo (x 3),
      CAt 2 (Function.uncurry (d.v i j)) (r, x) ∧ d.homogeneous j (d.v i j r) x) :
    d.solves i j x := by
  intro ψ
  let := FiniteDimensional.complete ℝ E
  obtain ⟨a, b⟩ := response_apply d.H d.s (z := (x, ψ)) (tone j) (d.u i j) (d.v i j) hu
    (fun r hr ↦ (hv r hr).1) (pu ψ) (fun r hr ↦ (hv r hr).2 ψ)
  refine ⟨a, b.trans ?_⟩
  rw [endpt, twist_apply, ← map_smul]
  congr 1
  rw [Complex.real_smul, wave, ν, speed]
  push_cast
  ring

lemma equation {x : X 4}
    (h : ∀ i, ∀ j ∈ modes d.s, d.solves i j x) (ψ : ℝ) :
    d.H.apply d.s d.solve (x, ψ) =
      ∑ i, ∑ j ∈ modes d.s, d.endpt i j x (wave j ψ) := by
  have hh := d.H.local2 d.s (x, ψ)
  refine (hh.on_sum (f := fun i z ↦ ∑ j ∈ modes d.s, d.sol i j z) _
    (fun i _ ↦ ContDiffAt.sum fun j hj ↦ (h i j hj ψ).1)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ (hh.on_sum _ (fun j hj ↦ (h i j hj ψ).1)).trans
    (Finset.sum_congr rfl fun j hj ↦ (h i j hj ψ).2)

lemma endpt_sub_trig (x : X 4) (hx : d.ν j x ≠ 0) :
    d.endpt i j x - trig i j (fun ψ ↦ d.f (x, ψ)) =
      twist (d.v i j (x 3) x - twist (outC i) (d.source i j (x 3) (Fin.init x))) (d.ν j x) := by
  ext1
  simp only [source, snoc_init, endpt, trig, sub_apply, twist_apply, mul_assoc,
    mul_inv_cancel_left₀ hx]

end Datum

/-! ## Estimates in context -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]

structure Problem (T : Test ι) (p : ℋ P) (H : ℋ (P → Lead E)) (A : ℋ (X 4 → ℝ))
    extends Kit T p H A where
  h0 : ℋ (P → X 3 × ℝ → E)
  f : ℋ (P → X 4 × ℝ → E)
  p0 : Ev (∀ᶠ v in 𝓝 p, Cyc.Per (h0 v))
  pf : Ev (∀ᶠ v in 𝓝 p, Cyc.Per (f v))
  d0 : T.BdryAng p h0 T.s.lo A
  df : T.H p f (fun x ↦ A x / T.s.ℓ ^ 2)

variable {p : ℋ P} {H : ℋ (P → Lead E)} {A : ℋ (X 4 → ℝ)}
  {C : Stage T p H A} {π : ℋ (D.E → P)} {x : ℋ (D.E → X 4)}

omit [FiniteDimensional ℝ E] in
lemma Site.freshTime (S : Site C D π x) {y : ℋ ℝ}
    (hy : Ev (y ∈ Set.uIcc T.s.lo (x D.x 3))) :
    C.Time (D.more y (fun _ ↦ T.R)) (fun z ↦ z.2) ∧ C.Before y (x D.x 3) := by
  refine ⟨C.W.fresh D (C.ok_seg C.ok_lo S.ok hy), .inl ?_⟩
  evt [hy, S.inside.time.lo_le] with hy h
  rw [Set.uIcc_of_le h] at hy
  exact hy.2

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma nearJoint (D : Box K ι) (y : ℋ ℝ) (c : ℋ (Unit → ℝ))
    (x : ℋ (X 4)) (b : ℋ (X 4))
    (g : ℋ (D.E → ℝ → X 4 → E))
    (h : UCAt ⊤ (fun z : (D.E × ℝ) × X 4 ↦ g z.1.1 z.1.2 z.2) ((D.x, y), x)) :
    ((D.more y c).more x b).Near
      (fun z ↦ CAt 2 (Function.uncurry (g z.1.1)) (z.1.2, z.2)) := by
  evt [h 2 le_top] with h
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.comp (z.1.2, z.2) (f := fun p ↦ ((z.1.1, p.1), p.2)) (by fun_prop)

namespace Problem

variable (PDE : Problem T p H A)

def data : ℋ (P → Datum E) :=
  fun q ↦ ⟨H q, T.s, PDE.h0 q, PDE.f q⟩

section
open scoped EvRW
variable (S : Site C D π x)
include S
omit [FiniteDimensional ℝ E]

lemma initial (e : Ev (x D.x 3 = T.s.lo)) (n : ℕ) :
    Loop D (fun z ψ ↦ PDE.h0 (π z) (Fin.init (x z), ψ))
      (C.mass (x D.x 3) / br T.s (x D.x)^n) where
  per := (S.map.pullNear PDE.p0).imp (.all fun _ h ↦ h _)
  reg y := by
    have k := PDE.d0 (Fin.init (x D.x))
    unfold Test.J at k
    evrw [← e] at k
    simp only [snoc_init] at k
    have w := D.drop y (fun _ ↦ 1)
    have m := (w.thenMap (S.place.at_map S.ok)).pair (Ev.all rfl)
      ((w.pullFits S.init_fits).prodMk (D.fresh y _))
    exact (m.pull (k S.inside.1 y (C.m+n))).mono (S.toHere.feed n)

lemma force (n : ℕ) :
    Loop D (fun z ψ ↦ PDE.f (π z) (x z, ψ))
      (C.mass (x D.x 3) / T.s.ℓ^2 / br T.s (x D.x)^n) where
  per := (S.map.pullNear PDE.pf).imp (.all fun _ h ↦ h _)
  reg y := by
    have w := D.drop y (fun _ ↦ 1)
    have m := (w.thenMap (S.place.at_map S.ok)).pair (Ev.all rfl)
      ((w.pullFits S.fits).prodMk (D.fresh y _))
    exact (m.pull (PDE.df _ S.inside y (C.m+n))).mono
      (by dominance only [S.toHere.feed n])

end

variable (i : Idx E) {j : ℋ Freq} (a : Active T j)
include a

section
variable (C D π)

-- Mode decay sharpens the transverse decay from width B
-- to width |B/j| as required for the seed estimates.

lemma initial_input (m : ℕ) :
    Input C D π (fun _ ↦ T.s.lo) (fun z ↦ (PDE.data (π z)).initial i j)
      (T.s.B / tone j) (1 / tone j^m) where
  hh := a.scale
  time := C.W.fixed D C.ok_lo
  get {_} {_} _ {_} S e n := by
    refine ((PDE.initial S (e.mono fun h ↦ h _) n).coeff_sym i a.nz (n+m)).mono ?_
    unfold Stage.br
    dominance only [a.bounds, a.v.B_pos]

end

lemma force_input (π : ℋ (D.E → P)) {r : ℋ (D.E → ℝ)} (hr : C.Time D r) (m : ℕ) :
    Input C D π r (fun z ↦ (PDE.data (π z)).source i j (r z))
      (T.s.B / tone j) (T.s.B / tone j^m) where
  hh := a.scale
  time := hr
  get {D'} {φ} _ {x} S e n := by
    have g := (PDE.force S n).coeff_sym i a.nz (n+m)
    have v := (S.place.inv S.time).clm Complex.ofRealCLM
    have k : D'.S (fun _ ↦ (speed T.s j)⁻¹) T.s.lam :=
      .const (by unfold speed; dominance only [a.lo])
    refine (((v.mul k).mul g).mono ?_).congr ?_
    · unfold Stage.br Span.lam
      dominance only [a.bounds, C.v.sep]
    · evt [e]
      filter_upwards with z
      rw [← e, Datum.source]
      simp only [snoc_init, Datum.ν, mul_inv, Complex.ofRealCLM_apply, Complex.ofReal_inv]
      rfl

variable (S : Site C D π x)
include S

lemma v_sym {r : ℋ (D.E → ℝ)} (hr : C.Time D r) (ho : C.Before (r D.x) (x D.x 3))
    (m n : ℕ) :
    D.S (fun z ↦ (PDE.data (π z)).v i j (r z) (x z))
      (C.mass (x D.x 3) * T.s.B^7 / br T.s (x D.x)^n / tone j^m) := by
  let := FiniteDimensional.complete ℝ E
  have h := (PDE.force_input i a π hr m).emit_sym S ho (outC i) n
  exact h.mono (by dominance only)

lemma response_sym (m n : ℕ) :
    D.S (fun z ↦ (PDE.data (π z)).response i j (x z))
      (C.mass (x D.x 3) * T.s.B^7 / br T.s (x D.x)^n / tone j^m) := by
  let := FiniteDimensional.complete ℝ E
  change D.S (fun z ↦ (PDE.data (π z)).u i j (x z) +
    ∫ r in T.s.lo..(x z 3), (PDE.data (π z)).v i j r (x z)) _
  apply Gauge.Sym.add
  · have h := (PDE.initial_input D C π i a m).emit_sym S (C.lo_before S.ok) (outC i) n
    exact h.mono (by dominance only [a.v.B_wide])
  · refine D.interval (f := fun z r ↦ (PDE.data (π z)).v i j r (x z))
      ?_ ?_ (.const _) S.time.d (fun y hy ↦ ?_)
    · change T.K.g.Dom _ T.R; dominance only [C.v.sep]
    · exact C.W.length C.ok_lo S.ok
    · exact PDE.v_sym i a (S.withTime y) (S.freshTime hy).1 (S.freshTime hy).2 m n

-- Joint regularity to justify Duhamel: also vary output point independently.

lemma v_reg {y : ℋ ℝ} (hy : Ev (y ∈ Set.uIcc T.s.lo (x D.x 3))) :
    (D.more y (fun _ ↦ T.R)).Near
      (fun z ↦ CAt 2 (Function.uncurry ((PDE.data (π z.1)).v i j)) (z.2, x z.1)) := by
  let D' := D.more y (fun _ ↦ T.R)
  have S' := S.withTime y
  obtain ⟨hr, ho⟩ := S.freshTime hy
  have g := PDE.v_sym i a (S.toHere.fresh S'.map) (hr.pull (D'.drop _ _)) ho 0 0
  have g' := nearJoint D y (fun _ ↦ T.R) (x D.x) (T.s.core T.R)
    (fun z ↦ (PDE.data (π z)).v i j) g.uc
  exact ((D'.refl.pair (Ev.all rfl) S'.fits).pullNear g' : _)

lemma solves : D.Near (fun z ↦ (PDE.data (π z)).solves i j (x z)) := by
  let := FiniteDimensional.complete ℝ E
  have hv : D.Near (fun z ↦ ∀ r ∈ Set.uIcc T.s.lo (x z 3),
      let d := PDE.data (π z)
      CAt 2 (Function.uncurry (d.v i j)) (r, x z) ∧
        d.homogeneous j (d.v i j r) (x z)) := by
    refine D.near_interval (fun _ ↦ T.R) (by evt []; exact continuousAt_const)
      S.time.d.uc.continuous (fun y hy ↦ ?_)
    obtain ⟨hr, ho⟩ := S.freshTime hy
    have q := PDE.force_input i a (fun z : D.E × ℝ ↦ π z.1) hr 0
    exact (PDE.v_reg i a S hy).and (q.emit_apply (S.withTime y) ho (outC i) a.nz (.all rfl))
  have g := PDE.initial_input D C π i a 0
  have hu := g.emit_reg S (C.lo_before S.ok) (outC i)
  have pu := g.emit_apply S (C.lo_before S.ok) (outC i) a.nz (Ev.all rfl)
  exact ((hu.and pu).and hv).imp (.all fun z hz ↦ Datum.solves_of _ i j hz.1.1 hz.1.2 hz.2)

-- The two endpoint errors, as polarizations (i.e., before modulation).

lemma response_initial (e : Ev (∀ z, x z 3 = T.s.lo)) :
    D.Tiny (fun z ↦ (PDE.data (π z)).response i j (x z) -
      trig i j (fun r ↦ PDE.h0 (π z) (Fin.init (x z), r)))
      (C.mass (x D.x 3)) := by
  have h := (PDE.initial_input D C π i a 0).emit_at S e (outC i)
  refine (h.mono (by dominance only)).congr ?_
  evt [e]
  filter_upwards with z
  rw [Datum.response, show x z 3 = (PDE.data (π z)).s.lo from e z,
    intervalIntegral.integral_same, add_zero]
  rfl

lemma endpt :
    D.Tiny (fun z ↦ (PDE.data (π z)).endpt i j (x z) -
      trig i j (fun r ↦ PDE.f (π z) (x z, r)))
      (C.mass (x D.x 3) / T.s.ℓ^2) := by
  have h := (PDE.force_input i a π S.time 0).emit_at S (Ev.all fun _ ↦ rfl) (outC i)
  have c : D.S (fun _ ↦ speed T.s j) (tone j / T.s.lam) := .const (by
    unfold speed; dominance only)
  have ν := ((S.place.a_sym S.time).clm Complex.ofRealCLM).mul c
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h.extract
  refine (((ν.clm twistL).eval h).mono ?_).congr ?_
  · unfold Span.lam
    dominance only [hδ, hε, a.modt, C.v.sep]
  · evt [S.place.ne S.time, a.speed_ne] with ha hj
    filter_upwards [ha] with z hz
    exact (PDE.data (π z)).endpt_sub_trig i j (x z)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) hj)

variable {ψ : ℋ (D.E → ℝ)} (d : D.D ψ 1)
include d

lemma sol_sym (n : ℕ) :
    D.S (fun z ↦ (PDE.data (π z)).sol i j (x z, ψ z))
      (C.mass (x D.x 3) * T.s.B^7 / br T.s (x D.x)^n) :=
  a.wave_sym d (fun m ↦ PDE.response_sym i a S m n)

omit a

def soln : ℋ (P → X 4 × ℝ → E) :=
  fun q ↦ (PDE.data q).solve

lemma solution_sym :
    D.S (fun z ↦ PDE.soln (π z) (x z, ψ z))
      (A (x D.x)*T.R^100 * (T.s.rc (x D.x) * T.s.rh (x D.x))^C.m) := by
  have h := modes_sum_sym C.v (fun i j z ↦ (PDE.data (π z)).sol i j (x z, ψ z))
    (fun i {_} a ↦ PDE.sol_sym i a S d (2*C.m))
  exact h.mono (by dominance only [S.toHere.readout, C.v.sep])

lemma solution_initial (e : Ev (∀ z, x z 3 = T.s.lo)) :
    D.Tiny (fun z ↦ PDE.soln (π z) (x z, ψ z) -
      Cyc.osc (PDE.h0 (π z)) (Fin.init (x z), ψ z)) (C.mass (x D.x 3)) := by
  have h := PDE.initial S (e.mono fun h ↦ h _) 0
  simp only [pow_zero, div_one] at h
  exact h.reconstruction' C.v d (fun i j z ↦ (PDE.data (π z)).response i j (x z))
    (fun i {_} a ↦ PDE.response_initial i a S e)

omit d in
lemma solves_all : D.Near (fun z ↦ ∀ i, ∀ j ∈ modes T.s, (PDE.data (π z)).solves i j (x z)) := by
  have h : Ev (∀ i, ∀ j ∈ modes T.s, ∀ᶠ z in 𝓝 D.x, (PDE.data (π z)).solves i j (x z)) :=
    Ev.forall_finite.mpr (fun i ↦ Ev.forall_iff.mpr (fun j ↦ Ev.imp_iff.mpr (fun hj ↦
      PDE.solves i ⟨C.v, hj⟩ S)))
  evt [h]
  exact eventually_all.mpr (fun i ↦ (eventually_all_finset _).mpr (h i))

lemma residual :
    D.Tiny (fun z ↦ (H (π z)).apply T.s (PDE.soln (π z)) (x z, ψ z) -
      Cyc.osc (PDE.f (π z)) (x z, ψ z)) (C.mass (x D.x 3)) := by
  have h := PDE.force S 0
  simp only [pow_zero, div_one] at h
  have g := h.reconstruction' C.v d (fun i j z ↦ (PDE.data (π z)).endpt i j (x z))
    (fun i {_} a ↦ PDE.endpt i a S)
  refine (g.relax (T.s.ℓ^2)⁻¹ (by dominance only [C.v.sep]) (by dominance only)).congr ?_
  evt [PDE.solves_all S] with h
  filter_upwards [h] with z hz
  exact congrArg (· - _) ((PDE.data (π z)).equation hz (ψ z))

end Problem

/-! ## Standard tests -/

omit [FiniteDimensional ℝ E] in
lemma Here.angular {x : ℋ (X 4)} (h : Here C x) (ψ : ℋ ℝ) :
    let D := (C.base C.clock).more (x, ψ) (Test.ang (T.s.core T.R))
    Site C D (fun z ↦ z.1) (fun z ↦ z.2.1) ∧ D.D (fun z ↦ z.2.2) 1 := by
  let B := C.base C.clock
  exact ⟨⟨h, B.drop _ _, (B.fresh _ _).fst⟩,
    B.fresh_coord (Sum.inr ()) (by simp only [Test.ang, Sum.elim_inr, one_mul]; exact .refl)⟩

omit [FiniteDimensional ℝ E] in
lemma Here.bdryAng {y : ℋ (X 3)} {r : ℋ ℝ} (h : Here C (Fin.snoc y r)) (ψ : ℋ ℝ) :
    let D := (C.base C.clock).more (y, ψ) (Test.ang (Fin.init (T.s.core T.R)))
    Site C D (fun z ↦ z.1) (fun z ↦ Fin.snoc z.2.1 r) ∧ D.D (fun z ↦ z.2.2) 1 := by
  let B := C.base C.clock
  exact ⟨h.boundary (B.drop _ _) (B.fresh _ _).fst,
    B.fresh_coord (Sum.inr ()) (by simp only [Test.ang, Sum.elim_inr, one_mul]; exact .refl)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para
