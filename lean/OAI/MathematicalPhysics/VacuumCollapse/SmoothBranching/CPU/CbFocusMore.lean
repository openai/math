module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Slicing; masks and finite synthesis arguments

* `FoundK.slice`, passing to a spatial slice by Fubini. No derivative
  estimates on the field needed; slice masks of the correct spatial
  type, and a precise volume gain.

Then a part of the implementation of `FocusTheory` (namespace `FocusEst`):

* Scalarization, constructing plateau masks of good mass.
* Passing to finer resolution by averaging translated masks.
* Tools for deriving finite mode synthesis from decay estimates.
* Consequences of finite synthesis (`FocusEst.Kit`). A common
  mode-extraction lemma keeps track of both price and frequency.
  We use it for multiplication, composition with arbitrary
  continuous maps, and coarsening.

The point of this order of proof: finite synthesis will be
proved separately using the jet calculus and Fourier analysis,
and is the main input for much of the phase-space calculus.
Its two sharp aspects are price and frequency, both of which
we will need when changing resolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Grow

open MeasureTheory Ultra Param
open Micro (cis)
open scoped ContDiff FastInstances

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

namespace FocusEst

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  rw [Micro.cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

end FocusEst

/-! ## Slicing -/

section Slice
open SmoothBranching.Extensions

private theorem tx_integral {f : V (n + 1) → ℂ} (hf : Integrable f) :
    ∫ z, f z = ∫ t, ∫ y, f (tx t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove _ 0).symm _
  refine ((h.integral_comp' f).symm.trans
    (integral_prod _ ((h.integrable_comp_emb e.symm.measurableEmbedding).mpr hf))).trans ?_
  have e' (t : ℝ) (y : V n) : e.symm (t, y) = tx t y := by
    apply e.injective
    rw [MeasurableEquiv.apply_symm_apply]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    change y i = tx t y ((0 : Fin (n + 1)).succAbove i)
    simp
  simp only [e']

private theorem tx_cis (k : V (n + 1)) (t : ℝ) (y : V n) :
    cis (-(k ⬝ᵥ tx t y)) = cis (-(k 0 * t)) * cis (-(sp k ⬝ᵥ y)) := by
  have h : k ⬝ᵥ tx t y = k 0 * t + sp k ⬝ᵥ y := by
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp [sp]
  rw [h, neg_add]
  unfold Micro.cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem tx_cd_bound (t : ℝ) {χ : V (n + 1) → ℂ} {l : ℕ} (hc : ContDiff ℝ l χ)
    (y : V n) :
    ‖iteratedFDeriv ℝ l (fun y ↦ χ (tx t y)) y‖ ≤
      ‖iteratedFDeriv ℝ l χ (tx t y)‖ := by
  let L := (txCLE n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun z ↦ ?_
    change ‖tx 0 z‖ ≤ _
    simp [norm_tx]
  have e (z : V n) : tx t z = L z + tx t 0 := by
    change _ = tx 0 z + _
    rw [← tx_add, zero_add, add_zero]
  rw [funext e]
  let f := fun z ↦ χ (z + tx t 0)
  change ‖iteratedFDeriv ℝ l (f ∘ L) y‖ ≤ _
  have h : ContDiff ℝ l f := hc.comp (contDiff_id.add contDiff_const)
  rw [L.iteratedFDeriv_comp_right h y le_rfl]
  unfold f
  rw [iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

variable [Scale] {x : Hy (V (n + 1))} {p : Hy ℝ}

private theorem mic_tx_pair {t : Hy ℝ} {y : Hy (V n)} :
    Mic p x (tx t y) ↔ Mic p (x 0) t ∧ Mic p (sp x) y := by
  have e (x : V (n + 1)) (t : ℝ) (y : V n) :
      ‖tx t y - x‖ = max ‖t - x 0‖ ‖y - sp x‖ := by
    rw [← norm_tx, tx_sub, tx_sp]
  simp only [Mic, e]
  have i : Ev (‖t - x 0‖ ≤ max ‖t - x 0‖ ‖y - sp x‖) := .of_forall (le_max_left _ _)
  have j : Ev (‖y - sp x‖ ≤ max ‖t - x 0‖ ‖y - sp x‖) := .of_forall (le_max_right _ _)
  have b : Ev (max ‖t - x 0‖ ‖y - sp x‖ ≤ ‖t - x 0‖ + ‖y - sp x‖) := .of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨by ugrow [h, i], by ugrow [h', i]⟩, ⟨by ugrow [h, j], by ugrow [h', j]⟩⟩
  · rintro ⟨⟨h, h'⟩, k, k'⟩
    exact ⟨by ugrow [h, k, b, i], by ugrow [h', k', b, i]⟩

theorem WFMask.slice {χ : Hy (V (n + 1) → ℂ)} (h : WFMask p x χ) (t : Hy ℝ) :
    WFMask p (sp x) (fun y ↦ χ (tx t y)) := by
  refine ⟨fun y l hl ↦ ?_, fun y hy ↦ (mic_tx_pair.mp (h.2 _ hy)).2⟩
  have c : Ev (ContDiff ℝ l χ) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun z ↦ (h.1 z l hl).1
  refine ⟨c.mono (fun c ↦ (c.comp (contDiff_const.tx contDiff_id)).contDiffAt), fun j hj ↦ ?_⟩
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans ((h.1 (tx t y) l hl).2 j hj)
  exact (c.and hj).mono fun e ↦ tx_cd_bound _ (e.1.of_le (by exact_mod_cast e.2)) _

private theorem mic_v1 (x : Hy (V 1)) (r : Hy ℝ) :
    Mic p (fun _ ↦ r) x ↔ Mic p r (x 0) := by
  have e (x : V 1) (r : ℝ) : ‖x - (fun _ ↦ r)‖ = ‖x 0 - r‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (by intro i; fin_cases i; exact le_rfl)
    · exact norm_le_pi_norm (x - (fun _ ↦ r)) 0
  simp only [Mic, e]

theorem MicSupp.integral_real_witness [NormedSpace ℝ E]
    {z : Hy ℝ} {f : Hy (ℝ → E)} (h : MicSupp p z f) (ok : Scale.Ok) :
    ∃ t : Hy ℝ, Mic p z t ∧ ‖∫ s, f s‖ ≲[sub] ‖f t‖ * hh ^ p := by
  have s : MicSupp p (fun _ ↦ z) (fun y : V 1 ↦ f (y 0)) :=
    fun y hy ↦ (mic_v1 y z).mpr (h _ hy)
  obtain ⟨y, hy, e⟩ := s.integral_witness ok
  have eq (f : ℝ → E) : ∫ y : V 1, f (y 0) = ∫ t, f t :=
    (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' f
  simp only [eq, Nat.cast_one, one_mul] at e
  exact ⟨_, (mic_v1 y z).mp hy, e⟩

/-- A spacetime detection gives a detection at the spatial frequency
on some time slice, earning back a temporal volume factor. -/
theorem FoundK.slice [NormedSpace 𝕜 E] {k : Hy (V (n + 1))} {f : Hy (V (n + 1) → E)}
    {a : Hy ℝ}
    (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok) (hf : MicCont p f x) :
    ∃ t : Hy ℝ, Mic p (x 0) t ∧ FoundK 𝕜 p (fun y ↦ f (tx t y)) (sp x) (sp k) (a - p) := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  let g : Hy (V (n + 1) → ℂ) := fun z ↦ m (f z)
  have hg : MicCont p g x := hf.clm_comp m
  let u : Hy (V (n + 1) → ℂ) := fun z ↦ cis (-(k ⬝ᵥ z)) * (χ z * g z)
  let F : Hy (ℝ → ℂ) := fun t ↦ ∫ y, u (tx t y)
  have e : Ev (probe χ k g = ∫ t, F t) := by
    filter_upwards [hχ.probe_eq_integral hg k, hχ.integrable hg k] with _ e i
    exact e.trans (tx_integral i)
  have s : MicSupp p (x 0) F := by
    intro t ht
    obtain ⟨y, hy⟩ := ev_exists.mp (show Ev (∃ y, χ (tx t y) ≠ 0) from ht.mono (fun ht ↦ by
      by_contra! h
      exact ht (by simp [F, u, h])))
    exact (mic_tx_pair.mp (hχ.2 _ hy)).1
  obtain ⟨t, ht, bound⟩ := s.integral_real_witness ok
  refine ⟨t, ht, m, hm, _, hχ.slice t, ?_⟩
  have b := v.trans ((Budget.Bound.of_ev_eq (e.mono (congrArg _))).trans bound)
  have hc : MicCont p (fun y ↦ g (tx t y)) (sp x) :=
    fun y hy ↦ (hg _ (mic_tx_pair.mpr ⟨ht, hy⟩)).mono (fun c ↦
      c.comp (continuousAt_const.tx continuousAt_id))
  refine (show hh ^ (a - p) ≲[sub] ‖F t‖ from by ugrow [b, ok.pos]).trans (.of_ev_eq ?_)
  change Ev (‖F t‖ = ‖probe _ (sp k) (fun y ↦ g (tx t y))‖)
  filter_upwards [(hχ.slice t).probe_eq_integral hc (sp k)] with _ e
  simp only [e, F, u, tx_cis, mul_assoc, integral_const_mul, norm_mul, FocusEst.norm_cis, one_mul]

end Slice

/-! ## Scalarization for symbol bounds -/

variable [Scale] {p q r a b : Hy ℝ} {x k : Hy (V n)}

section
variable [NormedSpace 𝕜 E]
  {f : Hy (V n → E)} {L : Hy (E →L[𝕜] ℂ)}

theorem MicMod.project (h : MicMod p f x) (hL : ‖L‖ ≲[sub] 1) :
    MicMod p (fun y ↦ L (f y)) x :=
  ⟨h.1.clm_comp _, fun y hy ↦
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))).trans
      ((hL.mono sub_le_powb).mul_left (h.2 y hy))⟩

variable [NormedSpace ℝ E]

theorem Jet.focus_project {l : Hy ℕ}
    (h : Jet l q b f x) (hL : ‖L‖ ≲[sub] 1) :
    Jet l q b (fun y ↦ L (f y)) x := by
  let M : Hy (E →L[ℝ] ℂ) := L.restrictScalars ℝ
  change Jet _ _ _ (M ∘ f) _
  refine ⟨h.1.mono (fun hc ↦ M.contDiff.contDiffAt.comp _ hc), fun i hi ↦ ?_⟩
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hL.mul_left (h.2 i hi))
  filter_upwards [h.1, hi] with _ hc hi
  rw [M.iteratedFDeriv_comp_left hc (by exact_mod_cast hi)]
  simpa only [M, ContinuousLinearMap.norm_restrictScalars] using
    M.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ i f x)

theorem MicTyped.project (h : MicTyped p q f x) (hL : ‖L‖ ≲[sub] 1) :
    MicTyped p q (fun y ↦ L (f y)) x :=
  let ⟨b, sb, hf⟩ := h
  ⟨b, sb, fun y hy l sl ↦ (hf y hy l sl).focus_project hL⟩

end

namespace FocusEst

/-! ## Plateau masks -/

theorem mic_singleton (p : Hy ℝ) (x : Hy E) : MicSet p x {x} := by
  intro y hy
  have e : Ev (‖y - x‖ = 0) := hy.mono fun e ↦ by
    rw [Set.mem_singleton_iff.mp e, sub_self, norm_zero]
  exact ⟨by ugrow [e], by ugrow [e]⟩

open Metric

/-- Budget cost of powers of a scalar. -/
theorem pow_cost {t : Hy ℝ} {j : Hy ℕ}
    (h : t ≲[sub] hh ^ a) (ok : Scale.Ok) (sj : Std YY j) :
    t ^ j ≲[sub] hh ^ ((j : ℝ) * a) :=
  (h.pow_of_closed (sub_powers sj)).trans
    (.of_ev_eq (ok.pos.mono fun hp ↦ by rw [mul_comm, Real.rpow_mul_natCast hp.le]))

omit [Scale] in
private theorem mask_unit (n : ℕ) :
    ∃ f : V n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, f x ≠ 0 → ‖x‖ < 3) ∧ (∀ x, ‖x‖ ≤ 2 → f x = 1) ∧
      (∫ x, f x) ≠ 0 := by
  let b : ContDiffBump (0 : V n) := .mk 2 3 (by norm_num) (by norm_num)
  refine ⟨_, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM), ?_, ?_, ?_⟩
  · intro x hx
    have e : x ∈ Function.support ⇑b := Complex.ofReal_ne_zero.mp hx
    rwa [b.support_eq, mem_ball, dist_zero_right] at e
  · intro x hx
    change (b x : ℂ) = 1
    rw [b.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right]), Complex.ofReal_one]
  · change (∫ x, (b x : ℂ)) ≠ 0
    rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
    exact (integral_pos_of_integrable_nonneg_nonzero (x := 0) b.continuous
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
      (fun _ ↦ b.nonneg) (by rw [b.one_of_mem_closedBall
        (mem_closedBall_self b.rIn_pos.le)]; exact one_ne_zero)).ne'

omit [Scale] in
theorem le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

/-- A standard compact cutoff rescaled by an affine map. -/
theorem typed_cut {f : V n → ℂ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (ok : Scale.Ok) {t : Hy ℝ} (ht : t ≲[sub] hh ^ (-p)) (x y : Hy (V n)) :
    Typed p 0 (fun z ↦ f (t • (z - x))) y := by
  choose C hC using fun j : ℕ ↦ (hs.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hc.continuous_iteratedFDeriv (le_infty _))
  intro j sj
  constructor
  · apply Ev.of_forall
    intro _
    have u : ContDiff ℝ ∞ (fun z ↦ t • (z - x)) :=
      contDiff_const.fun_smul (contDiff_id.sub contDiff_const)
    exact ((hc.comp u).of_le (le_infty _)).contDiffAt
  intro i hi
  have si := sj.of_le hi
  have h : Ev (‖iteratedFDeriv ℝ i (fun z ↦ f (t • (z - x))) y‖ ≤ |t ^ i| * C i) := by
    apply Ev.of_forall
    intro _
    rw [iteratedFDeriv_comp_sub (f := fun z ↦ f (t • z)),
      iteratedFDeriv_comp_const_smul _ (hc.of_le (le_infty _)), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
  have b := pow_cost ht ok si
  simp only [mul_neg] at b
  simp only [zero_sub]
  ugrow [h, b, (si.map C).level_bound.mono level_le_sub]

/-- The mass of a good plateau can saturate the volume bound. -/
theorem plateau_mass {s : Hy (Set (V n))}
    (h : MicSet p x s) (ok : Scale.Ok) (hp : Ev (0 ≤ p)) :
    ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
      Ev (∀ y ∈ s, χ =ᶠ[nhds y] (fun _ ↦ 1)) ∧
      hh ^ ((n : ℝ) * p) ≲[sub] ‖∫ y, χ y‖ := by
  obtain ⟨f, hc, hs, supp, plat, mass⟩ := mask_unit n
  obtain ⟨r, hr, tiny, cost, cover⟩ := h.radius_large ok hp
  let χ : Hy (V n → ℂ) := fun y ↦ f (r⁻¹ • (y - x))
  have t : r⁻¹ ≲[sub] hh ^ (-p) := by ugrow [hr, cost, ok.pos]
  refine ⟨χ, ⟨typed_cut hc hs ok t x, fun y hy ↦ ?_⟩, .of_forall ?_, ?_, ?_⟩
  · have b : Ev (‖y - x‖ ≤ r * 3) := by
      filter_upwards [hr, hy] with _ hr hy
      have e := (supp _ hy).le
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        inv_mul_le_iff₀ hr] at e
    exact ⟨by ugrow [b, tiny], by ugrow [b, cost]⟩
  · intro _
    exact hc.comp (show ContDiff ℝ ∞ (fun y ↦ r⁻¹ • (y - x)) from
      contDiff_const.fun_smul (contDiff_id.sub contDiff_const))
  · filter_upwards [hr, cover] with _ hr cover
    intro y hy
    have d : dist y x < r * 2 := (mem_closedBall.mp (cover hy)).trans_lt (lt_mul_of_one_lt_right hr
      (by norm_num))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr d)] with z hz
    apply plat
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, ← dist_eq_norm]
    exact (mem_ball.mp hz).le
  · have e : Ev (‖∫ y, χ y‖ = |r ^ n| * ‖∫ y, f y‖) := by
      filter_upwards [hr] with _ hr
      unfold χ
      rw [integral_sub_right_eq_self (fun y ↦ f (r⁻¹ • y)),
        Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le, norm_smul, Real.norm_eq_abs,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have b : Ev (hh ^ ((n : ℝ) * p) = (hh ^ p) ^ n) :=
      ok.pos.mono fun hp ↦ by rw [mul_comm, Real.rpow_mul_natCast hp.le]
    ugrow [b, cost.2.pow n, e, norm_pos_iff.mpr mass]

theorem plateau {s : Hy (Set (V n))}
    (h : MicSet p x s) (ok : Scale.Ok) (_sp : Std YY p) (hp : Ev (0 ≤ p)) :
    ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
      Ev (∀ y ∈ s, χ =ᶠ[nhds y] (fun _ ↦ 1)) :=
  let ⟨χ, hχ, c, e, _⟩ := plateau_mass h ok hp
  ⟨χ, hχ, c, e⟩

/-! ## Finer zoom -/

omit [Scale] in
private theorem integral_avg {u ψ : V n → ℂ}
    (hu : Integrable u) (hp : Integrable ψ) :
    ∫ z, ∫ w, u w * ψ (w - z) = (∫ w, u w) * ∫ w, ψ w := by
  have e := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hu hp.comp_neg
  change ∫ z, ∫ w, u w * ψ (-(z - w)) = (∫ w, u w) * (∫ z, ψ (-z)) at e
  simpa only [neg_sub, integral_neg_eq_self] using e

/-- Translate a mask centered at zero. -/
theorem translate {ψ : Hy (V n → ℂ)} (h : WFMask p 0 ψ) (z : Hy (V n)) :
    WFMask p z (fun w ↦ ψ (w - z)) := by
  constructor
  · intro w j sj
    obtain ⟨c, b⟩ := h.1 (w - z) j sj
    exact ⟨c.mono (fun c ↦ c.comp w (f := (· - z)) (contDiffAt_id.sub contDiffAt_const)), fun i hi ↦ by
      simpa only [iteratedFDeriv_comp_sub] using b i hi⟩
  · intro w hw
    simpa only [Mic, sub_zero] using h.2 _ hw

private theorem mic_chain {y z : Hy (V n)}
    (ok : Scale.Ok) (hq : Ev (p ≤ q)) (hy : Mic p x y) (hz : Mic q y z) :
    Mic p x z := by
  have e : Ev (‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  exact ⟨by ugrow [e, hy.1, hz.1], by ugrow [e, hy.2, hz.2, ok.rpow_le hq]⟩

private theorem mic_symm {y : Hy (V n)} (h : Mic p x y) : Mic p y x := by
  have e : Ev (‖x - y‖ = ‖y - x‖) := .of_forall (norm_sub_rev ..)
  exact ⟨by ugrow [e, h.1], by ugrow [e, h.2]⟩

/-- From a coarse packet, obtain a nearby finer packet by
averaging translated fine masks. Needs only a multiplication
lemma about masks at these scales. -/
theorem finer [NormedSpace 𝕜 E] {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (hp : Ev (0 ≤ p)) (hq : Ev (p ≤ q)) (hf : MicCont p f x)
    (mul : ∀ (y : Hy (V n)) (φ χ : Hy (V n → ℂ)),
      WFMask q y φ → WFMask p x χ → WFMask q y (fun w ↦ φ w * χ w)) :
    ∃ y : Hy (V n), Mic p x y ∧ FoundK 𝕜 q f y k (a + n * (q - p)) := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  let g : Hy (V n → ℂ) := fun w ↦ m (f w)
  have hg : MicCont p g x := hf.clm_comp m
  let u : Hy (V n → ℂ) := fun w ↦ cis (-(k ⬝ᵥ w)) * (χ w * g w)
  obtain ⟨ψ, hψ, _, _, mass⟩ := plateau_mass (mic_singleton q (E := V n) 0) ok
    ((hp.and hq).mono fun t ↦ t.1.trans t.2)
  let G : Hy (V n → ℂ) := fun z ↦ ∫ w, u w * ψ (w - z)
  have total : Ev (‖∫ z, G z‖ = ‖probe χ k g‖ * ‖∫ w, ψ w‖) := by
    filter_upwards [hχ.probe_eq_integral hg k, hχ.integrable hg k,
      hψ.continuous, hψ.hasCompactSupport] with _ e hi c s
    rw [e, ← norm_mul]
    exact congrArg _ (integral_avg hi (c.integrable_of_hasCompactSupport s))
  have hs : MicSupp p x G := by
    intro z hz
    obtain ⟨w, hw⟩ := ev_exists.mp (show Ev (∃ w, u w * ψ (w - z) ≠ 0) by
      filter_upwards [hz] with _ h
      by_contra! e
      exact h (by simp [G, e]))
    have h₁ := (translate hψ z).2 w (hw.mono right_ne_zero_of_mul)
    have h₂ := hχ.2 w (hw.mono fun h ↦ left_ne_zero_of_mul
      (right_ne_zero_of_mul (left_ne_zero_of_mul h)))
    exact mic_chain ok hq h₂ (mic_symm h₁)
  obtain ⟨y, hy, b⟩ := hs.integral_witness ok
  let φ : Hy (V n → ℂ) := fun w ↦ ψ (w - y) * χ w
  have hφ : WFMask q y φ := mul y _ _ (translate hψ y) hχ
  have e : Ev (‖G y‖ = ‖probe φ k g‖) := by
    filter_upwards [hφ.probe_eq_integral (f := g)
      (fun w hw ↦ hg w (mic_chain ok hq hy hw)) k] with _ e
    simp only [e, G, u, φ]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ ↦ by ac_rfl)
  have bound : hh ^ a * hh ^ ((n : ℝ) * q) ≲[sub] ‖G y‖ * hh ^ ((n : ℝ) * p) :=
    (v.mul mass).trans ((Budget.Bound.of_ev_eq (total.mono Eq.symm)).trans b)
  refine ⟨y, hy, m, hm, φ, hφ, ?_⟩
  simp only [mul_sub]
  ugrow [bound, ok.pos, e]

/-! ## Tools for turning decay into finite synthesis -/

theorem pow_gain {t : Hy ℝ} {j : Hy ℕ}
    (h : hh ^ a ≲[sub] t) (ok : Scale.Ok) (sj : Std YY j) :
    hh ^ ((j : ℝ) * a) ≲[sub] t ^ j :=
  (Budget.Bound.of_ev_eq (ok.pos.mono fun hp ↦ by
    rw [mul_comm, Real.rpow_mul_natCast hp.le])).trans
    (h.pow_of_closed (sub_powers sj))

/-- Rapid decay outside a frequency exponent, even after
weighting by a power of the frequency. -/
theorem rapid {t u : Hy ℝ} (ok : Scale.Ok) (sa : Std YY a) (sq : Std YY q)
    (h : ∀ j : Hy ℕ, Std YY j → u * t ^ j ≲[sub] hh ^ (a - j * q))
    (ht : ¬ t ≲[sub] hh ^ (-q)) {i : Hy ℕ} (si : Std YY i) :
    u * t ^ i ≺[powb] 1 := by
  rw [ok.bound_iff] at ht
  push Not at ht
  obtain ⟨e, se, ep, g⟩ := ht
  have gap : hh ^ (-q - e) ≲[sub] t := by ugrow [g, ok.pos]
  refine ok.negl_iff.mpr fun b sb ↦ ?_
  let j : Hy ℕ := ⌈(b - (a - i * q)) / e⌉₊
  have sj : Std YY j := by unfold j; ustd [sa, sb, se, sq, si]
  have w : Ev (b ≤ a - i * q + j * e) := by
    filter_upwards [ep] with _ ep
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ ep).mp (Nat.le_ceil _))
  refine Budget.Bound.trans ?_ (ok.rpow_le w)
  have hj := h (i + j) (by ustd [si, sj])
  simp only [pow_add, Nat.cast_add, add_mul] at hj
  have gj := pow_gain gap ok sj
  simp only [mul_sub, mul_neg] at gj
  ugrow [gj, hj, ok.pos]

section Tail

variable {I : Type}

omit [Scale] in
private theorem tail {f : I → ℂ} {s : Finset I} {g : I → ℝ} {B : ℝ}
    (h : HasSum g B) (hg : ∀ i, 0 ≤ g i)
    (hf : ∀ i ∉ s, ‖f i‖ ≤ g i) :
    Summable f ∧ ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ B := by
  classical
  let p i := if i ∈ s then f i else 0
  have hp : HasSum p (∑ i ∈ s, f i) := by
    rw [show ∑ i ∈ s, f i = ∑ i ∈ s, p i from
      Finset.sum_congr rfl (fun i hi ↦ (ite_eq_left hi).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun i hi ↦ ite_eq_right hi)
  have b (i) : ‖(f - p) i‖ ≤ g i := by
    by_cases hi : i ∈ s
    · simpa [p, hi] using hg i
    · simpa [p, hi] using hf i hi
  have t := (h.summable.of_norm_bounded b).hasSum.add hp
  simp only [Pi.sub_apply, sub_add_cancel] at t
  refine ⟨t.summable, ?_⟩
  rw [t.tsum_eq, add_sub_cancel_right]
  exact tsum_of_norm_bounded h b

/-- Summable with negligible tail outside a cutoff, via
coefficients negligible even when multiplied by a weight
large enough to make the inverse summable. -/
theorem tail_tiny {w : I → ℝ} {s : Hy (Finset I)} {f : Hy (I → ℂ)}
    (ok : Scale.Ok) (hw : ∀ i, 0 < w i) (hs : Summable (fun i ↦ (w i)⁻¹))
    (h : ∀ i : Hy I, Ev (i ∉ s) → ‖f i‖ * w i ≺[powb] 1) :
    Ev (Summable f) ∧ ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≺[powb] 1 := by
  let C := ∑' i, (w i)⁻¹
  have b (a : Hy ℝ) (sa : Std YY a) :
      Ev (Summable f ∧ ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ hh ^ a * C) := by
    have e : Ev (∀ i ∉ s, ‖f i‖ * w i ≤ hh ^ a) :=
      ev_forall.mpr fun i ↦ ev_imp.mpr fun hi ↦
        (ok.powb_strict_iff.mp (h i hi) a sa).mono (fun e ↦ (le_abs_self _).trans e.le)
    filter_upwards [ok.rpow_pos a, e] with _ p e
    exact tail (hs.hasSum.mul_left _) (fun i ↦ mul_nonneg p.le (inv_nonneg.mpr (hw i).le))
      (fun i hi ↦ (le_mul_inv_iff₀ (hw i)).mpr (e i hi))
  exact ⟨(b 0 (.const _)).left, ok.negl_iff.mpr fun a sa ↦ by ugrow [(b a sa).right]⟩

end Tail

/-- To produce a sharp frequency cutoff. If every radius strictly
above a scale gives negligible error, then so does some radius
at that scale (up to a subpower loss). -/
theorem sharp_radius {Y : Type} (p : Hy (Y → Prop)) (err : Hy (ℝ → Y → ℝ))
    (ok : Scale.Ok) (sa : Std YY a)
    (h : ∀ r : Hy ℝ, Ev (0 < r) → hh ^ a ≺[sub] r →
      ∀ y : Hy Y, Ev (p y) → err r y ≺[powb] 1) :
    ∃ r : Hy ℝ, Ev (hh ^ a ≤ r) ∧ r ≲[sub] hh ^ a ∧
      ∀ y : Hy Y, Ev (p y) → err r y ≺[powb] 1 := by
  let e (i : ℕ) := ((i : ℝ) + 1)⁻¹
  have ep (i : ℕ) : 0 < e i := by unfold e; positivity
  let f : Hy (ℕ → ℝ) := fun i ↦ hh ^ (a - e i)
  have t (i : Hy ℕ) (si : Std YY i) :
      Ev (∀ y, p y → |err (f i) y| < hh ^ (i : ℝ)) := by
    have g := h (f i) (ok.rpow_pos _)
      ((ok.rpow_lt_rpow sa (by ustd [sa, si])).mpr (.of_forall (sub_lt_self _ (ep _))))
    exact ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦
      ok.powb_strict_iff.mp (g y hy) _ (by ustd [si])
  obtain ⟨i, _, ni, u⟩ := std_overspill
    (fun i ↦ ∀ y, p y → |err (f i) y| < hh ^ (i : ℝ)) t
  have big (b : Hy ℝ) (sb : Std YY b) : Ev (b ≤ i) :=
    (not_std_iff.mp ni ⌈b⌉₊ (by ustd [sb])).mono fun h ↦
      (Nat.le_ceil _).trans (Nat.cast_le.mpr h.le)
  have dec : Ev (Antitone (fun x : ℝ ↦ hh ^ x)) := by
    filter_upwards [ok.pos, ok.lt_one] with _ hp h₁
    exact fun _ _ ↦ Real.rpow_le_rpow_of_exponent_ge hp h₁.le
  refine ⟨f i, dec.mono (fun e ↦ e (sub_le_self _ (ep _).le)),
    ok.bound_iff.mpr (fun b sb bp ↦ ?_), fun y hy ↦
      ok.powb_strict_iff.mpr (fun b sb ↦ ?_)⟩
  · filter_upwards [ok.rpow_pos (a - e i), dec, bp, big (b⁻¹) (by ustd [sb])] with _ hp d bp h
    rw [abs_of_pos hp]
    have w : e i ≤ b := (inv_le_comm₀ (by positivity) bp).mpr
      (h.trans (le_add_of_nonneg_right zero_le_one))
    exact d (sub_le_sub_left w a)
  · filter_upwards [u, dec, hy, big b sb] with _ u d hy h
    exact (u _ hy).trans_le (d h)

/-! ## The synthesis kit used here -/

structure Kit : Prop where
  synthesis_sharp {n : ℕ}
    {p q : Hy ℝ} {x : Hy (V n)} {χ f : Hy (V n → ℂ)}
    (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (hf : MicTyped p q f x) :
    ∃ s : Hy (Finset (Micro.Λ n)), s.card ≲[sub] hh ^ (-(n * max p q)) ∧
      (∀ j : Hy (Micro.Λ n), Ev (j ∈ s) → ‖Micro.freq j‖ ≲[sub] hh ^ (-(max p q))) ∧
      (∀ y : Hy (V n), Ev (‖y - x‖ ≤ 1 / 3) →
        ‖χ y * f y - ∑ j ∈ s, probe χ (Micro.freq j) f * Micro.osc j y‖ ≺[powb] 1)

/-- Transfer a lower bound across negligible error. -/
theorem lower_tiny {u v : Hy E} (ok : Scale.Ok) (sa : Std YY a)
    (h : hh ^ a ≲[sub] ‖u‖) (e : ‖u - v‖ ≺[powb] 1) :
    hh ^ a ≲[sub] ‖v‖ := by
  have w : ‖u - v‖ ≺[sub] hh ^ a := fun g ↦
    e ((ok.powb_rpow sa).2.trans (g.mono sub_le_powb))
  ugrow [h, w, show Ev (‖u‖ ≤ ‖u - v‖ + ‖v‖) from .of_forall (norm_le_norm_sub_add _ _)]

omit [Scale] in
private theorem project_value (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
    (x : E) : ∃ L : E →L[𝕜] ℂ, ‖L‖ ≤ 1 ∧ ‖L x‖ = ‖x‖ := by
  obtain ⟨l, hl, e⟩ := exists_dual_vector'' 𝕜 x
  refine ⟨l.smulRight 1, (l.smulRight 1).opNorm_le_bound zero_le_one (fun y ↦ ?_), ?_⟩
  · change ‖l y • (1 : ℂ)‖ ≤ _
    rw [norm_smul, norm_one, mul_one]
    exact (l.le_opNorm y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  · change ‖l x • (1 : ℂ)‖ = _
    rw [norm_smul, norm_one, mul_one, e, RCLike.norm_ofReal, abs_norm]

/-- Recover a mode witnessing a value. -/
theorem Kit.exists_foundK (K : Kit) (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] {f : Hy (V n → E)}
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x)
    (v : hh ^ a ≲[sub] ‖f x‖) :
    ∃ k : Hy (V n), FoundK 𝕜 p f x k (a + n * max p q) := by
  obtain ⟨L, h⟩ := ev_exists.mp (.of_forall (project_value 𝕜 (f x)))
  have hL : ‖L‖ ≲[sub] 1 := .of_le (.of_forall (norm_nonneg _)) h.left
  obtain ⟨χ, hc, _, e⟩ := plateau (mic_singleton p x) ok sp hp
  obtain ⟨s, hs, _, es⟩ := K.synthesis_sharp hc ok sp hp sq (hf.project hL)
  have u : hh ^ a ≲[sub] ‖χ x * L (f x)‖ := by
    refine v.trans (.of_ev_eq ?_)
    filter_upwards [e, h.right] with _ e h
    rw [(e x rfl).self_of_nhds, one_mul, h]
  obtain ⟨j, _, w⟩ := exists_mem_of_sum_cost ok (lower_tiny ok sa u
    (es x (.of_forall (by intro; rw [sub_self, norm_zero]; positivity)))) hs
  refine ⟨Micro.freq j, L, hL, χ, hc, ?_⟩
  simpa only [norm_mul, Micro.osc, norm_cis, mul_one] using w

/-! ## Splitting a packet -/

private theorem split_coefficient {c : Hy ℂ} {g : Hy (V n → ℂ)}
    (h : Found p (fun y ↦ c * g y) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (sa : Std YY a)
    (hc : ‖c‖ ≲[powb] 1) (hg : MicMod p g x) :
    ∃ b : Hy ℝ, Std YY b ∧ hh ^ b ≲[sub] ‖c‖ ∧ Found p g x k (a - b) := by
  obtain ⟨y, hy, v⟩ := h.value ok (fun y hy ↦
    (hg.1 y hy).mono fun h ↦ continuousAt_const.mul h)
  simp only [norm_mul] at v
  have w : 1 ≲[powb] ‖c‖ :=
    (ok.powb_rpow (by ustd [sp, sa])).2.trans
      ((v.mono sub_le_powb).trans (.mul_right .rfl (hg.2 y hy)))
  obtain ⟨b, sb, cb⟩ := ok.exists_exponent ⟨hc, w⟩
  exact ⟨b, sb, cb.2, FoundK.of_smul_cost h ok cb.1⟩

theorem probe_mod {χ f : Hy (V n → ℂ)}
    (h : WFMask p x χ) (ok : Scale.Ok) (sp : Std YY p)
    (hf : MicMod p f x) (k : Hy (V n)) :
    ‖probe χ k f‖ ≲[powb] 1 := by
  obtain ⟨y, hy, v⟩ := h.probe_witness ok hf.1 k
  exact (v.mono sub_le_powb).trans ((hf.2 y hy).mul_left (ok.powb_rpow (by ustd [sp])).1)

omit [Scale] in
private theorem continuous_wave (k : V n) :
    Continuous (fun y ↦ cis (k ⬝ᵥ y)) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.dotProduct continuous_id))).cexp

section
variable {m : ℕ} {φ : Hy (V n → V m)} {g : Hy (V n → ℂ)}
  {z : Hy (V m)} {χ f : Hy (V m → ℂ)}

/-- The input is detection of a product. The first factor is a masked field
pulled back; it has symbol estimates in its own geometry. The second factor
has no frequency bounds.

Expand just the first factor. There is a pair of detections paying one mode
count. Phase in the second detection: use that frequency with its sign. -/
private theorem Kit.split_masked (K : Kit)
    (h : Found p (fun y ↦ (χ (φ y) * f (φ y)) * g y) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (sa : Std YY a)
    (sr : Std YY r) (hr : Ev (0 ≤ r)) (sq : Std YY q)
    (hc : MicCont p φ x)
    (hφ : ∀ y : Hy (V n), Mic p x y → Ev (‖φ y - z‖ ≤ 1 / 3))
    (hχ : WFMask r z χ) (hf : MicTyped r q f z) (hg : MicMod p g x) :
    ∃ (l : Hy (V m)) (c : Hy ℝ), ‖l‖ ≲[sub] hh ^ (- max r q) ∧ Std YY c ∧
      Found r f z l c ∧
      Found p (fun y ↦ cis (l ⬝ᵥ φ y) * g y) x k (a + m * max r q - c) := by
  obtain ⟨s, hs, hfreq, happ⟩ := K.synthesis_sharp hχ ok sr hr sq hf
  let d : Hy (Micro.Λ m → ℂ) := fun j ↦ probe χ (Micro.freq j) f
  have v : Found p (fun y ↦ ∑ j ∈ s, d j * (Micro.osc j (φ y) * g y)) x k a := by
    refine h.of_tiny ok sp sa (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · filter_upwards [hχ.continuous_mul hf.cont, hc y hy, hg.1 y hy] with _ e h₁ h₂
      exact (e.continuousAt.comp h₁).mul h₂
    · filter_upwards [hc y hy, hg.1 y hy] with _ h₁ h₂
      exact tendsto_finsetSum _ (fun j _ ↦ continuousAt_const.mul
        (((continuous_wave _).continuousAt.comp h₁).mul h₂))
    · simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul, d]
      ugrow [happ (φ y) (hφ y hy), hg.2 y hy]
  obtain ⟨j, hj, v⟩ := v.of_sum ok hs
  have gm : MicMod p (fun y ↦ Micro.osc j (φ y) * g y) x := by
    constructor <;> intro y hy
    · filter_upwards [hc y hy, hg.1 y hy] with _ h₁ h₂
      exact ((continuous_wave _).continuousAt.comp h₁).mul h₂
    · simpa only [norm_mul, Micro.osc, norm_cis, one_mul] using hg.2 y hy
  obtain ⟨c, sc, vc, t⟩ := split_coefficient v ok sp (by ustd [sa, sr, sq])
    (probe_mod hχ ok sr (hf.mod ok) _) gm
  exact ⟨_, c, hfreq j hj, sc, found_iff.mpr ⟨χ, hχ, vc⟩, t⟩

theorem mic_near {y : Hy (V n)} (h : Mic p x y) : Ev (‖y - x‖ ≤ 1 / 3) := by
  ugrow [h.1]

/-- If the pull is between microscopic neighborhoods, no mask needed. -/
private theorem Kit.split (K : Kit)
    (h : Found p (fun y ↦ f (φ y) * g y) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (sa : Std YY a)
    (sr : Std YY r) (hr : Ev (0 ≤ r)) (sq : Std YY q)
    (hc : MicCont p φ x)
    (hφ : ∀ y : Hy (V n), Mic p x y → Mic r z (φ y))
    (hf : MicTyped r q f z) (hg : MicMod p g x) :
    ∃ (l : Hy (V m)) (c : Hy ℝ), Std YY c ∧ Found r f z l c ∧
      Found p (fun y ↦ cis (l ⬝ᵥ φ y) * g y) x k (a + m * max r q - c) := by
  obtain ⟨ψ, hψ, v⟩ := found_iff.mp h
  let s : Hy (Set (V m)) := φ '' (Function.support ψ)
  have hs : MicSet r z s := by
    intro w hw
    obtain ⟨y, hy⟩ := ev_exists.mp hw
    have t := hφ y (hψ.2 y hy.left)
    have e : Ev (‖w - z‖ = ‖φ y - z‖) := hy.right.mono fun e ↦ by rw [e]
    exact ⟨by ugrow [e, t.1], by ugrow [e, t.2]⟩
  obtain ⟨χ, hχ, _, e⟩ := plateau hs ok sr hr
  have t : Found p (fun y ↦ (χ (φ y) * f (φ y)) * g y) x k a := by
    refine found_iff.mpr ⟨ψ, hψ, v.trans (.of_ev_eq ?_)⟩
    filter_upwards [e] with _ e
    exact congrArg _ (probe_congr _ _ (fun y hy ↦ by
      rw [(e _ ⟨y, hy, rfl⟩).self_of_nhds, one_mul]))
  obtain ⟨l, c, _, t⟩ := K.split_masked t ok sp sa sr hr sq hc
    (fun y hy ↦ mic_near (hφ y hy)) hχ hf hg
  exact ⟨l, c, t⟩

end

theorem Kit.of_comp (K : Kit) [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {m : ℕ} {z : Hy (V m)} {φ : Hy (V n → V m)} {f : Hy (V m → E)}
    (h : FoundK 𝕜 p (fun y ↦ f (φ y)) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (_hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sr : Std YY r) (hr : Ev (0 ≤ r)) (sq : Std YY q)
    (hf : MicTyped r q f z) (hc : MicCont p φ x)
    (hφ : ∀ y : Hy (V n), Mic p x y → Mic r z (φ y)) :
    ∃ (l : Hy (V m)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 r f z l c ∧
      Found p (fun y ↦ cis (l ⬝ᵥ φ y)) x k (a + m * max r q - c) := by
  obtain ⟨L, hL, h⟩ := foundK_iff.mp h
  have hg : MicMod p (fun _ ↦ (1 : ℂ)) x :=
    ⟨fun _ _ ↦ .of_forall (by intro; exact continuousAt_const), fun _ _ ↦ .const _⟩
  obtain ⟨l, c, sc, h₁, h₂⟩ := K.split (by simpa only [mul_one] using h)
    ok sp sa sr hr sq hc hφ (hf.project hL) hg (k := k)
  exact ⟨l, c, sc, foundK_iff.mpr ⟨L, hL, h₁⟩, by simpa only [mul_one] using h₂⟩

/-! ## Coarsening -/

theorem sym_one (ok : Scale.Ok) (p q : Hy ℝ) (x : Hy (V n)) :
    MicTyped p q (fun _ ↦ (1 : ℂ)) x := by
  refine ⟨0, .const _, fun y _ l _ ↦
    ⟨.of_forall (by intro; exact contDiffAt_const), fun j _ ↦
      .of_le (.of_forall (norm_nonneg _)) ?_⟩⟩
  filter_upwards [ok.pos] with _ h
  by_cases e : j = 0
  · rw [e]
    simp
  · rw [iteratedFDeriv_const_of_ne e, Pi.zero_apply, norm_zero]
    positivity

theorem Kit.coarser (K : Kit) [NormedSpace 𝕜 E] {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (sa : Std YY a)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (hp : Ev (q ≤ p))
    (hf : MicMod q f x) :
    ∃ l : Hy (V n), ‖l - k‖ ≲[sub] hh ^ (-p) ∧ FoundK 𝕜 q f x l a := by
  obtain ⟨L, hL, χ, hχ, v⟩ := h
  have s : MicSet q x (Function.support χ) := by
    intro y hy
    have e := hχ.2 y hy
    exact ⟨e.1, e.2.trans (ok.rpow_le hp)⟩
  obtain ⟨ψ, hψ, _, e⟩ := plateau s ok sq hq
  -- Now detect the fine mask multiplied onto the field in a coarse packet.
  have t : Found q (fun y ↦ (χ y * 1) * L (f y)) x k a := by
    refine found_iff.mpr ⟨ψ, hψ, v.trans (.of_ev_eq ?_)⟩
    filter_upwards [e] with _ e
    have w : (fun y ↦ ψ y * (χ y * 1)) = χ := by
      funext y
      by_cases h : χ y = 0
      · rw [h, zero_mul, mul_zero]
      · rw [(e y h).self_of_nhds, mul_one, one_mul]
    rw [probe_mul, w]
  have hc : MicCont q id x := fun _ _ ↦ .of_forall (by intro; exact continuousAt_id)
  have ht := sym_one ok p p x
  obtain ⟨l, c, hl, sc, h₁, h₂⟩ := K.split_masked t ok sq sa sp
    ((hq.and hp).mono fun h ↦ h.1.trans h.2) sp hc (fun _ ↦ mic_near)
    hχ ht (hf.project hL)
  simp only [max_self] at hl h₂
  -- Mask-price lower bound exactly pays for modes.
  have v := h₁.price ok sp sc (.const 0) ht.cont (fun _ _ ↦ by
    simpa only [Real.rpow_zero] using (Budget.Bound.const (b := sub) ‖(1 : ℂ)‖))
  simp only [zero_add] at v
  refine ⟨k - l, by simpa using hl, foundK_iff.mpr ⟨L, hL, ((found_cis_mul_iff l).mp h₂).mono ok ?_⟩⟩
  exact v.mono (fun e ↦ sub_le_iff_le_add.mpr (by gcongr))

/-! ## Bilinear rule -/

section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 E]
variable {B : Hy (E →L[𝕜] F →L[𝕜] G)} {f : Hy (V n → E)} {g : Hy (V n → F)}

/-- Reduce to a scalar product by a fixed basis in the left factor. -/
private theorem rank_one
    (h : FoundK 𝕜 p (fun y ↦ B (f y) (g y)) x k a)
    (ok : Scale.Ok) (hB : ‖B‖ ≲[sub] 1) :
    ∃ (L : Hy (E →L[𝕜] ℂ)) (M : Hy (F →L[𝕜] ℂ)), ‖L‖ ≲[sub] 1 ∧ ‖M‖ ≲[sub] 1 ∧
      Found p (fun y ↦ L (f y) * M (g y)) x k a := by
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  let e := Module.finBasis 𝕜 E
  let L := fun i ↦ (e.coord i).toContinuousLinearMap.smulRight (1 : ℂ)
  have v : Found p (fun y ↦ ∑ i, L i (f y) * m (B (e i) (g y))) x k a := by
    refine h.congr_ev (.of_forall ?_)
    intro _
    funext y
    let D := m.comp (B.flip (g y))
    change D (f y) = ∑ i, (e.repr (f y) i • 1) * D (e i)
    nth_rw 1 [← e.sum_repr (f y)]
    simp only [map_sum, map_smul, smul_mul_assoc, one_mul]
  obtain ⟨i, h⟩ := v.of_fintype_sum ok
  refine ⟨L i, m.comp (B (e i)), .const _, ?_, h⟩
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (m.opNorm_comp_le _))).trans (hm.mul_left ?_)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (B.le_opNorm _))).trans (hB.mul_left (.const _))

theorem Kit.of_bilinear (K : Kit) [NormedSpace ℝ E]
    (h : FoundK 𝕜 p (fun y ↦ B (f y) (g y)) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x) (hg : MicMod p g x)
    (hB : ‖B‖ ≲[sub] 1) :
    ∃ (l : Hy (V n)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 p f x l c ∧
      FoundK 𝕜 p g x (k - l) (a + n * max p q - c) := by
  obtain ⟨L, M, hL, hM, v⟩ := rank_one h ok hB
  have hc : MicCont p id x := fun _ _ ↦ .of_forall (by intro; exact continuousAt_id)
  obtain ⟨l, c, sc, h₁, h₂⟩ := K.split (f := fun y ↦ L (f y)) (φ := id) v ok sp sa sp hp sq hc
    (fun _ h ↦ h) (hf.project hL) (hg.project hM)
  exact ⟨l, c, sc, foundK_iff.mpr ⟨L, hL, h₁⟩,
    foundK_iff.mpr ⟨M, hM, (found_cis_mul_iff (f := fun y ↦ M (g y)) l).mp h₂⟩⟩

end

end FocusEst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
