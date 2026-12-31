module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Bands
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.KochTataru.Energy
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach


open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.SobolevSolution

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Stress potential

For unit-equation solutions of order 6 write

* `potential u t = ∫ s in 0..t, H(t-s) (u ⊗ u)(s)`
* `response u t = P div (potential u t)`.

Here are their basic identities and the two bootstrap estimates:
`Bootstrap.response_speed` (recent-time estimate) and `Bootstrap.gain` (potential energy).
-/

open _root_.MeasureTheory Filter Set
open scoped Real RealInnerProductSpace Topology

namespace ViscosityControl

open scoped FastVector FastLp FastSob FastNormed

namespace KochTataru

section Potential

open intervalIntegral

abbrev Vel := Sobolev 6 R3
abbrev Ten := Sobolev 6 Tensor

theorem ord6 : 2 ≤ (Weight.polynomial 6).order := by decide

def flux (f : Vel) : Ten := HartleySpace.outer f f

def input (u : ℝ → Vel) (t s : ℝ) : Ten := HartleySpace.heat (t - s) (flux (u s))

def potential (u : ℝ → Vel) (t : ℝ) : Ten := ∫ s in 0..t, input u t s

def response (u : ℝ → Vel) (t : ℝ) : Sobolev 5 R3 := projected (potential u t)

theorem continuous_flux : Continuous flux :=
  HartleySpace.outer.continuous.clm_apply continuous_id

theorem potential_zero (u : ℝ → Vel) : potential u 0 = 0 := by simp [potential]

variable {u : ℝ → Vel} {s t T : ℝ}

theorem flux_bound (f : Vel) (x : R3) : ‖flux f x‖ ≤ ‖f x‖ ^ 2 := by
  rw [flux, HartleySpace.outer_apply ord6, sq]
  exact norm_outer_le ..

theorem continuous_input (hu : ContinuousOn u (Icc 0 T)) (ht : t ≤ T) :
    ContinuousOn (input u t) (Icc 0 t) :=
  HartleySpace.continuousOn_heat (continuousOn_const.sub continuousOn_id)
    (continuous_flux.comp_continuousOn (hu.mono (Icc_subset_Icc_right ht)))
    (fun _ h => sub_nonneg.mpr h.2)

theorem integrable_input (hu : ContinuousOn u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (input u t) volume 0 t :=
  (continuous_input hu ht.2).intervalIntegrable_of_Icc ht.1

theorem continuous_potential (hu : ContinuousOn u (Icc 0 T)) (hT : 0 ≤ T) :
    ContinuousOn (potential u) (Icc 0 T) := by
  obtain ⟨g, hc, _, h⟩ := IsGenerated.average (HartleySpace.continuousOn_heatTo_apply le_rfl)
    (continuous_flux.comp_continuousOn hu) (left_mem_Icc.mpr hT)
  simp only [sub_zero] at h
  exact (continuous_id.smul hc).continuousOn.congr h

theorem map_source {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hu : ContinuousOn u (Icc 0 T)) (hs : s ∈ Ico 0 T)
    {k : ℕ} (L : Ten →L[ℝ] Sobolev k E) (hk : 4 ≤ k)
    (comm : ∀ r, 0 ≤ r → ∀ f, L (HartleySpace.heat r f) = HartleySpace.heat r (L f)) :
    HasSource (fun t => L (potential u t)) s (low (L (flux (u s)))) := by
  have cp := continuous_potential hu (hs.1.trans hs.2.le)
  refine hasSource hk (L.continuous.comp_continuousOn cp)
    ((low.comp L).continuous.comp_continuousOn
      (continuous_flux.comp_continuousOn hu)) 0 ?_ hs
  intro t ht
  rw [map_zero, zero_add]
  refine Volterra.map_integral ht.1 (low.comp L) (integrable_input hu ht) fun r hr => ?_
  simp only [ContinuousLinearMap.comp_apply, input, Function.comp_apply]
  rw [comm _ (sub_nonneg.mpr hr.2.le), low_heat (by omega) (sub_nonneg.mpr hr.2.le)]

theorem potential_source (hu : ContinuousOn u (Icc 0 T)) (hs : s ∈ Ico 0 T) :
    HasSource (potential u) s (low (flux (u s))) :=
  map_source hu hs (.id ℝ Ten) (by decide) (by intros; rfl)

theorem response_source (hu : ContinuousOn u (Icc 0 T)) (hs : s ∈ Ico 0 T) :
    HasSource (response u) s (low (projected (flux (u s)))) :=
  map_source hu hs projected (by decide) fun _ hr f => (heat_projected f hr).symm

/-- Internal form of the mild equation `u = heat f - response`. -/
structure Evolves (u : ℝ → Vel) (f : Vel) (T : ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  mild : ∀ t ∈ Icc 0 T, low (u t) = low (HartleySpace.heat t f) - low (response u t)

variable {f : Vel}

theorem Evolves.mono (h : Evolves u f T) (ht : t ≤ T) : Evolves u f t :=
  ⟨h.cont.mono (Icc_subset_Icc_right ht), fun s hs => h.mild s (Icc_subset_Icc_right ht hs)⟩

theorem evolves_maximal (h : T < SobolevSolution.lifespan 1 1 f) :
    Evolves (SobolevSolution.solution 1 1 f) f T := by
  let u := SobolevSolution.solution 1 1 f
  have lwp := SobolevSolution.lwp ℝ ord6 zero_lt_one 1
  have hc : ContinuousOn u (Icc 0 T) := lwp.continuous h
  change Evolves u f T
  refine ⟨hc, fun t ht => ?_⟩
  refine (((lwp.formula h).map low).eqn ht).trans ?_
  rw [SobolevSolution.free, one_mul, sub_eq_add_neg]
  congr 1
  symm
  refine Volterra.map_integral ht.1 (-(low.comp projected)) (integrable_input hc ht) fun s hs => ?_
  symm
  have hp := sub_pos.mpr hs.2
  simp only [SobolevSolution.kernel_flux_zero, one_mul, one_smul,
    map_neg, neg_inj, neg_apply, ContinuousLinearMap.comp_apply, input]
  have h := (flux (u s)).hasHart
  exact ((h.stokes hp).toWeight (Weight.polynomial_mono (show 2 ≤ 6 by decide))).eq
    ((h.stokesTo (v := .polynomial 5) hp.le (fun _ => le_rfl)).toWeight
      (Weight.polynomial_mono (by decide))) fun _ => rfl

theorem via_dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (B : ℝ) (h : ∀ L : E →L[ℝ] ℝ, (∀ y, L y ≤ ‖y‖) → L x ≤ B) :
    ‖x‖ ≤ B := by
  obtain ⟨L, hL, hx⟩ := exists_dual_vector'' ℝ x
  change L x = ‖x‖ at hx
  rw [← hx]
  apply h
  intro y
  exact (Real.le_norm_self _).trans ((L.le_opNorm y).trans
    (mul_le_of_le_one_left (norm_nonneg y) hL))

/-- Recent-time integral bound from comparison (cost `1 / √(t-s)`). -/
theorem compare_recent (ht : 0 < t) {P : ℝ} (hp : 0 ≤ P) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Icc 0 t))
    (hm : F (t / 2) ≤ P / √(t - t / 2))
    (hd : ∀ s ∈ Ioo (t / 2) t, ∃ d, HasDerivWithinAt F d (Ici s) s ∧
      d ≤ (2 * P / t) / √(t - s)) :
    F t ≤ 6 * P / √t := by
  let G s := F s + (4 * P / t) * √(t - s)
  have aux : G t ≤ G (t / 2) := by
    refine compare_right (by linarith) ?_ ?_
    · exact (hc.mono (Icc_subset_Icc_left (by positivity))).add (by fun_prop)
    intro s hs
    obtain ⟨d, hfd, h⟩ := hd s hs
    have hz := (((hasDerivAt_id' s).const_sub t).sqrt (sub_ne_zero.mpr hs.2.ne')).const_mul
      (4 * P / t)
    refine ⟨_, hfd.fun_add hz.hasDerivWithinAt, ?_⟩
    linear_combination h
  have half : 0 < t - t / 2 := by linarith
  calc
    F t ≤ G (t / 2) := by simpa [G] using aux
    _ ≤ P / √(t - t / 2) + (4 * P / t) * √(t - t / 2) := add_le_add_left hm _
    _ = 6 * P / (2 * √(t - t / 2)) := by
      rw [show t - t / 2 = t / 2 by ring]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := by
      gcongr
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt ht.le, mul_pow, Real.sq_sqrt half.le]
      linarith

/-- Bootstrap hypotheses on `[0,T]`, at size `b`. -/
structure Bootstrap (u : ℝ → Vel) (T b : ℝ) : Prop where
  speed : ∀ t ∈ Icc 0 T, √t * ‖(u t).toBoundedContinuous‖ ≤ b
  potential_le : ∀ t ∈ Icc 0 T, ‖(potential u t).toBoundedContinuous‖ ≤ b ^ 2

variable {b K : ℝ}

theorem read_low {k : ℕ} (hk : 2 ≤ k) (hs : 0 ≤ s) (g : Sobolev k R3) (x : R3) :
    read s x (low g) = HartleySpace.heat s g x := by
  rw [read_apply, ← low_heat hk hs, low_apply hk]

theorem read_projected (hK : KernelBound K) (ht : 0 < t)
    {A : ℝ} (g : Ten) (hg : ∀ y, ‖g y‖ ≤ A) (x : R3) :
    ‖read t x (low (projected g))‖ ≤ K * A / √t := by
  rw [read_low (k := 5) (by decide) ht.le, heat_projected g ht.le]
  exact hK.bound ht g hg x

theorem Bootstrap.velocity (h : Bootstrap u T b) (ht : t ∈ Ioc 0 T) (x : R3) :
    ‖u t x‖ ≤ b / √t :=
  (HartleySpace.norm_apply_le ord6 ..).trans ((le_div_iff₀' (Real.sqrt_pos.2 ht.1)).mpr
    (h.speed t ⟨ht.1.le, ht.2⟩))

theorem Bootstrap.ten_bound (h : Bootstrap u T b) (ht : t ∈ Icc 0 T) (x : R3) :
    ‖potential u t x‖ ≤ b ^ 2 :=
  (HartleySpace.norm_apply_le ord6 ..).trans (h.potential_le t ht)

/-- Quadratic speed cost of response. Test the PDE with backwards
heat kernel, from the half-time. -/
theorem Bootstrap.response_speed (h : Bootstrap u T b) (hu : ContinuousOn u (Icc 0 T))
    (hK : KernelBound K) (ht : t ∈ Ioc 0 T) (x : R3) :
    ‖response u t x‖ ≤ 6 * (K * b ^ 2) / √t := by
  have hp := ht.1
  have hk := hK.pos
  apply via_dual
  intro L hL
  let F s := L (read (t - s) x (low (response u s)))
  have eq : F t = L (response u t x) := by
    unfold F
    rw [sub_self, read_zero, low_apply (k := 5) (by decide)]
  rw [← eq]
  refine compare_recent hp (by positivity) F ?_ ?_ ?_
  · have c := (continuous_potential hu (hp.le.trans ht.2)).mono (Icc_subset_Icc_right ht.2)
    have cu := low.continuous.comp_continuousOn (projected.continuous.comp_continuousOn c)
    exact L.continuous.comp_continuousOn (continuousOn_read
      (continuousOn_const.sub continuousOn_id) cu (fun _ h => sub_nonneg.mpr h.2) x)
  · have hh : t / 2 < t := by linarith
    exact (hL _).trans (read_projected hK (sub_pos.mpr hh)
      (potential u (t / 2)) (h.ten_bound ⟨by positivity, hh.le.trans ht.2⟩) x)
  · intro s hs
    have sp := (half_pos hp).trans hs.1
    have sl := hs.2.trans_le ht.2
    have deriv := (response_source hu ⟨sp.le, sl⟩).test (by decide) hs.2 x
    refine ⟨_, L.hasFDerivAt.comp_hasDerivWithinAt s deriv, ?_⟩
    apply (hL _).trans
    rw [show 2 * (K * b ^ 2) / t = K * (b ^ 2 / (t / 2)) by ring]
    refine read_projected hK (sub_pos.mpr hs.2) _ (fun y => ?_) x
    calc
      _ ≤ ‖u s y‖ ^ 2 := flux_bound ..
      _ ≤ (b / √s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h.velocity ⟨sp, sl.le⟩ y) _
      _ = b ^ 2 / s := by rw [div_pow, Real.sq_sqrt sp.le]
      _ ≤ _ := by gcongr; exact hs.1.le

/-! ### Energy bound on the potential -/

theorem Evolves.mild_apply (h : Evolves u f T) (ht : t ∈ Icc 0 T) (x : R3) :
    u t x = HartleySpace.heat t f x - response u t x := by
  rw [← low_apply (k := 6) (by decide) (u t), h.mild t ht, HartleySpace.sub_apply order2,
    low_apply (k := 6) (by decide), low_apply (k := 5) (by decide)]

/-- Free heat speed. -/
def linear {k : ℕ} (g : Sobolev k R3) (t : ℝ) := ‖(HartleySpace.heat t g).toBoundedContinuous‖

theorem continuous_linear {k : ℕ} (g : Sobolev k R3) :
    ContinuousOn (linear g) (Ici 0) :=
  continuous_speed g

/-- Up to half time, use the localized Leray estimate;
afterwards, just use response speed. -/
theorem Bootstrap.response_energy (h : Bootstrap u T b) (hu : ContinuousOn u (Icc 0 T))
    (hK : KernelBound K) (ht : t ≤ T) (hs : s ∈ Ioo 0 t) (x : R3) :
    read (t - s) x (square vecQ (low (response u s))) ≤
      12 * read (t - s) x (diss tensorQ (potential u s)) + 12000 * (K * b ^ 2) ^ 2 / t := by
  have hr := sub_pos.mpr hs.2
  have tp := hs.1.trans hs.2
  have sT := hs.2.le.trans ht
  rw [show 12000 * (K * b ^ 2) ^ 2 / t = 6000 * (K * b ^ 2) ^ 2 / (t / 2) by ring]
  rcases le_total s (t / 2) with early | late
  · apply (local_leray hK (potential u s) (sq_nonneg b) (h.ten_bound ⟨hs.1.le, sT⟩) hr x).trans
    apply add_le_add
    · linear_combination 4 * div_energy (potential u s) hr.le x
    · exact div_le_div_of_nonneg_left (by positivity) (half_pos tp) (by linarith only [early])
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (diss_nonneg (potential u s) hr.le x)))
    refine read_le hr.le x _ fun y => ?_
    rw [square_apply, low_apply (k := 5) (by decide), vec_self]
    apply (pow_le_pow_left₀ (norm_nonneg _) (h.response_speed hu hK ⟨hs.1, sT⟩ y) 2).trans
    rw [div_pow, Real.sq_sqrt hs.1.le, mul_pow]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (half_pos tp) late

theorem Bootstrap.production (h : Bootstrap u T b) (hu : Evolves u f T)
    (hb : 144 * b ^ 2 ≤ 1) (hs : s ∈ Icc 0 T)
    (L : Tensor →L[ℝ] ℝ) (hL : ∀ a, L a ≤ ‖a‖) {r : ℝ} (hr : 0 ≤ r) (x : R3) :
    L (read r x (low (flux (u s)))) +
      48 * read r x (form tensorQ (low (potential u s)) (low (flux (u s)))) ≤
        4 * read r x (square vecQ (low (response u s))) + 4 * linear f s ^ 2 := by
  rw [← read_map hr, ← smul_eq_mul (48 : ℝ), ← map_smul, ← map_add,
    ← smul_eq_mul (4 : ℝ), ← map_smul (read r x) (4 : ℝ)]
  apply read_le_add hr
  intro y
  simp only [HartleySpace.add_apply order2,
    HartleySpace.map_apply order2, HartleySpace.smul_apply order2,
    smul_eq_mul, form_apply, square_apply, vec_self, low_apply (k := 6) (by decide),
    low_apply (k := 5) (by decide)]
  calc
    _ ≤ 2 * ‖u s y‖ ^ 2 := by
      have hv : 144 * ‖potential u s y‖ ≤ 1 := by
        linear_combination hb + 144 * h.ten_bound hs y
      linear_combination hL (flux (u s) y) + 2 * flux_bound (u s) y + ‖flux (u s) y‖ * hv +
        48 * tensor_bound (potential u s y) (flux (u s) y)
    _ ≤ 2 * (linear f s + ‖response u s y‖) ^ 2 := by
      rw [hu.mild_apply hs]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
        (add_le_add_left (HartleySpace.norm_apply_le ord6 ..) _)) _
    _ ≤ _ := by linarith only [sq_nonneg (linear f s - ‖response u s y‖)]

theorem compare_primitive (ht : 0 < t) (v : ℝ → ℝ) (hv : ContinuousOn v (Ici 0))
    (A C : ℝ) (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 t)) (h0 : F 0 = 0)
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivWithinAt F d (Ici s) s ∧ d ≤ A * v s + C / t) :
    F t ≤ A * (∫ s in 0..t, v s) + C := by
  let G y := ∫ s in 0..y, v s
  have cont {y : ℝ} (hy : 0 ≤ y) : ContinuousOn v (uIcc 0 y) := by
    rw [uIcc_of_le hy]; exact hv.mono Icc_subset_Ici_self
  have cg : ContinuousOn G (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact continuousOn_primitive_interval (cont ht.le).integrableOn_Icc
  have dg s (hs : 0 < s) : HasDerivAt G (v s) s :=
    integral_hasDerivAt_right (cont hs.le).intervalIntegrable
      ((hv.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ hs)
      (hv.continuousAt (Ici_mem_nhds hs))
  let H y := F y - (A * G y + C / t * y)
  have h : H t ≤ H 0 := by
    refine compare_right ht.le (by unfold H; fun_prop) ?_
    intro s hs
    obtain ⟨d, he, h⟩ := hd s hs
    refine ⟨_, he.fun_sub ((((dg s hs.1).const_mul A).fun_add
      ((hasDerivAt_id' s).const_mul (C / t))).hasDerivWithinAt), ?_⟩
    simpa only [mul_one] using sub_nonpos.mpr h
  simpa [H, G, h0, div_mul_cancel₀ C ht.ne'] using h

/-- The potential bound improvement.
Control the `production` terms by response energy plus squared free heat speed.
Then pay for response energy with the dissipation. -/
theorem Bootstrap.gain (h : Bootstrap u T b) (hu : Evolves u f T)
    (hK : KernelBound K) (hb : 144 * b ^ 2 ≤ 1) (ht : t ∈ Ioc 0 T) (x : R3) :
    ‖potential u t x‖ ≤ 4 * (∫ s in 0..t, linear f s ^ 2) + 48000 * (K * b ^ 2) ^ 2 := by
  apply via_dual
  intro L hL
  let F s :=
    L (read (t - s) x (low (potential u s))) +
      24 * read (t - s) x (square tensorQ (low (potential u s)))
  have hi : L (potential u t x) ≤ F t := by
    unfold F
    rw [sub_self, read_zero, read_zero, square_apply, low_apply (k := 6) (by decide)]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (tensor_pos _))
  apply hi.trans
  refine compare_primitive ht.1 (fun s => linear f s ^ 2)
    ((continuous_linear f).fun_pow 2) _ _ F ?_ ?_ ?_
  · have cp := low.continuous.comp_continuousOn
      ((continuous_potential hu.cont (ht.1.le.trans ht.2)).mono (Icc_subset_Icc_right ht.2))
    have ct : ContinuousOn (fun s => t - s) (Icc 0 t) := by fun_prop
    have hn : ∀ s ∈ Icc 0 t, 0 ≤ t - s := fun _ hs => sub_nonneg.mpr hs.2
    exact (L.continuous.comp_continuousOn (continuousOn_read ct cp hn x)).add
      (continuousOn_const.mul (continuousOn_read ct
        ((continuous_square tensorQ).comp_continuousOn cp) hn x))
  · simp only [F, potential_zero, map_zero, square, mul_zero, add_zero]
  · intro s hs
    have sT := hs.2.trans_le ht.2
    have source := potential_source hu.cont ⟨hs.1.le, sT⟩
    refine ⟨_, (L.hasFDerivAt.comp_hasDerivWithinAt s (source.test (by decide) hs.2 x)).fun_add
      ((source.energy (by decide) tensor_sym hs.2 x).const_mul 24), ?_⟩
    linear_combination
      h.production hu hb ⟨hs.1.le, sT.le⟩ L hL (sub_nonneg.mpr hs.2.le) x +
      4 * h.response_energy hu.cont hK ht.2 hs x

end Potential

/-!
## Closing the potential bootstrap

Paper V §5. The core result here is the threshold theorem at order
6 and unit coefficients. We conclude by regularization, symmetry
and the fixed-band argument.
-/

section

variable {K b T s t : ℝ}

theorem close_two {v p : ℝ → ℝ} {c d : ℝ}
    (vc : ContinuousOn v (Icc 0 T)) (pc : ContinuousOn p (Icc 0 T))
    (hz : v 0 < c ∧ p 0 < d)
    (step : ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc 0 t, v s ≤ c ∧ p s ≤ d) → v t < c ∧ p t < d) :
    ∀ t ∈ Icc 0 T, v t ≤ c ∧ p t ≤ d := by
  let S := (fun x => (v x, p x)) ⁻¹' (Iic c ×ˢ Iic d)
  have hc : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (vc.prodMk pc).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.prod isClosed_Iic)
  suffices Icc 0 T ⊆ S from fun _ ht => this ht
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ⟨hz.1.le, hz.2.le⟩ ?_
  intro t ht h
  have gain : v t < c ∧ p t < d := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact hz
    · exact step t ⟨ht', ht.2.le⟩ (fun _ hm => h hm)
  have hm : Icc 0 T ∈ 𝓝[>] t :=
    mem_of_superset (Ioc_mem_nhdsGT ht.2) (fun _ hx => ⟨ht.1.trans hx.1.le, hx.2⟩)
  exact nhdsWithin_le_of_mem hm (((vc.prodMk pc) t ⟨ht.1, ht.2.le⟩).tendsto
    (prod_mem_nhds (Iic_mem_nhds gain.1) (Iic_mem_nhds gain.2)))

/-- Smallness condition (only free heat flow). -/
structure Small (K b : ℝ) (f : Vel) : Prop where
  kernel : KernelBound K
  pos : 0 < b
  tiny : K * b ≤ 1 / 1000
  energy (t : ℝ) (ht : 0 ≤ t) : ∫ s in 0..t, linear f s ^ 2 ≤ (b / 4) ^ 2

variable {f : Vel}

theorem Small.stress (h : Small K b f) : K * b ^ 2 ≤ b / 1000 := by
  have := h.pos
  linear_combination b * h.tiny

theorem Small.cutoff (h : Small K b f) : 144 * b ^ 2 ≤ 1 := by
  have hle := le_mul_of_one_le_left h.pos.le h.kernel.one_le
  linarith only [pow_le_pow_left₀ h.pos.le (hle.trans h.tiny) 2]

theorem norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Sobolev 6 E} {B : ℝ} (h : ∀ x, ‖f x‖ ≤ B) : ‖f.toBoundedContinuous‖ ≤ B := by
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  simpa only [HartleySpace.toBoundedContinuous_apply ord6] using h

theorem linear_mono (hs : 0 ≤ s) (hst : s ≤ t) (f : Vel) :
    linear f t ≤ linear f s := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hr := sub_pos.mpr hlt
  rw [← sub_add_cancel t s, linear, HartleySpace.heat_add hr.le hs]
  apply norm_le
  intro x
  rw [HartleySpace.heat, heatTo_eq _ hr]
  exact norm_heat_le hr.le (HartleySpace.norm_apply_le ord6 _) x

theorem Small.linear_le (h : Small K b f) (ht : 0 < t) : linear f t ≤ (b / 4) / √t := by
  have := h.pos
  rw [le_div_iff₀' (Real.sqrt_pos.mpr ht)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ht.le]
  calc
    _ = ∫ _s in 0..t, linear f t ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ ∫ s in 0..t, linear f s ^ 2 :=
      intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
        ((((continuous_linear f).mono Icc_subset_Ici_self).pow 2).intervalIntegrable_of_Icc ht.le)
        (fun s hs => pow_le_pow_left₀ (norm_nonneg _) (linear_mono hs.1 hs.2 f) 2)
    _ ≤ _ := h.energy t ht.le

variable {u : ℝ → Vel}

theorem Small.gain_speed (h : Small K b f) (hu : Evolves u f T)
    (hT : 0 < T) (boot : Bootstrap u T b) : √T * ‖(u T).toBoundedContinuous‖ < b := by
  have gain : √T * ‖(u T).toBoundedContinuous‖ ≤ b / 4 + 6 * (K * b ^ 2) := by
    rw [← le_div_iff₀' (Real.sqrt_pos.mpr hT), add_div]
    apply norm_le
    intro x
    rw [hu.mild_apply ⟨hT.le, le_rfl⟩]
    exact (norm_sub_le ..).trans (add_le_add
      ((HartleySpace.norm_apply_le ord6 ..).trans (h.linear_le hT))
      (boot.response_speed hu.cont h.kernel ⟨hT, le_rfl⟩ x))
  linarith only [gain, h.stress, h.pos]

theorem Small.gain_potential (h : Small K b f) (hu : Evolves u f T)
    (hT : 0 < T) (boot : Bootstrap u T b) : ‖(potential u T).toBoundedContinuous‖ < b ^ 2 := by
  have gain := norm_le (boot.gain hu h.kernel h.cutoff ⟨hT, le_rfl⟩)
  apply gain.trans_lt
  have := h.kernel.pos
  linarith only [h.energy T hT.le, pow_le_pow_left₀ (by positivity) h.stress 2,
    pow_pos h.pos 2]

theorem Small.bootstrap (h : Small K b f) (hu : Evolves u f T)
    (hT : 0 ≤ T) : Bootstrap u T b := by
  suffices ∀ t ∈ Icc 0 T, √t * ‖(u t).toBoundedContinuous‖ ≤
    b ∧ ‖(potential u t).toBoundedContinuous‖ ≤ b ^ 2 from
    ⟨fun t ht => (this t ht).1, fun t ht => (this t ht).2⟩
  apply close_two
  · exact continuousOn_id.sqrt.mul
      (HartleySpace.toBoundedContinuous.continuous.comp_continuousOn hu.cont).norm
  · exact (HartleySpace.toBoundedContinuous.continuous.comp_continuousOn
      (continuous_potential hu.cont hT)).norm
  · simp [potential_zero, h.pos]
  · intro t ht ok
    have boot : Bootstrap u t b := ⟨fun s hs => (ok s hs).1, fun s hs => (ok s hs).2⟩
    exact ⟨h.gain_speed (hu.mono ht.2) ht.1 boot, h.gain_potential (hu.mono ht.2) ht.1 boot⟩

/-- Uniform in both inspection time and heat smoothing time. -/
theorem Small.heated (h : Small K b f) (hu : Evolves u f T)
    (hT : 0 ≤ T) (hs : 0 < s) : √s * linear (u T) s ≤ b := by
  have boot := h.bootstrap hu hT
  have hmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr hs)]
  apply norm_le
  intro x
  have rd := read_low (k := 6) (by decide) hs.le
  rw [← rd, hu.mild T hmem, map_sub, rd, ← HartleySpace.heat_add hs.le hT]
  calc
    _ ≤ linear f (s + T) + K * b ^ 2 / √s :=
      (norm_sub_le ..).trans (add_le_add (HartleySpace.norm_apply_le ord6 ..)
        (read_projected h.kernel hs _ (boot.ten_bound hmem) x))
    _ ≤ (b / 4) / √s + K * b ^ 2 / √s := by
      gcongr
      exact (linear_mono hs.le (le_add_of_nonneg_right hT) f).trans (h.linear_le hs)
    _ ≤ _ := by
      rw [← add_div]
      gcongr
      linarith only [h.stress, h.pos]

theorem Small.march (h : Small K b f) (T : ℝ) : T < SobolevSolution.lifespan 1 1 f := by
  have lwp := SobolevSolution.lwp ℝ ord6 zero_lt_one 1
  obtain ⟨s, hs₀, hs'⟩ := EReal.exists_between_coe_real (lwp.lifespan_pos f)
  have hs := EReal.coe_pos.mp hs₀
  obtain ⟨B, bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (HartleySpace.toBoundedContinuous.continuous.comp_continuousOn (lwp.continuous hs'))
  refine SobolevSolution.continue_of_speed (SobolevSolution.good_polynomial (by decide)) zero_lt_one
    (max B (b / √s)) ?_
  intro t ht ht' x
  rcases le_total t s with hts | hst
  · exact le_max_of_le_left ((HartleySpace.norm_apply_le ord6 ..).trans (bd t ⟨ht.1, hts⟩))
  · have boot := h.bootstrap (evolves_maximal ht') ht.1
    refine le_max_of_le_right ((boot.velocity ⟨hs.trans_le hst, le_rfl⟩ x).trans ?_)
    have := h.pos
    gcongr

/-- The unit-coefficient problem for high regularity, allowing
an arbitrarily small margin of error on the right. -/
structure Core (χ : Dyadic) (δ C : ℝ) : Prop where
  tiny : 0 < δ
  big : 1 ≤ C
  high {f : Vel} {z : ℝ} (hf : χ.besovLorentzQuasinorm 2 f < z) (hz : z < δ) (t : ℝ) (ht : 0 ≤ t) :
    t < SobolevSolution.lifespan 1 1 f ∧ ∀ j, χ.band (SobolevSolution.solution 1 1 f t) j ≤ C * z

theorem core (χ : Dyadic) : ∃ δ C, Core χ δ C := by
  obtain ⟨K, hK⟩ := exists_kernelBound
  obtain ⟨A, hA, energy⟩ := χ.heat_estimate ord6
  obtain ⟨C, hC, peel⟩ := χ.band_le_heat ord6
  let L := 4 * √A
  have hL : 0 < L := by unfold L; positivity
  have hk := hK.pos
  refine ⟨(1 / 1000) / (K * L), max 1 (C * L), by positivity, le_max_left .., ?_⟩
  intro f z hf hz t ht
  have hn := (χ.hasStrongBound_besovLorentzQuasinorm ord6 f).nn
  have hp : 0 < z := hn.trans_lt hf
  have h : Small K (L * z) f := by
    refine ⟨hK, by positivity, ?_, fun r hr => ?_⟩
    · rw [← mul_assoc]
      exact (lt_div_iff₀' (by positivity)).mp hz |>.le
    · apply (energy f hr).trans
      rw [show L * z / 4 = √A * z by unfold L; ring, mul_pow, Real.sq_sqrt hA.le]
      gcongr
  have ht' := h.march t
  refine ⟨ht', fun j => (peel _ j).trans ?_⟩
  have hb := h.heated (evolves_maximal ht') ht (pow_pos (dyadicScale_pos (-j)) 2)
  rw [Real.sqrt_sq (dyadicScale_pos _).le] at hb
  apply (mul_le_mul_of_nonneg_left hb hC.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hp.le

end

/-! ### Transfer the estimate to other orders

Restart at arbitrarily small positive times. The order-6 result
applies there by smoothing; smallness of the initial norm still
yields the required smallness after restart, since the equivalent
dyadic cost is continuous in the Sobolev space.
-/

variable {χ : Dyadic} {δ C z t : ℝ} {k : ℕ} {f : Sobolev k R3}

theorem small_restart (hk : 2 ≤ k) (hf : 2 * χ.besovLorentzQuasinorm 2 f < z) (ht : 0 < t) :
    ∃ s ∈ Ioc 0 t, s < SobolevSolution.lifespan 1 1 f ∧
      χ.besovLorentzQuasinorm 2 (SobolevSolution.solution 1 1 f s) < z := by
  have lwp := SobolevSolution.lwp ℝ (polynomial_order hk) zero_lt_one 1
  obtain ⟨a, h₀, h₁⟩ := EReal.exists_between_coe_real (lwp.lifespan_pos f)
  have ha := EReal.coe_pos.mp h₀
  have hc : Tendsto (SobolevSolution.solution 1 1 f) (𝓝[>] 0) (𝓝 f) := by
    have h := (lwp.continuous h₁ 0 (left_mem_Icc.mpr ha.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT ha) Ioc_subset_Icc_self)
    simpa only [lwp.solution_zero f] using h.tendsto
  have cd : Tendsto (fun s => χ.cost 2 (SobolevSolution.solution 1 1 f s))
      (𝓝[>] 0) (𝓝 (χ.cost 2 f)) :=
    ((χ.continuous_cost (polynomial_order hk) le_rfl).tendsto f).comp hc
  have low : χ.cost 2 f < z :=
    lt_of_le_of_lt ((χ.hasStrongBound_besovLorentzQuasinorm
      (polynomial_order hk) f).cesaroMean_size_le le_rfl) hf
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min ht ha))).and
    (cd.eventually (gt_mem_nhds low))).exists
  obtain ⟨hst, hsa⟩ := le_min_iff.mp hs'
  exact ⟨s, ⟨hs, hst⟩, lt_of_le_of_lt (EReal.coe_le_coe hsa) h₁,
    lt_of_le_of_lt (χ.besovLorentzQuasinorm_le_cost (polynomial_order hk) le_rfl _) h⟩

theorem Core.transfer (h : Core χ δ C) (hk : 2 ≤ k)
    (hf : 2 * χ.besovLorentzQuasinorm 2 f < z) (hz : z < δ) (ht : 0 ≤ t) :
    t < SobolevSolution.lifespan 1 1 f ∧ ∀ j, χ.band
      (SobolevSolution.solution 1 1 f t) j ≤ C * z := by
  rcases ht.eq_or_lt with rfl | ht
  · have lwp := SobolevSolution.lwp ℝ (polynomial_order hk) zero_lt_one 1
    rw [show SobolevSolution.solution 1 1 f 0 = f from lwp.solution_zero f]
    have strong := χ.hasStrongBound_besovLorentzQuasinorm (polynomial_order hk) f
    have hle : χ.besovLorentzQuasinorm 2 f ≤ z := by linarith only [strong.nn, hf]
    exact ⟨lwp.lifespan_pos f, fun j => ((strong.bound j).trans hle).trans
      (le_mul_of_one_le_left (strong.nn.trans hle) h.big)⟩
  obtain ⟨s, ⟨hs, hst⟩, hs', hβ⟩ := small_restart hk hf ht
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ t = s + r := ⟨_, sub_nonneg.mpr hst, by ring⟩
  let g : Vel := SobolevSolution.solLift (.polynomial 6) 1 1 f s
  have hg : ∀ x, g x = SobolevSolution.solution 1 1 f s x :=
    SobolevSolution.solLift_apply (SobolevSolution.good_polynomial hk)
      (SobolevSolution.good_polynomial (by decide))
      zero_lt_one hs hs'
  have small : χ.besovLorentzQuasinorm 2 g < z := by rwa [funext hg]
  obtain ⟨life, sol⟩ := SobolevSolution.compatible (SobolevSolution.good_polynomial (by decide))
    (SobolevSolution.good_polynomial hk) zero_lt_one 1 hg
  obtain ⟨hl, bd⟩ := h.high small hz r hr
  have life' : ((s + r : ℝ) : EReal) < SobolevSolution.lifespan 1 1 f := by
    rwa [SobolevSolution.restart_lifespan (polynomial_order hk) zero_lt_one hs.le hs' hr, ← life]
  rw [SobolevSolution.restart
    (polynomial_order hk) zero_lt_one hs.le hr life', ← funext (sol r hr hl).2]
  exact ⟨life', bd⟩

theorem Core.unit (h : Core χ δ C) (hk : 2 ≤ k)
    (hf : χ.besovLorentzQuasinorm 2 f < δ / 2) (ht : 0 ≤ t) :
    t < SobolevSolution.lifespan 1 1 f ∧ ∀ j, χ.band
      (SobolevSolution.solution 1 1 f t) j ≤ (2 * C) * χ.besovLorentzQuasinorm 2 f := by
  let y := 2 * χ.besovLorentzQuasinorm 2 f
  have hy : y < δ := by unfold y; linarith only [hf]
  constructor
  · obtain ⟨z, hz, hz'⟩ := exists_between hy
    exact (h.transfer hk hz hz' ht).1
  · intro j
    rw [show 2 * C * χ.besovLorentzQuasinorm 2 f = C * y by unfold y; ring]
    apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun z => z) (𝓝[>] y) (𝓝 y)).const_mul C)
    filter_upwards [Ioo_mem_nhdsGT hy] with z hz
    exact (h.transfer hk hz.1 hz.2 ht).2 j

theorem Core.scaled (h : Core χ δ C) (hk : 2 ≤ k)
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (hf : c * χ.besovLorentzQuasinorm 2 f < ν * (δ / 2)) (ht : 0 ≤ t) :
    t < SobolevSolution.lifespan ν c f ∧ ∀ j, χ.band
      (SobolevSolution.solution ν c f t) j ≤ (2 * C) * χ.besovLorentzQuasinorm 2 f := by
  let a := c / ν
  let g := SobolevSolution.rescale a 1 0 f
  have ha : 0 < a := div_pos hc hν
  have size : χ.besovLorentzQuasinorm 2 g = a * χ.besovLorentzQuasinorm 2 f := by
    rw [show g = a • f from SobolevSolution.rescale_one hk _ _,
      χ.besovLorentzQuasinorm_two_smul (polynomial_order hk), abs_of_pos ha]
  have small : χ.besovLorentzQuasinorm 2 g < δ / 2 := by
    rwa [size, show a = c / ν by rfl, div_mul_eq_mul_div, div_lt_iff₀' hν]
  have ht' := mul_nonneg hν.le ht
  obtain ⟨hl, bd⟩ := h.unit hk small ht'
  have hr := inv_pos.mpr hν
  have vis : 1 * 1 ^ 2 = ν⁻¹ * ν := by rw [inv_mul_cancel₀ hν.ne']; ring
  have amp : 1 * a * 1 = ν⁻¹ * c := by unfold a; ring
  have he : ν⁻¹ * (ν * t) = t := inv_mul_cancel_left₀ hν.ne' _
  have res : SobolevSolution.Resize ν c 1 1 a ν⁻¹ 1 :=
    ⟨hν, ha.ne', hr, zero_lt_one, vis, amp⟩
  have life := (res.lifespan_iff hk 0 f _).mp hl
  have sol := res.solution_eq hk 0 ht' life
  rw [he] at life sol
  refine ⟨life, fun j => ?_⟩
  have b := bd j
  rw [sol, SobolevSolution.rescale_one hk, χ.band_smul (polynomial_order hk), abs_of_pos ha,
    size, mul_left_comm (2 * C)] at b
  exact (mul_le_mul_iff_right₀ ha).mp b

end KochTataru

theorem uniform_frequency_bands : SquareThreshold := by
  intro χ
  obtain ⟨δ, C, h⟩ := KochTataru.core χ
  refine ⟨δ / 2, half_pos h.tiny, 2 * C, mul_pos (by norm_num) (zero_lt_one.trans_le h.big), ?_⟩
  intro k hk ν c hν hc f hf
  refine ⟨?_, fun t ht => (h.scaled hk hν hc hf ht).2⟩
  rw [EReal.eq_top_iff_forall_lt]
  exact fun t => (EReal.coe_le_coe (le_max_left t 0)).trans_lt
    (h.scaled hk hν hc hf (le_max_right ..)).1

theorem square_obstruction : PreparationObstruction := by
  intro χ k hk ν hν g hg
  have ho := polynomial_order hk
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! he
    exact hg (HartleySpace.ext fun x => by rw [he, HartleySpace.zero_apply ho])
  obtain ⟨j, hj⟩ := χ.exists_band_pos ho hx
  obtain ⟨a, ha, A, hA, bands⟩ := uniform_frequency_bands χ
  obtain ⟨b, hb, hbj⟩ := exists_between hj
  have high : {v : Sobolev k R3 | b < χ.band v j} ∈ 𝓝 g :=
    (χ.continuous_band ho j).tendsto g (lt_mem_nhds hbj)
  obtain ⟨r, hr, detect⟩ := Metric.nhds_basis_closedBall.mem_iff.mp high
  refine ⟨min r (min (ν * a) (b / A)), by positivity, ?_⟩
  intro f hlow
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' hA] at hlow
  obtain ⟨life, bd⟩ := bands k hk ν 1 hν zero_lt_one f (by rw [one_mul]; exact hlow.2.1)
  refine ⟨life, fun t ht => (min_le_left ..).trans_lt ?_⟩
  apply lt_of_not_ge
  intro hn
  exact ((bd t ht j).trans_lt hlow.2.2).asymm (detect hn)

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
