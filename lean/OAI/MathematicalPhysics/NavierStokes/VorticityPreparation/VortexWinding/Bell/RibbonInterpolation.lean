module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.Marks


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Repairing Jacobians on a ribbon -/

section

open Ambient

variable {F : R3 → R3} {f : R3 → ℝ} {p : R3} {b : ℝ}

theorem row_coord (h : GevreyAt F p) {i} (he : ∀ q, F q i = q i) (v) :
    fderiv ℝ F p v i = v i := by
  apply entry_eq h
  simp_rw [he]
  exact hasDerivAt_proj ..

theorem jac_row0 (h : GevreyAt F p) (hj : ∀ q, F q 1 = q 1) (hk : ∀ q, F q 2 = q 2)
    (hd : HasDerivAt (fun t : ℝ => F (p + t • vec 1 0 0) 0) b 0) : detD F p = b := by
  rw [detD, det_cols]
  simp [ax, vol, row_coord h hj, row_coord h hk, entry_eq h hd]

theorem jac_row1 (h : GevreyAt F p) (hj : ∀ q, F q 0 = q 0) (hk : ∀ q, F q 2 = q 2)
    (hd : HasDerivAt (fun t : ℝ => F (p + t • vec 0 1 0) 1) b 0) : detD F p = b := by
  rw [detD, det_cols]
  simp [ax, vol, row_coord h hj, row_coord h hk, entry_eq h hd]

theorem jac_row2 (h : GevreyAt F p) (hj : ∀ q, F q 0 = q 0) (hk : ∀ q, F q 1 = q 1)
    (hd : HasDerivAt (fun t : ℝ => F (p + t • vec 0 0 1) 2) b 0) : detD F p = b := by
  rw [detD, det_cols]
  simp [ax, vol, row_coord h hj, row_coord h hk, entry_eq h hd]

theorem jac_add {G H : R3 → R3} (hf : GevreyAt F p) (hg : GevreyAt G p) (hh : GevreyAt H p)
    (h₀ : ∀ x, G x 0 = F x 0) (h₁ : ∀ x, G x 1 = F x 1)
    (k₀ : ∀ x, H x 0 = F x 0) (k₁ : ∀ x, H x 1 = F x 1)
    (he : ∀ x, H x 2 = F x 2 + G x 2) :
    detD H p = detD F p + detD G p := by
  have row (i v) {G : R3 → R3} (hg : GevreyAt G p) (e : ∀ x, G x i = F x i) :
      fderiv ℝ G p v i = fderiv ℝ F p v i := by
    apply entry_eq hg
    simp_rw [e]
    exact hasDerivAt_entry hf _ _
  have sum v : fderiv ℝ H p v 2 = fderiv ℝ F p v 2 + fderiv ℝ G p v 2 := by
    apply entry_eq hh
    simp_rw [he]
    exact (hasDerivAt_entry hf _ _).add (hasDerivAt_entry hg _ _)
  simp only [detD, det_cols, vol, sum, row _ _ hg h₀, row _ _ hg h₁, row _ _ hh k₀, row _ _ hh k₁]
  ring

def primitive (f : R3 → ℝ) (x : R3) :=
  ∫ t in (0 : ℝ)..x 2, f (vec (x 0) (x 1) t)

theorem vertical_near {P : R3 → Prop} (h : ∀ᶠ x in 𝓝 p, P x) (hp : p 2 = 0) :
    ∀ᶠ x in 𝓝 p, ∀ t ∈ uIcc 0 (x 2), P (vec (x 0) (x 1) t) := by
  have hc : ContinuousAt (fun q => vec (q.1 0) (q.1 1) q.2) (p, (0 : ℝ)) := by
    fun_prop
  have h₁ : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), P (vec (q.1 0) (q.1 1) q.2) :=
    hc.eventually (by simpa [← hp])
  rw [nhds_prod_eq] at h₁
  obtain ⟨U, hU, V, hV, he⟩ := mem_prod_iff.mp h₁
  obtain ⟨a, b, h₀, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hz : Tendsto (fun x : R3 => x 2) (𝓝 p) (𝓝 0) := by
    rw [← hp]; exact (show ContinuousAt (fun x : R3 => x 2) p by fun_prop)
  filter_upwards [hU, hz (isOpen_Ioo.mem_nhds h₀)] with x hx hy t ht
  exact @he (x, t) ⟨hx, hs (ordConnected_Ioo.uIcc_subset h₀ hy ht)⟩

theorem primitive_zero (hf : ∀ᶠ x in 𝓝 p, f x = 0) (hp : p 2 = 0) :
    ∀ᶠ x in 𝓝 p, primitive f x = 0 := by
  filter_upwards [vertical_near hf hp] with x hx
  unfold primitive
  rw [intervalIntegral.integral_congr (g := fun _ => 0) hx]
  simp

def rise (f : R3 → ℝ) (x : R3) := vec (x 0) (x 1) (primitive f x)

theorem jac_rise (hf : GevreyAt f p) (hp : p 2 = 0) :
    ∀ᶠ x in 𝓝 p, GevreyAt (rise f) x ∧ detD (rise f) x = f x := by
  filter_upwards [vertical_near hf.eventually hp] with x hx
  have hf' : GevreyAt (primitive f) x := by
    refine gevreyAt_integral₂ (by fun_prop) (by fun_prop) ?_
    intro t ht
    exact GevreyAt.post (by fun_prop) (hx t ht)
  have hg : GevreyAt (rise f) x := by unfold rise; fun_prop
  refine ⟨hg, jac_row2 hg (fun _ => rfl) (fun _ => rfl) ?_⟩
  let g t := f (vec (x 0) (x 1) t)
  have hc : GevreyOn g (uIcc 0 (x 2)) :=
    fun t ht => GevreyAt.post (by fun_prop) (hx t ht)
  have he := hc _ right_mem_uIcc
  have hm : StronglyMeasurableAtFilter g (𝓝 (x 2)) MeasureTheory.volume :=
    ContinuousAt.stronglyMeasurableAtFilter (s := {t | GevreyAt g t})
      (isOpen_iff_mem_nhds.mpr fun _ h => GevreyAt.eventually h)
      (fun _ h => GevreyAt.continuousAt h) _ he
  have hd := intervalIntegral.integral_hasDerivAt_right hc.continuousOn.intervalIntegrable
    hm he.continuousAt
  simpa [rise, primitive, g, Function.comp_def] using
    hd.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add (x 2)) (by simp)

/-- Volume correction relative to a sheet.
`A` has the first two output coordinates of `F` and a third coordinate
vanishing on `K`; it supplies a chart for the image of the sheet.
Only the last coordinate is changed. -/
theorem repair {K : Set R3} {A : R3 → R3} (δ : ℝ)
    (hk : IsCompact K) (hf : GevreyOn F K) (ha : Regular K univ A)
    (h₀ : ∀ x, F x 0 = A x 0) (h₁ : ∀ x, F x 1 = A x 1)
    (hz : ∀ x ∈ K, A x 2 = 0) :
    ∃ G : R3 → R3, (∀ x, G x 0 = F x 0) ∧ (∀ x, G x 1 = F x 1) ∧
      (∀ x ∈ K, Ratio G x δ) ∧ InjOn G K ∧
      ∀ x ∈ K, Ratio F x δ → G =ᶠ[𝓝 x] F := by
  obtain ⟨U, hU, hKU, hr⟩ := ha.collar hk isOpen_univ
  let L := Function.invFunOn A U
  let e x := (δ - detD F x) / detD A x
  let g := e ∘ L
  have hl {x} (hx : x ∈ U) : L (A x) = x := hr.inj.leftInvOn_invFunOn hx
  have gi {x} (hx : x ∈ K) : GevreyAt L (A x) :=
    hr.inv_gev hU _ ⟨x, hKU hx, rfl⟩
  let P := rise g ∘ A
  let G x := vec (F x 0) (F x 1) (F x 2 + P x 2)
  refine ⟨G, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x hx
    have hg : GevreyAt g (A x) := by
      refine (gi hx).post ?_
      rw [hl (hKU hx)]
      exact (gevreyAt_const.sub (GevreyAt.det (hf x hx).fderiv_right)).div
        (GevreyAt.det (ha.gev x hx).fderiv_right) (ha.det x hx).ne'
    have he : ∀ᶠ y in 𝓝 x, GevreyAt G y ∧ detD G y = δ := by
      filter_upwards [hU.eventually_mem (hKU hx), (hf x hx).eventually,
        (ha.gev x hx).continuousAt.eventually (jac_rise hg (hz x hx))] with y hy hfy hp
      have hp' : GevreyAt P y := (hr.gev _ hy).post hp.1
      have hG : GevreyAt G y := by unfold G; fun_prop
      refine ⟨hG, ?_⟩
      rw [jac_add hfy hp' hG (fun x => (h₀ x).symm) (fun x => (h₁ x).symm)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), detD_comp hp.1 (hr.gev _ hy), hp.2,
        show g (A y) = e y by simp [g, hl hy]]
      unfold e
      rw [div_mul_cancel₀ _ (show detD A y ≠ 0 from (hr.det y hy).ne')]
      ring
    exact ⟨he.self_of_nhds.1, he.mono fun _ h => h.2⟩
  · intro x hx y hy he
    apply ha.inj hx hy
    apply vec_ext
    · rw [← h₀, ← h₀]
      simpa [G] using congrArg (fun x : R3 => x 0) he
    · rw [← h₁, ← h₁]
      simpa [G] using congrArg (fun x : R3 => x 1) he
    · rw [hz x hx, hz y hy]
  · intro x hx hr
    have ht : Tendsto L (𝓝 (A x)) (𝓝 x) :=
      by simpa [ContinuousAt, hl (hKU hx)] using (gi hx).continuousAt
    have h0 : ∀ᶠ y in 𝓝 (A x), g y = 0 :=
      (ht.eventually hr.near).mono fun y hy => by simp [g, e, hy]
    filter_upwards [(ha.gev _ hx).continuousAt.eventually
      (primitive_zero h0 (hz x hx))] with y hy
    simp [G, P, rise, hy]

def drift (F : R3 → R3) (f : R3 → ℝ) (q : R3) :=
  vec (F q 0 + F q 2 * f q) (F q 1) (F q 2)

theorem drift_eq (f : R3 → ℝ) (hz : F p 2 = 0) : drift F f p = F p := by
  unfold drift
  rw [show F p 2 * f p = 0 by rw [hz, zero_mul], add_zero, vec_eta]

@[fun_prop] theorem drift_gev (h : GevreyAt F p) (hf : GevreyAt f p) :
    GevreyAt (drift F f) p := by unfold drift; fun_prop

theorem jac_drift (h : GevreyAt F p) (hf : GevreyAt f p) (hz : F p 2 = 0) :
    detD (drift F f) p = detD F p := by
  have e (v) : fderiv ℝ (drift F f) p v 0 =
      fderiv ℝ F p v 0 + fderiv ℝ F p v 2 * f p := by
    have h₁ := hasDerivAt_col hf v
    apply entry_eq (drift_gev h hf)
    simpa [drift, hz] using (hasDerivAt_entry h v 0).fun_add ((hasDerivAt_entry h v 2).fun_mul h₁)
  have e₁ (v) := entry_eq (drift_gev h hf) (i := 1) (hasDerivAt_entry h v 1)
  have e₂ (v) := entry_eq (drift_gev h hf) (i := 2) (hasDerivAt_entry h v 2)
  simp only [detD, det_cols, vol, e, e₁, e₂]
  ring

theorem regular_drift {K} (h : Regular K univ F) (hf : GevreyOn f K)
    (hz : ∀ p ∈ K, F p 2 = 0) : Regular K univ (drift F f) := by
  refine ⟨fun x hx => drift_gev (h.gev x hx) (hf x hx), ?_, ?_, mapsTo_univ ..⟩
  · intro x hx
    rw [← detD, jac_drift (h.gev x hx) (hf x hx) (hz x hx)]
    exact h.det x hx
  · intro x hx y hy e
    rw [drift_eq _ (hz x hx), drift_eq _ (hz y hy)] at e
    exact h.inj hx hy e

def Ribbon.sheet (g : Ribbon) := g.field ∩ {p | g.n p = 0}

theorem Ribbon.compact_sheet (g : Ribbon) : IsCompact g.sheet :=
  g.compact.inter_right (isClosed_eq g.continuous_n continuous_const)

theorem Ribbon.thin {g : Ribbon} {P : R3 → Prop} (h : ∀ p ∈ g.sheet, ∀ᶠ y in 𝓝 p, P y) :
    ∃ g' : Ribbon, g'.θ = g.θ ∧ g'.ε ≤ g.ε ∧ ∀ p ∈ g'.field, P p := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ g.field, |g.n p| ≤ t → P p := by
    refine g.compact.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hz : g.n x = 0
    · exact (continuous_snd.continuousAt.eventually (h x ⟨hx, hz⟩)).mono fun _ hp _ => hp
    · have hm : ∀ᶠ z in 𝓝 ((0 : ℝ), x), z.1 < |g.n z.2| :=
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (abs_pos.mpr hz)
      exact hm.mono fun _ he h => (he.not_ge h).elim
  obtain ⟨t, ht, h₀, h₁⟩ := (eventually_nhdsWithin_of_eventually_nhds he |>.and
    (Ioc_mem_nhdsGT g.pos)).exists
  let g' := {g with ε := t, pos := h₀, small := h₁.trans g.small}
  refine ⟨g', rfl, h₁, ?_⟩
  rintro p ⟨hx, hy, hz⟩
  exact ht _ ⟨hx, hy, hz.trans h₁⟩ hz

theorem Ratio.eventually (h : Ratio F p b) : ∀ᶠ x in 𝓝 p, Ratio F x b := by
  filter_upwards [h.gev.eventually, eventually_eventually_nhds.mpr h.near] with x h₁ h₂
  exact ⟨h₁, h₂⟩

structure Repair (g : Ribbon) (F G : R3 → R3) (δ : ℝ) (S : Set R3) : Prop where
  horizontal (p : R3) : G p 0 = F p 0
  gev : GevreyOn G g.field
  det : ∀ᶠ p in 𝓝ˢ g.field, (fderiv ℝ G p).det = δ
  inj : InjOn G g.field
  agree {x : R3} : x ∈ g.field → x ∈ S → G =ᶠ[𝓝 x] F

/-- Volume correct a ribbon map without disturbing the selected
already volume-correct regions. Pass to a thinner ribbon to ensure regularity. -/
theorem Ribbon.repair {g : Ribbon} {A : R3 → R3} {δ : ℝ} {S : Set R3}
    (hd : 0 < δ) (hf : GevreyOn F g.sheet) (ha : Regular g.sheet univ A)
    (h₀ : ∀ x, F x 0 = A x 0) (h₁ : ∀ x, F x 1 = A x 1)
    (hz : ∀ x ∈ g.sheet, A x 2 = 0)
    (hs : IsClosed S) (hr : ∀ x ∈ g.sheet, x ∈ S → Ratio F x δ) :
    ∃ g' : Ribbon, g'.θ = g.θ ∧ g'.ε ≤ g.ε ∧ ∃ G, Repair g' F G δ S := by
  obtain ⟨G, he, -, hd', hi, hr'⟩ := Bell.repair δ g.compact_sheet hf ha h₀ h₁ hz
  have ha' : Regular g.sheet univ G := by
    refine ⟨fun x hx => (hd' x hx).gev, ?_, hi, mapsTo_univ ..⟩
    intro x hx
    rwa [← detD, (hd' x hx).eq]
  obtain ⟨U, hU, hKU, hG⟩ := ha'.collar g.compact_sheet isOpen_univ
  have hp (p) (h : p ∈ g.sheet) :
      ∀ᶠ x in 𝓝 p, x ∈ U ∧ Ratio G x δ ∧ (x ∈ S → G =ᶠ[𝓝 x] F) := by
    refine Eventually.and (hU.eventually_mem (hKU h)) (Eventually.and (hd' _ h).eventually ?_)
    by_cases hx : p ∈ S
    · exact (hr' p h (hr p h hx)).eventuallyEq_nhds.mono fun _ e _ => e
    · exact (hs.isOpen_compl.eventually_mem hx).mono fun _ he h => (he h).elim
  obtain ⟨g', hg, hl, hh⟩ := thin hp
  exact ⟨_, hg, hl, G, he, fun x hx => (hh x hx).2.1.gev,
    eventually_nhdsSet_iff_forall.mpr (fun x hx => (hh x hx).2.1.near),
    hG.inj.mono (fun x hx => (hh x hx).1), fun hx => (hh _ hx).2.2⟩

end

/-! ## Two-bridge transverse profile and tilted coordinates -/

section

/-- Soft clip to [-1,1], identity on [-.5,.5]. -/
def clip (y : ℝ) := sat 2 (2 * y) / 2

theorem clip_bound (y) : |clip y| ≤ 1 := by
  rw [clip, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [sat_bound (c := 2) (t := 2 * y) (by norm_num)]

theorem clip_mono : Monotone clip :=
  fun _ _ h => div_le_div_of_nonneg_right (sat_mono (by norm_num) (by gcongr)) (by norm_num)

theorem clip_end {y σ : ℝ} (hs : |σ| = 1) (hy : 0.8 ≤ σ * y) : clip y = σ := by
  rw [clip, sat_end (by norm_num) hs (by linarith)]
  ring

/-- Slope of the centerline in each leaf of the ribbon. -/
def tilt (y : ℝ) := clip (2 * y)

theorem tilt_end {y σ : ℝ} (hs : |σ| = 1) (hy : 0.5 ≤ σ * y) : tilt y = σ :=
  clip_end hs (by linarith)

@[fun_prop] theorem clip_gev (y) : GevreyAt clip y := by unfold clip; fun_prop
@[fun_prop] theorem tilt_gev (y) : GevreyAt tilt y := by unfold tilt; fun_prop

def double : Ribbon where
  θ := tilt
  ε := 0.01
  gev := tilt_gev
  bound y := clip_bound _
  pos := by norm_num
  small := by norm_num

/-- Use det-one coordinates (length,y,depth); depth is zero on the middle sheet. -/
def depth (p : R3) := p 2 - tilt (p 1) * p 0
def length (p : R3) := p 0 + tilt (p 1) * depth p
def slope (p : R3) := vec (length p) (p 1) (depth p)

def unslope (p : R3) :=
  let x := p 0 - tilt (p 1) * p 2
  vec x (p 1) (p 2 + tilt (p 1) * x)

@[simp] theorem unslope_slope (p) : unslope (slope p) = p := by
  apply vec_ext <;> simp [slope, unslope, length, depth]

theorem slope_injective : Function.Injective slope :=
  Function.LeftInverse.injective unslope_slope

section
variable {p : R3}

@[fun_prop] theorem depth_gev : GevreyAt depth p := by unfold depth; fun_prop
@[fun_prop] theorem length_gev : GevreyAt length p := by unfold length; fun_prop

theorem slope_ratio (p) : Ratio slope p 1 := by
  let f (p : R3) := vec (p 0) (p 1) (depth p)
  let g (p : R3) := vec (p 0 + tilt (p 1) * p 2) (p 1) (p 2)
  have hf (p) : GevreyAt f p := by unfold f; fun_prop
  have hg (p) : GevreyAt g p := by unfold g; fun_prop
  have h : Ratio f p 1 := by
    refine ⟨hf _, Eventually.of_forall fun y => ?_⟩
    apply jac_row2 (hf y) (fun _ => rfl) (fun _ => rfl)
    simp [f, depth]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have k : Ratio g (f p) 1 := by
    refine ⟨hg _, Eventually.of_forall fun y => ?_⟩
    apply jac_row0 (hg y) (fun _ => rfl) (fun _ => rfl)
    simp [g]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  change Ratio (g ∘ f) _ _
  simpa only [one_mul] using h.post k

end

namespace Seed

/-- Shift of the transverse strip: interpolate from pure dilation to fixing bridges. -/
def strip (s : Seed) (k y : ℝ) := s.a * y + k * (1 - s.a) * clip y

variable (s : Seed) {k y σ : ℝ}

theorem a_one : s.a < 1 := s.a_small.trans_lt (by norm_num)

theorem strip_mono (hk : 0 ≤ k) : UniformRise s.a (s.strip k) :=
  UniformRise.plus s.a_pos (fun _ _ h => mul_le_mul_of_nonneg_left (clip_mono h)
    (mul_nonneg hk (sub_nonneg.mpr s.a_one.le)))

theorem strip_small (hy : |y| ≤ 2) : |s.strip 1 y| < 2 := by
  unfold strip
  apply (abs_add_le ..).trans_lt
  rw [abs_mul, one_mul, abs_mul, abs_of_pos s.a_pos, abs_of_pos (sub_pos.mpr s.a_one)]
  calc
    _ ≤ s.a * 2 + (1 - s.a) * 1 := by
      gcongr; exacts [s.a_pos.le, sub_nonneg.mpr s.a_one.le, clip_bound _]
    _ < 2 := by linarith [s.a_one]

/-- Tilt is invariant along returns: it has stopped varying in y where clip begins saturating. -/
theorem tilt_strip (y) : tilt (s.strip 1 y) = tilt y := by
  have h {x : ℝ} (hx : |x| ≤ 0.5) : s.strip 1 x = x := by
    rw [strip, clip, sat_middle (by rw [abs_mul]; norm_num; linarith)]
    ring
  rcases le_or_gt |y| 0.5 with hy | hy
  · rw [h hy]
  have hm := (s.strip_mono zero_le_one).strictMono
  rcases lt_abs.mp hy with h' | h'
  · have := hm h'; rw [h (by norm_num)] at this
    rw [tilt_end (σ := 1) abs_one (by linarith), tilt_end abs_one (by linarith)]
  · have := hm (show y < -0.5 by linarith); rw [h (x := -0.5) (by norm_num)] at this
    have e : |(-1 : ℝ)| = 1 := by norm_num
    rw [tilt_end e (by linarith), tilt_end e (by linarith)]

/-- Longitudinal rate for gap returns; chosen to balance transverse
strip derivative, keeping the smallest rate at least a. -/
def zoom (s : Seed) (y : ℝ) := s.m * s.a / deriv (s.strip 1) y

/-- Admissible winds: large enough that even the slowest cell zooms forward. -/
def Violent (s : Seed) := ∀ y, 4 ≤ s.zoom y

@[fun_prop] theorem strip_gev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k f : E → ℝ} {x : E} (hk : GevreyAt k x) (hf : GevreyAt f x) :
    GevreyAt (fun y => s.strip (k y) (f y)) x := by unfold strip; fun_prop

@[fun_prop] theorem strip_gev' (k) : GevreyAt (s.strip k) y := by unfold strip; fun_prop

theorem strip_deriv (k y) :
    deriv (s.strip k) y = s.a + k * (1 - s.a) * deriv clip y := by
  unfold strip
  simpa using (((hasDerivAt_id' y).const_mul s.a).fun_add
    ((clip_gev y).differentiableAt.hasDerivAt.const_mul (k * (1 - s.a)))).deriv

theorem strip_lower (hk : 0 ≤ k) (y) : s.a ≤ deriv (s.strip k) y :=
  (s.strip_mono hk).le (s.strip_gev' k).differentiableAt.hasDerivAt

theorem strip_pos (hk : 0 ≤ k) (y) : 0 < deriv (s.strip k) y :=
  s.a_pos.trans_le (s.strip_lower hk y)

@[fun_prop] theorem zoom_gev : GevreyAt s.zoom y := by
  have := (s.strip_gev' (y := y) 1).deriv_right
  unfold zoom
  fun_prop (disch := exact (s.strip_pos zero_le_one y).ne')

theorem zoom_upper (y) : s.zoom y ≤ s.m :=
  (div_le_iff₀ (s.strip_pos zero_le_one y)).mpr
    (mul_le_mul_of_nonneg_left (s.strip_lower zero_le_one y) s.m_pos.le)

theorem clip_flat (hs : |σ| = 1) (hy : 0.8 < σ * y) : deriv clip y = 0 := by
  have h : clip =ᶠ[𝓝 y] fun _ => σ :=
    (ContinuousAt.eventually_lt continuousAt_const (continuousAt_const.mul continuousAt_id) hy).mono
      fun _ hz => clip_end hs hz.le
  simp [h.deriv_eq]

theorem zoom_end (hs : |σ| = 1) (hy : 0.8 < σ * y) : s.zoom y = s.m := by
  unfold zoom
  rw [strip_deriv, clip_flat hs hy, mul_zero, add_zero, mul_div_cancel_right₀ _ s.a_pos.ne']

theorem violent_eventually :
    ∃ D : ℝ, ∀ s : Seed, D * s.b ≤ s.d → s.Violent := by
  have h : Continuous (deriv clip) :=
    continuous_iff_continuousAt.mpr fun y => (clip_gev y).deriv_right.continuousAt
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image h).bddAbove
  let C := max 1 M
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨4 * C, fun s hs y => ?_⟩
  have hy : deriv clip y ≤ C := by
    rcases lt_or_ge y (-1) with hl | hl
    · rw [clip_flat (σ := -1) (by norm_num) (by linarith)]; linarith
    rcases lt_or_ge 1 y with hu | hu
    · rw [clip_flat (σ := 1) (by norm_num) (by linarith)]; linarith
    exact le_trans (hM ⟨y, ⟨hl, hu⟩, rfl⟩) (le_max_right ..)
  apply (le_div_iff₀ (s.strip_pos zero_le_one y)).mpr
  calc
    _ ≤ 4 * C := by
      rw [strip_deriv, one_mul]
      nlinarith [s.a_pos, s.a_one]
    _ ≤ s.d / s.b := (le_div_iff₀ s.b_pos).mpr hs
    _ = s.m * s.a := by
      have := s.b_pos
      have := s.d_pos
      unfold a m; field_simp

end Seed

end

/-! ## Raw two-bridge embedding -/

open Ambient

/-- Crossfade coefficient on prospective image. -/
def fade (v : ℝ) := 1 - step (1.1 ^ 2) (1.5 ^ 2) (v ^ 2)

theorem fade_nonneg (v) : 0 ≤ fade v := sub_nonneg.mpr (step_le ..)

variable {v : ℝ}

theorem fade_near (h : |v| ≤ 1.1) : fade v = 1 := by
  rw [fade, step_sq_lo (by norm_num) h, sub_zero]

theorem fade_far (h : 1.5 ≤ |v|) : fade v = 0 := by
  rw [fade, step_sq_hi (by norm_num) (by norm_num) h, sub_self]

@[fun_prop] theorem fade_gev : GevreyAt fade v := by unfold fade; fun_prop

namespace Seed

def limit (s : Seed) (t y : ℝ) := sat (2 - 2 * s.a) ((s.zoom y - s.a) * t)
/-- Advances along each fiber. Zoom near returns but saturate toward seams. -/
def ferry (s : Seed) (t y : ℝ) := s.a * t + s.limit t y

def dock (s : Seed) (p : R3) := s.ferry (length p) (p 1)
def wall (s : Seed) (p : R3) := s.a * p 0 + s.limit (length p) (p 1)

/-- Chart for vertical correction: replace gapMix's last coordinate with depth. -/
def plane (s : Seed) (p : R3) := vec (s.wall p) (s.strip (fade (s.dock p)) (p 1)) (depth p)

/-- Gap interpolation before vertical determinant repair (don't need it yet to be
an embedding). -/
def gapMix (s : Seed) (p : R3) :=
  vec (s.wall p) (s.strip (fade (s.dock p)) (p 1))
    (mix (fade (s.dock p)) (s.m * p 2)
      (s.a * p 2 + tilt (p 1) * ((s.zoom (p 1) - s.a) * length p)))

variable (s : Seed) {t y σ : ℝ} {p : R3}

theorem sat_c : 1.6 ≤ 2 - 2 * s.a := by linarith [s.a_small]

theorem ferry_mono (h : s.Violent) (y) : UniformRise s.a (fun t => s.ferry t y) :=
  UniformRise.plus s.a_pos <| fun _ _ he => sat_mono s.sat_c
    (mul_le_mul_of_nonneg_left he (by linarith [h y, s.a_small]))

theorem length_close : |length p - p 0| ≤ |depth p| := by
  rw [length, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (clip_bound _)

theorem wall_small (hx : |p 0| < 1) : |s.wall p| < 2 - s.a := by
  apply (abs_add_le ..).trans_lt
  rw [abs_mul, abs_of_pos s.a_pos]
  calc
    _ < s.a * 1 + (2 - 2 * s.a) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx s.a_pos) (sat_bound s.sat_c)
    _ = 2 - s.a := by ring

theorem gapMix_seam (h : s.Violent) (hs : |σ| = 1) (ht : 0.8 ≤ σ * length p) :
    s.gapMix p = s.cuff σ p := by
  have he : s.limit (length p) (p 1) = σ * (2 - 2 * s.a) := by
    apply sat_end s.sat_c hs
    rw [mul_left_comm]
    nlinarith [s.a_small, h (p 1)]
  have hv : 1.5 ≤ |s.dock p| := by
    rw [dock, ferry, he]
    rcases sign_cases hs with rfl | rfl
    · apply le_trans _ (le_abs_self _)
      nlinarith [s.a_small, s.a_pos]
    · apply le_trans _ (neg_le_abs _)
      nlinarith [s.a_small, s.a_pos]
  simp [gapMix, wall, cuff, strip, he, fade_far hv]
  ring_nf

def cross (s : Seed) (p : R3) := vec (s.zoom (p 1) * p 0) (s.strip 1 (p 1)) (s.a * p 2)

theorem gapMix_cross (hv : |s.dock p| ≤ 1.1) (ht : |length p| ≤ 2) :
    slope (s.gapMix p) = s.cross (slope p) := by
  have ha : |s.a * length p| ≤ 0.1 := by
    rw [abs_mul, abs_of_pos s.a_pos]; nlinarith [s.a_small, s.a_pos]
  have hl : |s.limit (length p) (p 1)| < 1.3 := by
    rw [abs_lt]; unfold dock ferry at hv
    constructor <;> linarith [abs_le.mp hv, abs_le.mp ha]
  have hx : s.gapMix p 0 = s.a * p 0 + (s.zoom (p 1) - s.a) * length p := by
    simp [gapMix, wall, limit, sat_small s.sat_c hl]
  have hy : s.gapMix p 1 = s.strip 1 (p 1) := by simp [gapMix, fade_near hv]
  have hz : depth (s.gapMix p) = s.a * depth p := by
    rw [depth, hx, hy, s.tilt_strip]
    simp [gapMix, fade_near hv, depth]
    ring
  refine vec_ext ?_ hy hz
  change length (s.gapMix p) = s.zoom (p 1) * length p
  rw [length, hx, hy, s.tilt_strip, hz, length]
  ring

@[fun_prop] theorem limit_gev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t y : E → ℝ} {x : E} (ht : GevreyAt t x) (hy : GevreyAt y x) :
    GevreyAt (fun z => s.limit (t z) (y z)) x := by unfold limit; fun_prop

@[fun_prop] theorem ferry_gev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t y : E → ℝ} {x : E} (ht : GevreyAt t x) (hy : GevreyAt y x) :
    GevreyAt (fun z => s.ferry (t z) (y z)) x := by unfold ferry; fun_prop

@[fun_prop] theorem dock_gev : GevreyAt s.dock p := by unfold dock; fun_prop
@[fun_prop] theorem wall_gev : GevreyAt s.wall p := by unfold wall; fun_prop
@[fun_prop] theorem gapMix_gev : GevreyAt s.gapMix p := by unfold gapMix; fun_prop

theorem seam_near (h : s.Violent) (hx : |p 0| = 1) (hz : |depth p| ≤ 0.01) :
    s.gapMix =ᶠ[𝓝 p] s.cuff (p 0) := by
  have ht : 0.8 < p 0 * length p := by
    rcases sign_cases hx with h | h <;> rw [h] <;> linarith [abs_le.mp (length_close.trans hz)]
  filter_upwards [(continuousAt_const.mul length_gev.continuousAt).eventually (lt_mem_nhds ht)]
    with q hq
  exact s.gapMix_seam h hx hq.le

theorem cross_near (hx : |p 0| ≤ 1) (hz : |depth p| ≤ 0.01) (hw : |s.wall p| ≤ 1) :
    slope ∘ s.gapMix =ᶠ[𝓝 p] s.cross ∘ slope := by
  have hv : |s.dock p| < 1.1 := by
    have e : s.dock p = s.wall p + s.a * (length p - p 0) := by
      unfold dock ferry wall; ring
    rw [e]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul, abs_of_pos s.a_pos]
    nlinarith [s.a_pos, s.a_small, length_close.trans hz]
  have ht : |length p| < 2 := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp hx, abs_le.mp (length_close.trans hz)]
  filter_upwards [s.dock_gev.continuousAt.abs.eventually (gt_mem_nhds hv),
    length_gev.continuousAt.abs.eventually (gt_mem_nhds ht)] with q hv ht
  exact s.gapMix_cross hv.le ht.le

theorem cuff_ratio (σ p) : Ratio (s.cuff σ) p (1 / s.b ^ 2) := by
  have he : s.cuff σ = fun p => atX (2 * σ * (1 - s.a)) + axes s.a s.a s.m p := by
    funext q
    apply vec_ext <;> simp [cuff, axes]
    ring
  rw [he, ← s.mass, sq]
  exact (ratio_axes ..).add _

theorem line_add {f : ℝ → ℝ} {x} (h : GevreyAt f x) :
    HasDerivAt (fun t => f (x + t)) (deriv f x) 0 := by
  apply HasDerivAt.comp_const_add
  rw [add_zero]
  exact h.differentiableAt.hasDerivAt

theorem ferry_regular (h : s.Violent) :
    Regular univ univ (fun p => vec (s.ferry (p 0) (p 1)) (p 1) (p 2)) := by
  let f (p : R3) := vec (s.ferry (p 0) (p 1)) (p 1) (p 2)
  have hf (p) : GevreyAt f p := by unfold f; fun_prop
  refine ⟨fun p _ => hf p, ?_, ?_, mapsTo_univ ..⟩
  · intro p hp
    change 0 < detD f p
    have hd : GevreyAt (fun x => s.ferry x (p 1)) (p 0) := by fun_prop
    rw [jac_row0 (hf p) (fun _ => rfl) (fun _ => rfl) (by simpa [f] using line_add hd)]
    exact s.a_pos.trans_le ((s.ferry_mono h _).le hd.differentiableAt.hasDerivAt)
  · intro x _ y _ e
    obtain ⟨hx, hy, hz⟩ := coords_eq_of_vec_eq e
    rw [hy] at hx
    exact vec_ext ((s.ferry_mono h _).strictMono.injective hx) hy hz

def route (s : Seed) (k : ℝ → ℝ) (p : R3) :=
  vec (p 0) (s.strip (k (p 0)) (p 1)) (p 2)

@[fun_prop] theorem route_gev {k} (h : GevreyAt k (p 0)) : GevreyAt (s.route k) p := by
  unfold route; fun_prop

theorem route_jac {k} (h : GevreyAt k (p 0)) :
    detD (s.route k) p = deriv (s.strip (k (p 0))) (p 1) := by
  apply jac_row1 (s.route_gev h) (fun _ => rfl) (fun _ => rfl)
  simpa [route] using line_add (s.strip_gev' (k (p 0)) (y := p 1))

theorem route_regular : Regular univ univ (s.route fade) := by
  refine ⟨fun _ _ => s.route_gev fade_gev, ?_, ?_, mapsTo_univ ..⟩
  · intro p _
    rw [← detD, s.route_jac fade_gev]
    exact s.strip_pos (fade_nonneg _) _
  · intro x _ y _ e
    obtain ⟨hx, hy, hz⟩ := coords_eq_of_vec_eq e
    rw [hx] at hy
    exact vec_ext hx ((s.strip_mono (fade_nonneg _)).strictMono.injective hy) hz

theorem plane_regular (h : s.Violent) : Regular double.sheet univ s.plane := by
  have hs : Regular double.sheet univ slope :=
    ⟨fun _ _ => (slope_ratio _).gev,
      fun p _ => by rw [← detD, (slope_ratio p).eq]; exact one_pos,
      slope_injective.injOn, mapsTo_univ ..⟩
  let f := s.route fade ∘ ((fun p : R3 => vec (s.ferry (p 0) (p 1)) (p 1) (p 2)) ∘ slope)
  have he : s.plane = drift f (fun p => -s.a * tilt (p 1)) := by
    funext p
    refine vec_ext ?_ rfl rfl
    change s.wall p = s.dock p + depth p * _
    unfold wall dock ferry length; ring
  rw [he]
  exact regular_drift (s.route_regular.comp ((s.ferry_regular h).comp hs))
    (fun _ _ => by fun_prop) (fun _ hp => hp.2)

theorem cross_ratio (p) : Ratio s.cross p (1 / s.b ^ 2) := by
  refine ⟨by unfold cross; fun_prop, Eventually.of_forall fun q => ?_⟩
  let f (p : R3) := vec (s.zoom (p 1) * p 0) (p 1) (p 2)
  let g (p : R3) := vec (p 0) (p 1) (s.a * p 2)
  have hf (p) : GevreyAt f p := by unfold f; fun_prop
  have hg (p) : GevreyAt g p := by unfold g; fun_prop
  have hk (x : ℝ) : GevreyAt (fun _ => (1 : ℝ)) x := by fun_prop
  have h₀ : detD f q = s.zoom (q 1) := by
    apply jac_row0 (hf q) (fun _ => rfl) (fun _ => rfl)
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).const_add (q 0)).const_mul (s.zoom (q 1))
  have h₁ (p) : detD g p = s.a := by
    apply jac_row2 (hg p) (fun _ => rfl) (fun _ => rfl)
    simpa [g] using ((hasDerivAt_id' (0 : ℝ)).const_add (p 2)).const_mul s.a
  change detD (s.route (fun _ => 1) ∘ (g ∘ f)) q = _
  rw [detD_comp (s.route_gev (hk _)) ((hg _).comp (hf q)), s.route_jac (hk _),
    detD_comp (hg _) (hf q), h₁, h₀, ← s.mass]
  change deriv (s.strip 1) (q 1) * (s.a * s.zoom (q 1)) = _
  have := s.strip_pos zero_le_one (q 1)
  unfold zoom; field_simp

theorem gapMix_ratio_cross (hx : |p 0| ≤ 1) (hz : |depth p| ≤ 0.01) (hw : |s.wall p| ≤ 1) :
    Ratio s.gapMix p (1 / s.b ^ 2) := by
  have h := ((slope_ratio p).post (s.cross_ratio _)).congr (s.cross_near hx hz hw)
  refine ⟨s.gapMix_gev, ?_⟩
  filter_upwards [h.near] with q hq
  rw [detD_comp (slope_ratio _).gev s.gapMix_gev, (slope_ratio _).eq, one_mul, mul_one] at hq
  exact hq

end Seed

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
