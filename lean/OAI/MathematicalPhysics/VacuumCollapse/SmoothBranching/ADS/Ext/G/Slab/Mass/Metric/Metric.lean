module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Data

/-!
# Metric positivity: exterior and reduction to the artificial fill

For the AF positivity test (reflecting exterior).

On the actual Schwarzschild exterior we obtain positivity by
Kelvin comparison and a Hardy current. This current also produces a
positive boundary quadratic form, an important input to the
subsequent fill calculation. That calculation may set the input
fields to zero on the fill, leaving the gauge fields alone.

This file gives a criterion `Metric.audited` reducing the metric
bill to a flux/positivity argument for pure gauges on the fill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped TensorRing.Gen Ultra.Grow

open Mass.Frame Ultra.Frame

abbrev Ten := I3 → M3

def td (A B : Ten) : ℝ := ∑ i, mdot (A i) (B i)

theorem dotTen : Dot td := dotM.pi _

def vv (x : X3) : ℝ := x ⬝ᵥ x
def mm (A : M3) : ℝ := mdot A A
def tt (A : Ten) : ℝ := td A A

theorem vv_nonneg (x) : 0 ≤ vv x := dotX.nonneg x
theorem mm_nonneg (T) : 0 ≤ mm T := dotM.nonneg T
theorem tt_nonneg (A) : 0 ≤ tt A := dotTen.nonneg A

theorem vv_size (x : Hy X3) : (vv x ≐ ‖x‖^2) ∧ Ev (0 ≤ vv x) :=
  ⟨dotX.size x, .of_forall (vv_nonneg _)⟩
theorem mm_size (T : Hy M3) : (mm T ≐ ‖T‖^2) ∧ Ev (0 ≤ mm T) :=
  ⟨dotM.size T, .of_forall (mm_nonneg _)⟩
theorem tt_size (A : Hy Ten) : (tt A ≐ ‖A‖^2) ∧ Ev (0 ≤ tt A) :=
  ⟨dotTen.size A, .of_forall (tt_nonneg _)⟩

theorem mv_sq (T : M3) (x : X3) :
    vv (T.mulVec x) ≤ mm T * vv x := by
  have h (i : I3) : (T.mulVec x) i * (T.mulVec x) i ≤ vv (T i) * vv x := by
    have p := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i) x
    simp only [sq] at p; exact p
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (Finset.sum_mul Finset.univ _ _).symm

theorem vv_diff (x y : Hy X3) :
    vv x - vv y ≲ ‖x - y‖ * ‖x + y‖ := by
  have e (x y : X3) : vv x - vv y = (x - y) ⬝ᵥ (x + y) := by
    m_simp [vv]; tensor_ring!
  simp_rw [e]
  exact dotX.bound _ _

theorem mm_diff (x y : Hy M3) :
    mm x - mm y ≲ ‖x - y‖ * ‖x + y‖ := by
  have e (x y : M3) : mm x - mm y = mdot (x - y) (x + y) := by
    m_simp [mm]; tensor_ring!
  simp_rw [e]
  exact dotM.bound _ _

theorem tt_diff (x y : Hy Ten) :
    tt x - tt y ≲ ‖x - y‖ * ‖x + y‖ := by
  have e (x y : Ten) : tt x - tt y = td (x - y) (x + y) := by
    m_simp [tt, td]; tensor_ring!
  simp_rw [e]
  exact dotTen.bound _ _

/-! ## Density expressed in trace and tracefree parts -/

def image (b : X3 → X3) (T : X3 → M3) (x : X3) : X3 :=
  (T x).mulVec (b x)

def wave (b : X3 → X3) (T : X3 → M3) (s : X3 → ℝ) (x : X3) : X3 :=
  D s x - (2:ℝ)⁻¹ • dvg T x - (3:ℝ) • image b T x

def energy (f : X3 → ℝ) (b : X3 → X3) (T : X3 → M3) (s : X3 → ℝ) (x : X3) : ℝ :=
  f x ^ 2 * (tt (D T x) / 2 + vv (image b T x) - 3 * vv (dvg T x) / 4 -
    (dvg T x ⬝ᵥ image b T x) - vv (wave b T s x))

/-- Trace contribution from the conformal weight. -/
def drift (b Y : X3 → X3) (x : X3) : ℝ := 4 * (b x ⬝ᵥ Y x)

theorem energy_def (f : X3 → ℝ) (V : X3 → M3) :
    flatEnergy f V = ∫ x, energy f (fun y => (f y)⁻¹ • D f y)
      (fun y => tf (V y)) (fun y => tr (V y)) x := rfl

section
variable {f : X3 → ℝ} {b Y : X3 → X3} {U : Set X3} {T : X3 → M3} {s : X3 → ℝ}

theorem test_dvg (k : Test U T) : Test U (dvg T) := by
  unfold dvg; stencil [k]

theorem test_image (g : Fine U b) (k : Test U T) : Test U (image b T) := by
  unfold image Matrix.mulVec dotProduct; stencil [g, k]

theorem test_drift (g : Fine U b) (k : Test U Y) : Test U (drift b Y) := by
  unfold drift dotProduct; stencil [g, k]

theorem test_wave (g : Fine U b) (k : Test U T) (l : Test U s) :
    Test U (wave b T s) := by
  unfold wave; stencil [l, test_dvg k, test_image g k]

theorem test_energy (m : Fine U f) (g : Fine U b) (k : Test U T) (l : Test U s) :
    Test U (energy f b T s) := by
  unfold energy vv tt td mdot dotProduct
  stencil [m, k, test_image g k, test_dvg k, test_wave g k l]

theorem energy_congr {x T' s'}
    (e : T =ᶠ[𝓝 x] T') (h : s =ᶠ[𝓝 x] s') :
    energy f b T s x = energy f b T' s' x := by
  unfold energy wave dvg image
  rw [D_congr e, D_congr h, e.self_of_nhds]

theorem image_zero (x : X3) : image 0 T x = 0 := by simp [image]
theorem drift_zero : drift 0 Y = 0 := by ext; simp [drift]

end

theorem smooth_μinv : ContDiff ℝ ∞ (fun x => (μ x)⁻¹) := smooth_μ.inv fun x => (μ_pos x).ne'

section
variable (Y : X3 → X3) (T : X3 → M3) (s : X3 → ℝ)

/-- Trace on the first (uninverted) side. -/
def front (x : X3) : ℝ := s x - switchOn s x

/-- Tracefree on the second (inverted) side. -/
def rearT (x : X3) : M3 :=
  T x - T₀ Y x + T₀ (switchOn Y) x

/-- Signed lapse contribution on the second side. -/
def boost (x : X3) : ℝ := (μ x)⁻¹ * switchOn s x

/-- Trace on the second side. -/
def rear (x : X3) : ℝ :=
  s x - s₀ Y x + s₀ (switchOn Y) x + drift β (switchOn Y) x + boost s x

def sheet (x : X3) : ℝ :=
  energy 1 0 T (front s) x - energy μ β (rearT Y T) (rear Y s) x

/-- Sheet for a pure gauge. -/
def blank := sheet Y (T₀ Y) (s₀ Y)

/-- Trace `rear` reduces to this in `far`. -/
def raised (x : X3) : ℝ :=
  (1 + (μ x)⁻¹) * s x + drift β Y x

variable {x : X3}

theorem sheet_far (hx : x ∈ far) :
    sheet Y T s x = energy 1 0 T 0 x - energy μ β T (raised Y s) x := by
  have v := (switch_far Y hx).eventually_nhds
  have w := switch_far s hx
  rw [sheet]
  refine congrArg₂ (· - ·) (energy_congr .rfl ?_) (energy_congr ?_ ?_)
  · filter_upwards [w] with z hz; rw [front, hz, sub_self]; rfl
  · filter_upwards [v] with z hz; unfold rearT T₀; rw [D_congr hz, sub_add_cancel]
  · filter_upwards [v, w] with z hz hs
    unfold rear s₀ drift boost
    rw [D_congr hz, hz.self_of_nhds, hs]
    unfold raised drift; ring

theorem sheet_congr {T T' s s'} (k : T =ᶠ[𝓝 x] T') (l : s =ᶠ[𝓝 x] s') :
    sheet Y T s x = sheet Y T' s' x :=
  congrArg₂ (· - ·) (energy_congr k (l.mono (by intro z hz; unfold front switchOn; rw [hz])))
    (energy_congr (k.mono (by intro z hz; unfold rearT; rw [hz]))
      (l.mono (by intro z hz; unfold rear boost switchOn; rw [hz])))

theorem test_front {s} (k : Test Set.univ s) :
    Test Set.univ (front s) :=
  k.sub' (switch_stencil k).test

theorem test_boost {s} (k : Test Set.univ s) :
    Test shell (boost s) := by
  unfold boost; stencil [smooth_μinv, switch_test k]

end

def base (a : Frame) := sheet a.Y a.T a.s

private def side₁ (a : Frame) (x : X3) :=
  a.V x - switchOn a.s x • (1 : M3) + strainFlat 1 a.Y x

private def side₂ (a : Frame) (x : X3) :=
  a.V x + (switchOn a.s x / q x) • (1 : M3) + strainFlat q (switchOn a.Y) x

section
variable {a : Frame} (g : a.Good)

private theorem rearT_eq :
    rearT a.Y a.T = fun x => tf (a.V x) + T₀ (switchOn a.Y) x := by
  funext x; rw [rearT, Frame.T, add_sub_cancel_right]

private theorem rear_eq :
    rear a.Y a.s = fun x => tr (a.V x) + s₀ (switchOn a.Y) x +
      drift β (switchOn a.Y) x + boost a.s x := by
  funext x; rw [rear, Frame.s, add_sub_cancel_right]

private theorem D_one : D (1 : X3 → ℝ) = 0 :=
  funext fun x => (Stencil.const _ _).eval (Set.mem_univ x)

private theorem split₁ :
    (fun x => tf (side₁ a x)) = a.T ∧
    (fun x => tr (side₁ a x)) = front a.s := by
  have e (x : X3) : side₁ a x = a.V x + shear (D a.Y x) + -switchOn a.s x • (1 : M3) := by
    simp [side₁, strainFlat, shear, D_one]; abel
  constructor
  · funext x; rw [e, tf_adjust, tf_add]; rfl
  · funext x; rw [e, tr_adjust, tr_add]; rfl

include g

private theorem split₂ :
    (fun x => tf (side₂ a x)) = rearT a.Y a.T ∧
    (fun x => tr (side₂ a x)) = rear a.Y a.s := by
  have e (x : X3) : side₂ a x = a.V x + shear (D (switchOn a.Y) x) +
      drift β (switchOn a.Y) x • (1 : M3) + boost a.s x • (1 : M3) := by
    have p : switchOn a.s x / q x = boost a.s x := by
      rw [boost]
      by_cases hx : x ∈ shell
      · rw [μ_q hx, div_eq_mul_inv, mul_comm]
      · rw [(switch_test g.s).eq_zero hx, zero_div, mul_zero]
    have r : ((switchOn a.Y x ⬝ᵥ D q x) / q x) = β x ⬝ᵥ switchOn a.Y x := by
      by_cases hx : x ∈ shell
      · rw [Dq hx, ← μ_q hx, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ (μ_pos _).ne',
          dotProduct_comm]
      · rw [(switch_test g.Y).eq_zero hx]; simp
    rw [side₂, strainFlat, p, r, drift]
    unfold shear; abel
  constructor
  · rw [rearT_eq]; funext x; rw [e, tf_adjust, tf_adjust, tf_add]; rfl
  · rw [rear_eq]; funext x; rw [e, tr_adjust, tr_adjust, tr_add]; rfl

omit g in
private theorem energy_q {T s} (k : Test shell T) (l : Test shell s) (x : X3) :
    energy q (fun y => (q y)⁻¹ • D q y) T s x = energy μ β T s x := by
  unfold energy wave dvg image
  by_cases hx : x ∈ shell
  · dsimp only; rw [Dq hx, ← μ_q hx, inv_smul_smul₀ (μ_pos _).ne']
  · simp [k.eq_zero hx, k.der.eq_zero hx, l.der.eq_zero hx, vv, tt, td, mdot]

theorem cap_base : Cap (base a) a.metricValue := by
  have v := g.far_V.mono far_sub
  have k := switch_test g.Y
  have b : Fine shell β := .of smooth_β
  have r : Test shell (rearT a.Y a.T) := by
    rw [rearT_eq]
    exact (stencil_tf (.of_test v)).test.add (stencil_T₀ k).test
  have s : Test shell (rear a.Y a.s) := by
    rw [rear_eq]
    stencil [stencil_tr v, stencil_s₀ k, test_drift b k, test_boost g.s]
  have h : Test Set.univ (energy 1 0 a.T (front a.s)) :=
    test_energy (.of contDiff_const) (.of contDiff_const) g.T (test_front g.s)
  have j := test_energy (.of smooth_μ) b r s
  change Cap _ (flatEnergy 1 (side₁ a) - flatEnergy q (side₂ a))
  rw [energy_def, split₁.1, split₁.2,
    show (fun y => ((1 : X3 → ℝ) y)⁻¹ • D (1 : X3 → ℝ) y) = 0 by funext y; simp [D_one],
    energy_def, (split₂ g).1, (split₂ g).2,
    funext (energy_q r s), ←integral_sub h.integrable j.integrable]
  exact Cap.of_integrable (h.integrable.sub j.integrable)

theorem base_off {x} (hx : x ∉ far) : base a x = blank a.Y x := by
  refine sheet_congr _ ?_ ?_
  · filter_upwards [g.far_V.off hx] with z hz
    rw [Frame.T, hz, Pi.zero_apply, show tf 0 = 0 by ext; simp [tf], zero_add]
  · filter_upwards [g.far_V.off hx] with z hz
    rw [Frame.s, hz, Pi.zero_apply, show tr 0 = 0 by simp [tr], zero_add]

end

/-! ### The sheet in the far region -/

section
variable (Y : X3 → X3) (T : X3 → M3) (s : X3 → ℝ)

/-- Trace part naturally controlled in the exterior. -/
def tone (x : X3) : X3 :=
  ψ x • D s x - s x • β x +
  μ x • (D (drift β Y) x - (2:ℝ)⁻¹ • dvg T x - (3:ℝ) • image β T x)

def err (x : X3) : ℝ :=
  -vv (dvg T x) + μ x ^ 2 * (3 * vv (dvg T x) / 4 + (dvg T x ⬝ᵥ image β T x))

variable {Y s} (k : Test Set.univ Y) (l : Test Set.univ s)
include k l

theorem tone_eq {x} (hx : x ∈ shell) :
    tone Y T s x = μ x • wave β T (raised Y s) x := by
  apply usingStencil shell (raised Y s)
  · unfold raised
    stencil [l.smooth, μ_stencil.inv (fun _ _ => (μ_pos _).ne'),
      (test_drift (.of smooth_β) k).smooth]
  intro r
  rw [tone, wave, r.eval hx, ψ_eq]
  ext i
  m_simp [←inv_pow]
  tensor_ring! [mul_inv_cancel₀ (μ_pos x).ne']

theorem sheet_eq {x} (hx : x ∈ far) :
    sheet Y T s x = (1 - μ x ^ 2) / 2 * tt (D T x) -
      μ x ^ 2 * vv (image β T x) + vv (tone Y T s x) + err T x := by
  have e : wave 0 T 0 x = -((2:ℝ)⁻¹ • dvg T x) := by simp [wave, D_zero, image_zero]
  rw [sheet_far _ _ _ hx, tone_eq _ k l (far_sub hx)]
  m_simp [energy, err, e, image_zero, vv, Pi.one_apply]
  tensor_ring!

end

theorem D_drift {U b Y} (g : Fine U b) (k : Fine U Y) {x} (hx : x ∈ U) :
    D (drift b Y) x = fun i => 4 * ((D b x i ⬝ᵥ Y x) + (b x ⬝ᵥ D Y x i)) := by
  apply usingStencil U (drift b Y)
  · unfold drift dotProduct; stencil [g, k]
  intro r
  rw [r.eval hx]
  ext i; m_simp []
  tensor_ring!

section
variable {x : Hy X3} {r : Hy ℝ}

theorem image_bound (T : Hy (X3 → M3)) (x : Hy X3) :
    ‖image β T x‖ ≲ ‖T x‖ / R x := by
  unfold image
  ugrow [mulVec_bound (T x) (β x), radial x]

theorem drift_bound {Y : Hy (X3 → X3)} (k : Ev (Test Set.univ Y)) (x : Hy X3) :
    ‖D (drift β Y) x‖ ≲ ‖Y x‖ / R x ^ 2 + ‖D Y x‖ / R x := by
  have d := k.mono fun g => D_drift (.of smooth_β) g.fine (Set.mem_univ x)
  unfold dotProduct at d
  slab_bound [d, radial x, radial_D x, Ev.of_forall (R_pos x)]

theorem err_small {T : Hy (X3 → M3)} (k : ‖T x‖ ≲ r * R x) (d : ‖dvg T x‖ ≺₀ r) :
    err T x ≺₀ r ^ 2 := by
  unfold err
  ugrow [k, d, image_bound T x, vv_size (dvg T x), geom x, radial x,
    dotX.bound (dvg T x) (image β T x)]

variable {a : Hy Frame} (m : Frame.Sample a x r)
include m

theorem tone_size :
    ‖tone a.Y a.T a.s x‖ ≲ r := by
  unfold tone
  vgrow [drift_bound (m.ok.mono fun k => k.Y) x, m.Y, m.size, m.div, image_bound a.T x,
    radial x, geom x]

variable (hx : Ev (x ∈ fill))
include hx

private theorem image_change :
    ‖image β a.T x - image β (T₀ a.Y) x‖ ≺₀ r := by
  unfold image
  simp only [←Matrix.sub_mulVec]
  ugrow [mulVec_bound (a.T x - T₀ a.Y x) (β x), m.near_pure hx, geom x, radial x]

private theorem tone_change :
    ‖tone a.Y a.T a.s x - tone a.Y (T₀ a.Y) (s₀ a.Y) x‖ ≺₀ r := by
  have e (Y T s T' s' z) :
      tone Y T s z - tone Y T' s' z = ψ z • (D s z - D s' z) - (s z - s' z) • β z -
      μ z • ((2:ℝ)⁻¹ • (dvg T z - dvg T' z) + (3:ℝ) • (image β T z - image β T' z)) := by
    ext
    m_simp [tone]
    ring
  simp only [e]
  vgrow [m.near_pure hx, image_change m hx, m.div, m.div_pure hx, geom x, radial x]

omit m hx in
private theorem square_change {x y : Hy X3} (k : ‖x‖ ≲ r) (l : ‖x-y‖ ≺₀ r) :
    vv x - vv y ≺₀ r^2 := by
  vgrow! [vv_diff x y, k, l]

/-- The fill may be treated as pure gauge. -/
theorem base_change : base a x - blank a.Y x ≺₀ r^2 := by
  rcases caseEv (x ∉ far) with h|h
  · have z := (m.ok.and h).mono fun k => sub_eq_zero.mpr (base_off k.1.toGood k.2)
    ugrow [z]
  have i := square_change (by ugrow [image_bound a.T x, m.size, geom x]) (image_change m hx)
  have j := square_change (tone_size m) (tone_change m hx)
  have b : tt (D a.T x) - tt (D (T₀ a.Y) x) ≺₀ r^2 := by
    vgrow [tt_diff (D a.T x) (D (T₀ a.Y) x), m.size, m.pure_size, m.near_pure hx]
  have e : Ev (base a x - blank a.Y x =
      (1 - μ x ^ 2) / 2 * (tt (D a.T x) - tt (D (T₀ a.Y) x)) -
      μ x ^ 2 * (vv (image β a.T x) - vv (image β (T₀ a.Y) x)) +
      (vv (tone a.Y a.T a.s x) - vv (tone a.Y (T₀ a.Y) (s₀ a.Y) x)) +
      (err a.T x - err (T₀ a.Y) x)) := by
    filter_upwards [m.ok, h] with z k hz
    rw [base, blank, sheet_eq _ k.Y k.s (not_not.mp hz),
      sheet_eq _ k.Y k.s₀_test (not_not.mp hz)]
    ring
  ugrow [i, j, b, e, geom x, radial x, err_small m.size.1 m.div, err_small m.pure_size.1 (m.div_pure hx)]

end

/-! ## Tensor Hardy current

On the exterior both the gradient square coefficient and the Hardy
price to pay worsen towards the interface. The Hardy current is chosen
with a slightly varying coefficient to improve the estimate where
necessary while retaining a substantial boundary term.
-/

def outer (x : X3) : ℝ := 21 / 50 - μ x ^ 2 / 4

section
variable (T : X3 → M3)

/-- Hardy current, inner and outer formulas. -/
def hardyIn (x : X3) : X3 :=
  (2 / 5 * edge⁻¹ ^ 2 * mm (T x)) • x
def hardyOut (x : X3) : X3 :=
  (-(outer x) * mm (T x)) • β x

def hardy := split (div3 (hardyIn T)) (div3 (hardyOut T))

private theorem outer_margin {x} (hx : edge ≤ rad x) :
    2 / 5 ≤ outer x ∧
    1 / 500 ≤ (1 - μ x ^ 2) / 2 - 46 / 100 ∧
    1 / 500 ≤ outer x + μ x ^ 2 / 2 - μ x ^ 2 - outer x ^ 2 * (100 / 46) := by
  have h : μ x ^ 2 ≤ 72 / 1000 := by
    have p := (outer_μ hx).trans Q_window.2.le
    nlinarith [μ_pos x]
  unfold outer
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (μ x))]

variable {T} (k : Test Set.univ T)
include k

theorem cap_hardy : Cap (hardy T) 0 := by
  apply Cap.current
  · unfold hardyIn mm mdot; stencil [k]
  · unfold hardyOut outer mm mdot; stencil [k, smooth_β, smooth_μ]
  intro x hx
  calc
    _ = 2 / 5 * (edge⁻¹ ^ 2 * mm (T x) * vv x) := by
      m_simp [hardyIn, vv]
      tensor_ring!
    _ ≤ outer x * (edge⁻¹ ^ 2 * mm (T x) * vv x) :=
      mul_le_mul_of_nonneg_right (outer_margin hx.ge).1
        (mul_nonneg (mul_nonneg (sq_nonneg _) (mm_nonneg _)) (vv_nonneg _))
    _ = _ := by
      m_simp [vv, hardyOut, β, n, ρ_edge hx]
      tensor_ring!

end

/-- Rank-extension. -/
def fan (x : X3) (A : M3) : Ten := fun i => x i • A

theorem tt_fan (x : X3) (A : M3) : tt (fan x A) = vv x * mm A := by
  m_simp [fan, tt, td, vv, mm]
  tensor_ring!

section
variable {T : X3 → M3} (k : Test Set.univ T)
include k

theorem hardy_in {x} (hx : x ∈ fill) :
    hardy T x = 2 / 5 * edge⁻¹ ^ 2 * (3 * mm (T x) + 2 * td (D T x) (fan x (T x))) := by
  apply usingStencil Set.univ (hardyIn T)
  · unfold hardyIn mm mdot; stencil [k]
  intro s
  rw [hardy, split_in _ _ hx, div3, s.eval trivial]
  m_simp [mm, fan, td, ↓reduceIte]
  tensor_ring!

theorem hardy_out {x} (hx : x ∉ fill) :
    hardy T x = (outer x + μ x ^ 2 / 2) * (ρ x ^ 2 * mm (T x)) -
      2 * outer x * td (D T x) (fan (β x) (T x)) := by
  have z := far_sub (outer_far (le_of_not_ge hx))
  apply usingStencil shell (hardyOut T)
  · unfold hardyOut outer mm mdot; stencil [k.smooth, μ_stencil, β_stencil]
  intro s
  rw [hardy, split_out _ _ hx, div3, s.eval z]
  m_simp [mm, outer, fan, td, ↓reduceIte]
  tensor_ring! [β_sq z]

end

theorem fan_bound (x : Hy X3) (A : Hy M3) : ‖fan x A‖ ≲ ‖x‖ * ‖A‖ := by
  unfold fan; slab_bound []

theorem td_fan_diff (x : Hy X3) (A B : Hy Ten) (T U : Hy M3) :
    td A (fan x T) - td B (fan x U) ≲
      ‖x‖ * (‖A-B‖ * ‖T‖ + ‖B‖ * ‖T-U‖) := by
  have e (x A B T U) :
      td A (fan x T) - td B (fan x U) = td (A-B) (fan x T) + td B (fan x (T-U)) := by
    m_simp [td, fan]
    tensor_ring!
  simp only [e]
  ugrow [dotTen.bound (A-B) (fan x T), dotTen.bound B (fan x (T-U)),
    fan_bound x T, fan_bound x (T-U)]

theorem hardy_change {a : Hy Frame} {x : Hy X3} {r : Hy ℝ}
    (m : Frame.Sample a x r) (hx : Ev (x ∈ fill)) :
    hardy a.T x - hardy (T₀ a.Y) x ≺₀ r^2 := by
  have e : Ev (hardy a.T x - hardy (T₀ a.Y) x =
      2 / 5 * edge⁻¹ ^ 2 * (3 * (mm (a.T x) - mm (T₀ a.Y x)) +
        2 * (td (D a.T x) (fan x (a.T x)) - td (D (T₀ a.Y) x) (fan x (T₀ a.Y x))))) := by
    filter_upwards [m.ok, hx] with i k l
    rw [hardy_in k.T l, hardy_in k.T₀_test l]
    ring
  vgrow [e, mm_diff (a.T x) (T₀ a.Y x),
    td_fan_diff x (D a.T x) (D (T₀ a.Y) x) (a.T x) (T₀ a.Y x),
    m.size, m.pure_size, m.near_pure hx, fill_bound hx]

private theorem young (A B : Ten) (z : ℝ) :
    2 * z * td A B ≤ 46 / 100 * tt A + z ^ 2 * (100 / 46) * tt B := by
  rw [←sub_nonneg]
  refine ( mul_nonneg (by norm_num : (0:ℝ) ≤ 46 / 100)
    (tt_nonneg (A - (z * (100 / 46)) • B))).trans_eq ?_
  m_simp [tt, td]
  tensor_ring!

def credit (a : Frame) (x : X3) : ℝ :=
  (tt (D a.T x) + ρ x ^ 2 * mm (a.T x)) / 500 + vv (tone a.Y a.T a.s x)

theorem exterior_credit {a : Frame} (g : a.Good) {x} (hx : x ∉ fill) :
    credit a x + err a.T x ≤ base a x + hardy a.T x := by
  have r : edge ≤ rad x := le_of_not_ge hx
  have s := outer_far r
  have b : vv (β x) = ρ x ^ 2 := β_sq (far_sub s)
  have i : vv (image β a.T x) ≤ ρ x ^ 2 * mm (a.T x) := by
    rw [←b, mul_comm]
    apply mv_sq
  rw [base, sheet_eq _ g.Y g.s s, hardy_out g.T hx, credit]
  have j := young (D a.T x) (fan (β x) (a.T x)) (outer x)
  rw [tt_fan, b] at j
  obtain ⟨_, u, v⟩ := outer_margin r
  have j₁ := mul_le_mul_of_nonneg_right u (tt_nonneg (D a.T x))
  have j₂ := mul_le_mul_of_nonneg_right v (mul_nonneg (sq_nonneg (ρ x)) (mm_nonneg (a.T x)))
  have j₃ := mul_le_mul_of_nonneg_left i (sq_nonneg (μ x))
  linear_combination j + j₁ + j₂ + j₃

/-! ## Stitching to the interior

The remaining task about positivity in the fill is summarized in
`Patch`. It only concerns a pure gauge; no physical input fields
there. Here we show how that estimate implies the metric audit.
-/

/-- Criterion on fill: adjust the pure sheet plus Hardy term by a
density `f` of nonpositive integral to get positivity. -/
structure Patch (f : (X3 → X3) → X3 → ℝ) : Prop where
  cap {a : Frame} : a.OK → Cap (fill.indicator (f a.Y)) 0
  pay {a : Hy Frame} {x : Hy X3} {r : Hy ℝ} (m : Frame.Sample a x r) (hx : Ev (x ∈ fill)) :
    Yield r (blank a.Y x + hardy (T₀ a.Y) x + f a.Y x) (ShearOut a x r)

def Outside (a : Hy Frame) (x : Hy X3) (r : Hy ℝ) : Prop :=
  (‖a.T x‖ ≺₀ r * R x) ∧ (‖D a.T x‖ ≺₀ r) ∧ (‖tone a.Y a.T a.s x‖ ≺₀ r)

structure Result (a : Hy Frame) (x : Hy X3) (r : Hy ℝ) : Prop where
  inner : Ev (x ∈ fill) → ShearOut a x r
  outer : Ev (x ∉ fill) → Outside a x r

variable {a : Hy Frame} {x : Hy X3} {r : Hy ℝ}

private theorem contra (hx : Ev (x ∈ fill)) (hy : Ev (x ∉ fill)) : False := by
  obtain ⟨_, i, j⟩ := (hx.and hy).exists
  exact j i

theorem Patch.audit {f} (p : Patch f) (g : Prepared a) :
    Audit a.metricValue (Result a) := by
  refine ⟨fun x => base a x + hardy a.T x + fill.indicator (f a.Y) x, ?_, ?_⟩
  · exact g.ok.mono fun k => ((cap_base k.toGood).plus (cap_hardy k.T)).plus (p.cap k)
  refine g.pool.mono fun (x : Hy X3) (r : Hy ℝ) (m : Frame.Sample a x r) => ?_
  rcases caseEv (x ∈ fill) with hx|hx
  · refine Yield.of_error (blank a.Y x + hardy (T₀ a.Y) x + f a.Y x)
      ((base a x - blank a.Y x) + (hardy a.T x - hardy (T₀ a.Y) x)) ?_ ?_ ?_
    · filter_upwards [hx] with i hi
      rw [Set.indicator_of_mem hi]
      exact le_of_eq (by ring)
    · ugrow [base_change m hx, hardy_change m hx]
    · have b := p.pay m hx
      exact ⟨b.lower, fun z => ⟨fun _ => b.rigid z, fun hy => (contra hx hy).elim⟩⟩
  · refine Yield.of_error (credit a x) _ ?_ (err_small m.size.1 m.div)
      (Yield.of_nonneg ?_ ?_)
    · filter_upwards [m.ok, hx] with i k h
      rw [Set.indicator_of_notMem h, add_zero]
      exact exterior_credit k.toGood h
    · unfold credit
      ugrow [tt_size (D a.T x), mm_size (a.T x), vv_size (tone a.Y a.T a.s x)]
    · intro e
      refine ⟨fun hy => (contra hy hx).elim, fun _ => ?_⟩
      unfold credit at e
      unfold Outside
      ugrow [e, tt_size (D a.T x), mm_size (a.T x), vv_size (tone a.Y a.T a.s x), geom x, radial x]

/-! ### Exterior rigidity

We now assume the little-$o$ hypothesis on the gauge fields.
Vanishing tone and tracefree part then gives a first-order condition
on `s`. Its residual `tap` is small. This controls both the
gradient and weighted zeroth norm by a final current.
-/

def tap (s : X3 → ℝ) (x : X3) : X3 :=
  ψ x • D s x - s x • β x

section
variable (m : Frame.Sample a x r) (h : Result a x r)
include m h

theorem trace_inner (hx : Ev (x ∈ fill)) :
    (a.s x ≺₀ r) ∧ (‖D a.s x‖ ≺₀ r) := by
  have z := (h.inner hx).2.2
  vgrow! [z.1, z.2.1, m.near_pure hx]

theorem tap_small (hx : Ev (x ∉ fill)) (z : Dust a x r) : ‖tap a.s x‖ ≺₀ r := by
  obtain ⟨u, _, v⟩ := h.outer hx
  unfold tone at v
  unfold tap
  vgrow! [v, m.div, image_bound a.T x, u, drift_bound (m.ok.mono fun k => k.Y) x, z.Y,
    radial x, geom x]

end

section
variable (s : X3 → ℝ)

def last (z : X3) : X3 := s z ^ 2 • β z

variable {s} (k : Test Set.univ s)
include k

theorem test_last : Test Set.univ (last s) := by unfold last; stencil [k, smooth_β]

theorem div_last (z : X3) :
    div3 (last s) z = s z ^ 2 * div3 β z + 2 * s z * (D s z ⬝ᵥ β z) := by
  apply usingStencil Set.univ (last s)
  · unfold last; stencil [k, smooth_β]
  intro l
  rw [div3, l.eval trivial]
  m_simp [div3]
  tensor_ring!

theorem div_last_shell {z} (hz : z ∈ shell) :
    div3 (last s) z =
      (2 - ψ z) / ψ z * (s z * ρ z)^2 +
      2 * s z / ψ z * (tap s z ⬝ᵥ β z) := by
  have b : div3 β z = -(ρ z ^ 2) := by
    rw [div3, β_stencil.eval hz]
    m_simp [↓reduceIte]
    tensor_ring! [β_sq hz]
  rw [div_last k, b, tap]
  m_simp []
  tensor_ring! [β_sq hz, mul_inv_cancel₀ (ψ_pos z).ne']

end

private theorem ratio_min (x : X3) : 1 / 3 ≤ (2 - ψ x) / ψ x := by
  rw [le_div_iff₀ (ψ_pos x), ψ_eq]
  linarith [μ_le x]

section
variable (m : Frame.Sample a x r) (h : Result a x r) (z : Dust a x r)

include m h z

private theorem via_trace (hx : Ev (x ∉ fill)) (u : a.s x ≺₀ r * R x) :
    (‖a.V x‖ ≺₀ r * R x) ∧ (‖D a.V x‖ ≺₀ r) := by
  have s := tap_small m h hx z
  unfold tap at s
  have d : ‖D a.s x‖ ≺₀ r := by vgrow! [s, u, radial x, geom x]
  obtain ⟨e, f, _⟩ := h.outer hx
  have p := m.ok.mono fun k => (k.recover x).1
  have q := m.ok.mono fun k => (k.recover x).2
  unfold shear at p q
  slab_bound [p, q, e, f, z.Y, u, d]

theorem last_yield :
    Yield r (div3 (last a.s) x) ((‖a.V x‖ ≺₀ r * R x) ∧ (‖D a.V x‖ ≺₀ r)) := by
  rcases caseEv (x ∈ fill) with hx | hx
  · refine ⟨⟨div3 (last a.s) x, ?_, .of_forall le_rfl⟩,
      fun _ => ⟨(m.faint hx).1, (m.faint hx).2.1⟩⟩
    ugrow [m.ok.mono (fun k => div_last k.s x), trace_inner m h hx, geom x, radial x,
      dotX.bound (D a.s x) (β x), local_size (cont (div_fine (.of smooth_β))) hx]
  · refine Yield.of_error _ _
      ((m.ok.and (out_far hx)).mono fun k => (div_last_shell k.1.s (far_sub k.2)).ge)
      ?_ (Yield.of_nonneg ?_ ?_)
    · ugrow [tap_small m h hx z, dotX.bound (tap a.s x) (β x), m.size, geom x, radial x]
    · ugrow [Ev.of_forall (ratio_min x)]
    · intro t
      exact via_trace m h z hx (by ugrow [t, Ev.of_forall (ratio_min x), radial x, geom x])

end

/-- Criterion for the metric bill. -/
theorem audited {f} (p : Patch f) (g : Prepared a) : MetricBill a := by
  refine ⟨Result a, p.audit g, fun h => ⟨h.mono (fun _ _ r => r.inner), fun z => ?_⟩⟩
  refine Audit.settle (c := 0) ?_ (by simp only [max_self]; ugrow [])
  refine ⟨div3 (last a.s), ?_, ?_⟩
  · refine g.ok.mono (fun k => ?_)
    have t := test_last k.s
    exact ⟨(test_div t).integrable, (integral_div t).le⟩
  pool_with [g.pool, h, z]
  exact fun _ _ => last_yield

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric
