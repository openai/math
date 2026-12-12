module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lipschitz
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InterpolationError

/-!
# A low-edge energy estimate meets DiskErrorBound

For Zilber–Pink §L7 (instead of the alternating-sign frame, use
holomorphic frames and the `X` price with a monotone path of nodes
along the low edge of the box). Modified/adapted from PeriodBounds.Vector.Hush
and related files.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability.LowEnergy

open OAI.NumberTheory.Transcendence PeriodBounds OAI.NumberTheory.Transcendence.Schanuel
open Vec SurfaceEnergy CAT MeasureTheory Metric Filter
open scoped Topology ENNReal Matrix.Norms.Frobenius

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι ℂ

/-- Left derivative of the frame. -/
def omega (g : ℂ → F) (z : ℂ) : F := (g z)⁻¹ * deriv g z

structure Frame (g : ℂ → F) (p : ι → ℤ) (L : ℝ) : Prop where
  hol {z} : ‖z‖ ≤ 1 → AnalyticAt ℂ g z
  det {z} : ‖z‖ ≤ 1 → (g z).det ≠ 0
  horiz {z} : ‖z‖ ≤ 1 → ∀ i j : ι, p i < p j - 1 → omega g z i j = 0
  norm {z} : ‖z‖ ≤ 1 → ‖omega g z‖ ≤ L

structure LowEnergyBounds (f : ι → ComplexState A t Unit) (p : ι → ℤ) (r b B : ℝ) : Prop where
  rate : 0 ≤ r
  bill : 0 ≤ B
  maxwell (i) : (f i).Maxwell
  orbit : OrbitBound (StateSpace.cfamily f) B
  price (i j : ι) : p j - 1 ≤ p i → Vec.gauge.X (f i) (f j) ≤ r
  dial (i : ι) : DilationSpeedBound (f i) b

def shot (f : ι → ComplexState A t Unit) (g : ℂ → F) (z : ℂ) : ComplexState A t ι :=
  (StateSpace.cfamily f).wire (g z)

variable {g : ℂ → Matrix ι ι ℂ} {f : ι → ComplexState A t Unit} {p : ι → ℤ} {L r b B : ℝ}

omit [Digit] in
lemma Frame.nonneg (h : Frame g p L) : 0 ≤ L :=
  le_trans (norm_nonneg _) (h.norm (z := 0) (by simp))

omit [Digit] in
lemma Frame.left_eq (h : Frame g p L) {z : ℂ} (hz : ‖z‖ ≤ 1) (v : ℂ) :
    left g z v = v • omega g z := by
  have d := ((h.hol hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [left, d, omega]
  exact Algebra.mul_smul_comm v ((g z)⁻¹) (deriv g z)

omit [Digit] in
lemma frob_le {x y : F} (h : ∀ i j, ‖x i j‖ ≤ ‖y i j‖) :
    ‖x‖ ≤ ‖y‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  gcongr with i j
  exact h i j

lemma Frame.charge (h : Frame g p L) (m : LowEnergyBounds f p r b B)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {cost : ℝ}
    (q : FrameCostBounds Vec.gauge f (left g z 1) (left g z Complex.I) cost) :
    cost ≤ tag ι * (r * L^2 + b^2 * (L^2 + L^2)) := by
  let K := Matrix.diagonal (omega g z).diag
  let D := omega g z - K
  have hK i j (hne : i ≠ j) : K i j = 0 := by simp [K, hne]
  have hD i : D i i = 0 := by simp [D, K]

  have hd : omega g z = D + K := (sub_add_cancel _ _).symm
  refine le_trans (q.hol D K (Complex.I • K)
    (by rw [h.left_eq hz, one_smul]; exact hd)
    (by rw [h.left_eq hz, ← smul_add, ← hd])
    hD hK (fun i j hne => by simp [hK i j hne])
    r (fun i j hn => m.price i j ?_) b m.dial) ?_
  · by_contra! hlt
    apply hn
    have hne : i ≠ j := by rintro rfl; omega
    simp [D, h.horiz hz i j hlt, hK i j hne]
  · have nd : ‖D‖ ≤ L := by
      refine le_trans (frob_le ?_) (h.norm hz)
      intro i j
      by_cases e : i = j
      · simp [e, hD]
      · simp [D, hK i j e]
    have nk : ‖K‖ ≤ L := by
      refine le_trans (frob_le ?_) (h.norm hz)
      intro i j
      by_cases e : i = j <;> simp [K,e]
    rw [norm_smul, Complex.norm_I, one_mul]
    have : 0 ≤ tag ι := by unfold tag; positivity
    have := m.rate
    gcongr

variable [A.FlagInterpolation] [A.Fold] [A.Spry] [Density]

lemma Frame.lip (h : Frame g p L) (m : LowEnergyBounds f p r b B) {z w : ℂ}
    (hz : z ∈ closedBall 0 1) (hw : w ∈ closedBall 0 1) :
    dist (shot f g z) (shot f g w) ≤ (B * L) * dist z w := by
  refine SurfaceMetric.dist_le_of_pitch (convex_closedBall (0 : ℂ) 1) ?_ hz hw
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  refine Density.atA.rate m.orbit
    ((h.hol hx).restrictScalars.contDiffAt)
    (h.det hx) (Eventually.of_forall (fun _ => rfl)) L ?_
  intro v
  rw [h.left_eq hx, norm_smul, mul_comm L]
  gcongr
  exact h.norm hx

variable [Meter]

/-- Energy estimate for the low-edge pad. -/
lemma Frame.energy (h : Frame g p L) (m : LowEnergyBounds f p r b B)
    {T : Form (ComplexState A t ι)} (ht : Appraisal T) :
    (∫ z in ball 0 1, T.cost (shot f g) z) ≤
      Real.pi * tag ι * (r + 2*b^2) * L^2 := by
  by_cases ig : IntegrableOn (T.cost (shot f g)) (ball 0 1)
  swap
  · rw [integral_undef ig]
    have := m.rate
    unfold tag
    positivity
  have inc : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 :=
    fun _ hz => le_of_lt (by simpa [mem_ball] using hz)

  obtain ⟨-,v⟩ := Density.atA.quotes Meter.canonical f m.maxwell ⟨_, m.orbit⟩ T ht
    isOpen_ball (g := g)
    (fun z hz => (h.hol (inc z hz)).restrictScalars.contDiffAt.contDiffWithinAt)
    (fun z hz => h.det (inc z hz)) (y := shot f g) (fun _ _ => rfl)
  refine le_trans (b := ∫ _z in ball (0 : ℂ) 1, tag ι * (r * L^2 + b^2 * (L^2 + L^2))) ?_ ?_
  · refine integral_mono_ae ig (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
    filter_upwards [v, ae_restrict_mem measurableSet_ball] with z q hz
    exact h.charge m (inc z hz) q
  · simp [Measure.real,Complex.volume_ball]
    exact le_of_eq (by ring)

def FillBound (C : ℝ) : Prop :=
  ∀ {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold] [A.Spry]
    {i : Type} [Fintype i] [DecidableEq i]
    {g : ℂ → Matrix i i ℂ} {p : i → ℤ} {L r b a : ℝ} {f : i → ComplexState A t Unit},
  Real.log 4 < a → Frame g p L → LowEnergyBounds f p r b (Real.exp a) →
  ∃ u : C(Circle, ComplexState A t i), (∀ z : Circle, shot f g z = u z) ∧
  ∀ z : ℂ, ‖z‖ ≤ 1/2 →
    dist (shot f g z) (CAT.fill u z) ≤
      C * (1 + (Real.log 2 + a) * Real.pi * tag i * (r + 2*b^2)) * L

theorem splash [StateCosts] [DiskErrorBound.{0,1}] : ∃ n : ℕ, FillBound n := by
  obtain ⟨C, hC, h⟩ := DiskErrorBound.bound.{0,1}
  obtain ⟨Ca, hCa, splash⟩ := h (1/2) (by constructor <;> norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (Ca + C)
  refine ⟨n, ?_⟩
  intro A t _ _ _ i _ _ g p L r b a f ha h m

  have hL := h.nonneg
  have lip : LipschitzOnWith ⟨Real.exp a * L, by positivity⟩ (shot f g) (closedBall 0 1) :=
    .of_dist_le_mul (fun _ hz _ hw => h.lip m hz hw)
  let u : C(Circle, ComplexState A t i) :=
    ⟨_, lip.continuousOn.comp_continuous continuous_subtype_val
      (fun z => by simp)⟩
  refine ⟨u, fun _ => rfl, fun z hz => ?_⟩
  obtain ⟨T, ht⟩ : ∃ T : Form (ComplexState A t i), Appraisal T :=
    ⟨_, Meter.formulas.canonical _⟩
  have hp : DiskData T 1 (shot f g) u (Real.exp a * L) :=
    ⟨ht.valid, one_pos, fun hz hw => by rw [div_one]; exact h.lip m hz hw, fun _ => rfl⟩
  have : PureSpace (ComplexState A t i) := StateCosts.pure_pad ..
  have v := splash hp (Real.exp (-a))
    (by
      refine ⟨by positivity, ?_⟩
      refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr (neg_lt_neg ha)) ?_
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<4)]
      norm_num)
    z (by simpa using hz)
  rw [div_one, show Ca * (Real.exp a * L) * Real.exp (-a) = Ca * L by
        rw [Real.exp_neg]; field_simp,
      Real.log_div (by norm_num) (by positivity), Real.log_exp, sub_neg_eq_add,
      rescaledCost, one_pow, div_one] at v

  have : 0 ≤ a := le_trans (Real.log_nonneg (by norm_num)) ha.le
  have : 0 ≤ Real.log 2 + a := add_nonneg (Real.log_nonneg (by norm_num)) this
  let Y := (Real.log 2 + a) * Real.pi * tag i * (r + 2*b^2)
  have : 0 ≤ Y := by
    have := m.rate
    unfold Y tag
    positivity
  calc
    _ ≤ _ := v
    _ ≤ Ca * ((1 + Y) * L) + C * ((1 + Y) * L) := by
      gcongr
      · nlinarith
      · apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left (h.energy m ht) ‹_›) ?_⟩
        rw [mul_pow]
        refine le_trans (b := Y * L^2) (le_of_eq (by unfold Y; ring))
          (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    _ = (Ca + C) * (1 + Y) * L := by ring
    _ ≤ n * (1 + Y) * L := by gcongr

end OAI.AlgebraicGeometry.ZilberPink.Availability.LowEnergy
