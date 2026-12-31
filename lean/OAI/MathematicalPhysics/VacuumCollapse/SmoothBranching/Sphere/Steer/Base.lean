module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Steering a sphere: metric readings

Interface definitions (SB Xb3, Ab). We work directly with metric
coefficients at the horizon. The same linear readings are used
at both ends, though for different purposes. At I we will solve
for exact marks, while at E we approximate a design.

The E scaling uses `μ = l²`. The prescribed metric readings below are
exactly the three coefficients entering the limiting stationary metric
in the scaled neck, apart from the spherical coefficients themselves.

See the steering theorem for the existence assertion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Primary setting, secondary settings, amplitude parameter. -/
abbrev GPar (Ω : Type) := ℝ × Ω × ℝ
abbrev Par := GPar (V 4)

/--
Range of secondary settings:
* `w 0` generator split at source (I);
* `w 1` nonaffinity shift at sink relative to source (I);
* `w 2` tuning knob (E);
* `w 3` homotopy from sphere.
-/
def box : Set (V 4) :=
  {w | |w 0| ≤ 1/2 ∧ |w 1| ≤ 1 ∧ |w 2| ≤ 1 ∧ w 3 ∈ Icc 0 1}

/-- Reading: scalar value, slope, tangential vector. -/
abbrev Trip := ℝ × ℝ × V 3

def scale (l : ℝ) (v : Trip) : Trip :=
  (l^4 * v.1, l^2 * v.2.1, (l^2) • v.2.2)

def project (θ v : V 3) : V 3 := v - (θ ⬝ᵥ v) • θ

/--
Read in a *fixed* chart. Here:
* r is chamber radius, x is product radial coord near the end,
  with affine conversion;
* T is shrinking time (chamber time times orient), T=s+0.01x+const
  in terms of the spherical product coordinates;
* at chamber time zero, divide metric by a fixed normalization N(x),
  chosen so that the spherical metric is
  `2 q(x) ds² - 2 ds dx + dΩ²`;
* q(x0)=0, q'(x0)=k.
-/
structure Meter where
  orient : ℝ
  x0 : ℝ
  r0 : ℝ
  gain : ℝ
  N : ℝ → ℝ
  k : ℝ

namespace Meter
variable (m : Meter) (g : V 4 → Mat 4 4)

def toX (r : ℝ) : ℝ := m.x0 + m.gain * (r - m.r0)

def toR (x : ℝ) : ℝ := m.r0 + (x - m.x0) / m.gain

/-- Normalized components, still in chamber Cartesian basis. -/
def G (θ : V 3) (x : ℝ) : Mat 4 4 :=
  (m.N x)⁻¹ • g (tx 0 (m.toR x • θ))

/-- TT/2 -/
def value (θ : V 3) (x : ℝ) : ℝ :=
  m.G g θ x 0 0 / 2

/-- Tx, i.e., on ∂T and ∂x (holding T fixed). -/
def radial (θ : V 3) (x : ℝ) : ℝ :=
  m.orient * (sp (m.G g θ x 0) ⬝ᵥ θ) / m.gain

/-- TA, raising A with round. -/
def drift (θ : V 3) (x : ℝ) : V 3 :=
  (m.orient * m.toR x) • project θ (sp (m.G g θ x 0))

/-- Radial slope, with correction k times the sx component in product
coordinates (zero for perturbations in radial gauge). -/
def slope (θ : V 3) (x : ℝ) : ℝ :=
  deriv (m.value g θ) x +
    m.k * (m.radial g θ x + 0.02 * m.value g θ x)

def read (θ : V 3) : Trip :=
  (m.value g θ m.x0, m.slope g θ m.x0, m.drift g θ m.x0)

end Meter

/-- Secondary controls. Besides the two I prescriptions and the
homotopy knob one may use extra parameters for E. All vary on a
compact set (for each application we use a finite-dimensional
parameter space); conclusions will be on neighborhoods. To extend
an I tuning correction along the homotopy, evaluations at the
finished setting should also be available. -/
class Secondary (Ω : Type) [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] where
  regionSec : Set Ω
  splitD : Ω → ℝ
  shiftE : Ω → ℝ
  blend : Ω → ℝ
  finish : Ω → Ω
  compact : IsCompact regionSec
  split_lt {w} : w ∈ regionSec → |splitD w| < 1
  split_cd {k : ℕ∞ω} : ContDiff ℝ k splitD
  shift_cd {k : ℕ∞ω} : ContDiff ℝ k shiftE
  blend_cd {k : ℕ∞ω} : ContDiff ℝ k blend
  finish_cd {k : ℕ∞ω} : ContDiff ℝ k finish
  finish_mem {w} : w ∈ regionSec → finish w ∈ regionSec
  finish_split (w) : splitD (finish w) = splitD w
  finish_shift (w) : shiftE (finish w) = shiftE w
  finish_blend (w) : blend (finish w) = 1
  finish_eq {w} : blend w = 1 → finish w = w

open Secondary
abbrev rack (Ω : Type) [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] : Set Ω :=
  Secondary.regionSec

variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

/-- Desired scaled E readings over parameters and angle. -/
abbrev GDesign (Ω : Type) := ℝ × Ω × V 3 → Trip

/-- Input regularity and compatibility near rack Ω. -/
structure Spec (n : ℕ) (D : GDesign Ω) : Prop where
  smooth : ∀ a, ∀ w ∈ rack Ω, ∀ θ, rad θ = 1 → ContDiffAt ℝ n D (a,w,θ)
  data : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ z in 𝓝 (a,w), ∀ θ, rad θ = 1 →
    θ ⬝ᵥ (D (z.1, z.2, θ)).2.2 = 0 ∧
    (blend z.2 = 0 → D (z.1, z.2, θ) = (-1,0,0))

/-- Achieved coefficients (including amplitude dependence). -/
abbrev GReadout (Ω : Type) := GPar Ω × V 3 → Trip

/--
Output on E metric family (chamber g). Meets the specification at leading
order up to tolerance ε in the angular and secondary parameter jets.
-/
structure ReadingOK (n : ℕ) (meter : ℝ → Meter) (g : GPar Ω → V 4 → Mat 4 4)
    (D : GDesign Ω) (ε : ℝ → ℝ) (R : GReadout Ω) : Prop where
  smooth : ∀ a, ∀ w ∈ rack Ω, ∀ θ, rad θ = 1 → ContDiffAt ℝ n R ((a,w,0),θ)
  exact_read : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 (a,w,0), ∀ θ, rad θ = 1 →
    (meter p.1).read (g p) θ = scale p.2.2 (R (p,θ))
  error : ∀ a, ∀ w ∈ rack Ω, ∀ θ, rad θ = 1 →
    jnorm n (fun z : Ω × V 3 =>
      R ((a,z.1,0), dir z.2) - D (a,z.1,dir z.2)) (w,θ) ≤ ε a

abbrev Design := GDesign (V 4)
abbrev Readout := GReadout (V 4)

/-! ## Elementary -/

theorem dot_project {θ : V 3} (h : rad θ = 1) (v : V 3) : θ ⬝ᵥ project θ v = 0 := by
  rw [project, dotProduct_sub, dotProduct_smul, rad_eq_one.mp h, smul_eq_mul, mul_one, sub_self]

theorem box_norm {w : V 4} (hw : w ∈ box) : ‖w‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  fin_cases i
  · exact hw.1.trans (by norm_num)
  · exact hw.2.1
  · exact hw.2.2.1
  · change |w 3| ≤ 1
    rw [abs_of_nonneg hw.2.2.2.1]
    exact hw.2.2.2.2

theorem isCompact_box : IsCompact box := by
  apply (isCompact_closedBall (0 : V 4) 1).of_isClosed_subset
  · have h (i : Fin 4) (c : ℝ) : IsClosed {w : V 4 | |w i| ≤ c} :=
      isClosed_le (continuous_apply i).abs continuous_const
    have h' : IsClosed {w : V 4 | w 3 ∈ Icc 0 1} := isClosed_Icc.preimage (continuous_apply 3)
    exact (h 0 _).inter ((h 1 1).inter ((h 2 1).inter h'))
  · intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact box_norm hw

instance : Secondary (V 4) where
  regionSec := box
  splitD w := w 0
  shiftE w := w 1
  blend w := w 3
  finish w := ![w 0, w 1, w 2, 1]
  compact := isCompact_box
  split_lt hw := hw.1.trans_lt (by norm_num)
  split_cd := contDiff_apply ℝ ℝ _
  shift_cd := contDiff_apply ℝ ℝ _
  blend_cd := contDiff_apply ℝ ℝ _
  finish_cd := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 1
    · exact contDiff_apply ℝ ℝ 2
    · exact contDiff_const
  finish_mem hw :=
    ⟨hw.1, hw.2.1, hw.2.2.1, show (1:ℝ) ∈ Icc 0 1 from right_mem_Icc.mpr zero_le_one⟩
  finish_split _ := rfl
  finish_shift _ := rfl
  finish_blend _ := rfl
  finish_eq h := by
    funext i
    fin_cases i <;> first | rfl | exact h.symm

@[simp] theorem splitD_four (w : V 4) : splitD w = w 0 := rfl
@[simp] theorem shiftE_four (w : V 4) : shiftE w = w 1 := rfl
@[simp] theorem blend_four (w : V 4) : blend w = w 3 := rfl
@[simp] theorem rack_four : rack (V 4) = box := rfl

theorem Spec.of_le {n k : ℕ} {D : GDesign Ω} (h : Spec n D) (le : k ≤ n) : Spec k D :=
  ⟨fun _ _ hw _ ht => (h.smooth _ _ hw _ ht).of_le (by exact_mod_cast le), h.data⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
