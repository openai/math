module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.WF

/-!
# Echo patch coordinates

See ADS qecho, especially the box scales, frequencies, and wall convention.
At each doubled-cylinder point, a chart taking a unit tile to the
adjacency class (for a longitudinal strip width `L` and exponent `p`):

* core (near poles): Cartesian;
* rim (adjacent to wall): wall-adapted;
* elsewhere: polar null.

Also the frequency readout in these coordinates. In the rim, we test
tangentially slice by slice, ignoring normal frequency.

We don't need a smooth choice of chart as we vary over the whole cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Rays

namespace Box

variable [Zoom]

/-- Box coordinates. Position or frequency. -/
abbrev Patch := K × Vec

/-! ### Auxiliary coordinates -/

/-- Construct from spatial Cartesian coordinates, on given side of wall. -/
def fromXYZ (side : K) (y : Vec) : KS3 :=
  let z := K.sqrt (1 - y ⬝ᵥ y)
  KSph.toSph (packQ y (if side < 0 then -z else z))

/-- Move the angular variable. To first order: rotate by `w`. -/
def moveN (a w : Vec) : KS2 :=
  KSph.toSph (a + cross3 w a)

/-- Recover angular displacement perpendicular component, from direction
vectors. -/
def diffN (a b : Vec) : Vec :=
  (a ⬝ᵥ b)⁻¹ • cross3 a b

/-- Assemble from null coordinates (+ then -) and angular variable. -/
def fromCo (u v : K) (a : KS2) : KESU :=
  ((u + v) / 2, KS3.polar ((v - u) / 2) a)

variable (L : K → K) (p : ℝ) (x : KESU)

/-- Box span. -/
def spanAt (t : K) : K := mon p * L t

def cartMap (u : Patch) : KESU :=
  (x.1 + spanAt L p x.1 * u.1,
    fromXYZ (KESU.z x) (KS3.xyz x.2 + spanAt L p x.1 • u.2))

def cartIn (y : KESU) : Patch :=
  ((y.1 - x.1) / spanAt L p x.1,
    (spanAt L p x.1)⁻¹ • (KS3.xyz y.2 - KS3.xyz x.2))

def polarMap (u : Patch) : KESU :=
  fromCo
    (co x .plus + spanAt L p (co x .plus) * u.1)
    (co x .minus + spanAt L p (co x .minus) * (n x ⬝ᵥ u.2))
    (moveN (n x) (mon p • u.2))

def polarIn (y : KESU) : Patch :=
  let a σ := (co y σ - co x σ) / spanAt L p (co x σ)
  (a .plus, a .minus • n x + (mon p)⁻¹ • diffN (n x) (n y))

def rimMap (u : Patch) : KESU :=
  (x.1 + spanAt L p (mid x) * (n x ⬝ᵥ u.2),
    KS3.polar (χ x + spanAt L p (mid x) * u.1) (moveN (n x) (mon p • u.2)))

def rimIn (y : KESU) : Patch :=
  ((χ y - χ x) / spanAt L p (mid x),
    ((y.1 - x.1) / spanAt L p (mid x)) • n x + (mon p)⁻¹ • diffN (n x) (n y))

open Classical

/-- The patch at `x`, parametrized by `tile Patch`. -/
def chart : Patch → KESU :=
  if Core L x then cartMap L p x
  else if Rim L p x then rimMap L p x
  else polarMap L p x

/-- Coordinates at `x`. -/
def inChart : KESU → Patch :=
  if Core L x then cartIn L p x
  else if Rim L p x then rimIn L p x
  else polarIn L p x

/-- Tangential slice (when in rim). -/
def edge (v : Vec) : KESU := chart L p x (0, v)

/-! ### Frequencies -/

/-- Forget rim normal frequency. -/
def mute (η : Patch) : Patch :=
  if Rim L p x then (0, η.2) else η

/-- Convert view to patch frequency (ignoring rim normal frequency). -/
def readout (v : View) : Patch :=
  mon p •
    if Core L x then
      (-v.1.1, imQ v.1.2 - (reQ v.1.2 / KESU.z x) • KS3.xyz x.2)
    else if Rim L p x then
      (0, v.2.2 - v.1.1 • n x)
    else
      (-v.2.1 .plus, v.2.2 - (v.2.1 .minus) • n x)

/-- Convert tangent covector to patch frequency (including rim normal
frequency), i.e., pull back by `chart` at zero. -/
def pull (ξ : Cov) : Patch :=
  let η := readout L p x (view L p x ξ)
  if Rim L p x then (spanAt L p (mid x) * R x ξ, η.2) else η

/-- Convert patch frequency to view (ignoring rim normal frequency). -/
def dual (η : Patch) : View :=
  let a := η.2 ⬝ᵥ n x
  (mon p)⁻¹ •
    if Core L x then
      ((-η.1, packQ η.2 0 - (η.2 ⬝ᵥ KS3.xyz x.2) • x.2.1), 0, 0)
    else if Rim L p x then
      ((-a, 0), 0, η.2 - a • n x)
    else
      (0, (fun | .plus => -η.1 | .minus => -a), η.2 - a • n x)

/-- Patch frequency seen in `f`. Tangential only for rim. -/
def Saw (f : KESU → KC) (η : Patch) : Prop :=
  if Rim L p x then η.1 = 0 ∧ WF (fun v => f (edge L p x v)) η.2
  else WF (fun u => f (chart L p x u)) η

variable {L p x} {f g : KESU → KC} {η : Patch}

theorem saw_rim (hx : Rim L p x) :
    Saw L p x f η ↔ η.1 = 0 ∧ WF (fun v => f (edge L p x v)) η.2 := by
  rw [Saw, ite_eq_left hx]

theorem saw_not_rim (hx : ¬ Rim L p x) :
    Saw L p x f η ↔ WF (fun u => f (chart L p x u)) η := by
  rw [Saw, ite_eq_right hx]

theorem Saw.mute_eq (h : Saw L p x f η) : mute L p x η = η := by
  by_cases hx : Rim L p x
  · rw [mute, ite_eq_left hx, ← ((saw_rim hx).mp h).1]
  rw [mute, ite_eq_right hx]

theorem not_saw_zero : ¬ Saw L p x (fun _ => 0) η := by
  by_cases hx : Rim L p x
  · rw [saw_rim hx]
    exact fun h => not_wf_zero h.2
  rw [saw_not_rim hx]
  exact not_wf_zero

theorem Saw.of_add (h : Saw L p x (fun y => f y + g y) η) :
    Saw L p x f η ∨ Saw L p x g η := by
  by_cases hx : Rim L p x
  · simp only [saw_rim hx] at *
    exact h.2.of_add.imp (And.intro h.1) (And.intro h.1)
  simp only [saw_not_rim hx] at *
  exact h.of_add

theorem Saw.of_neg (h : Saw L p x (fun y => -f y) η) : Saw L p x f η := by
  by_cases hx : Rim L p x
  · simp only [saw_rim hx] at *
    exact ⟨h.1, h.2.of_neg⟩
  simp only [saw_not_rim hx] at *
  exact h.of_neg

theorem Saw.of_const_mul {z : KC} (h : Saw L p x (fun y => z * f y) η) : Saw L p x f η := by
  by_cases hx : Rim L p x
  · simp only [saw_rim hx] at *
    exact ⟨h.1, h.2.of_const_mul⟩
  simp only [saw_not_rim hx] at *
  exact h.of_const_mul

end Box

open Wave Box

variable [Request] [Design] [Block] {s : Strip} {k : ℝ}

theorem Strip.OK.width (h : s.OK k) : Width s.L where
  pos := h.pos
  price t := by
    apply ((Price.mon (3 * Jj)).mono (by unfold Jj; positivity)).of_abs_le
    rw [abs_of_pos (h.pos t), abs_of_pos (mon_pos _)]
    exact h.bound t
  lip t u := by
    have hl := h.lip t u
    by_cases hs : K.sin (t - u) = 0
    · rw [hs, abs_zero, mul_zero] at hl
      refine ⟨0, .zero, ?_⟩
      rw [zero_mul]
      exact abs_eq_zero.mp (hl.antisymm (abs_nonneg _))
    refine ⟨_ / K.sin (t - u), (Price.ofNat 2).of_abs_le ?_, (div_mul_cancel₀ _ hs).symm⟩
    rw [abs_div, abs_of_pos (show (0:K) < 2 from zero_lt_two)]
    exact (div_le_iff₀ (abs_pos.mpr hs)).mpr hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
