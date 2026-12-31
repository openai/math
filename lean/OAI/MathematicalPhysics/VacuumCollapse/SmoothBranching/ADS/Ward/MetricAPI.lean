module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux

/-!
# Metric representatives

Compact metric variations on the disk, their associated curvature data
and secular coefficients. ADS qres, qecho.

* See `SecMetric` for the normalization. In particular `med2` is the **full**
  mixed derivative (no factorial division).
* The `med3` coefficient is the **periodic part**, obtained by subtracting
  `t/(2π)` times the metric representative of the secular slope.
* We record time equivariance for all the output maps; this concerns
  the periodic part and the secular slope separately.
* Our estimates have generous derivative losses. They will also be used
  to deduce analyticity after zooming in, so what matters here is that
  the loss grows at most linearly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open RSec Ext MeasureTheory
open scoped ContDiff
open scoped Matrix Matrix.Norms.Elementwise

/-- Full third derivative, including secular part. -/
def aug3 [SecMetric] (a b c : GravPair) : TDisk :=
  affine (med3 a b c) (med1 (sec3 a b c))

/-- Real wave datum given positive-frequency amplitude. -/
def apo (x : GravOsc) : GravPair := (x, star x)

def power (n : ℕ) (a : GravPair) : ℝ := spn n a.1 + spn n a.2

private theorem loss_exists (n : ℕ) : ∃ k : ℕ, (k : ℝ) = 10^30 * ((n : ℝ)+1) := by
  exact ⟨10^30 * (n+1), by rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]⟩

/-- Derivative index used in the tame estimates. Kept opaque to keep the
large numeral out of reductions; see `loss_spec` for the formula. -/
@[no_expose] def loss (n : ℕ) : ℕ := (loss_exists n).choose

theorem loss_spec (n : ℕ) : (loss n : ℝ) = 10^30 * ((n : ℝ)+1) :=
  (loss_exists n).choose_spec

/-- Relation by a time shift for free data. -/
def StepT (s : ℝ) (a b : GravPair) : Prop :=
  wallShift s a.wall = b.wall

/-- Relation by spatial inversion. The wall data are two-tensors annihilating
the radial vector; angular components. -/
def StepI (a b : GravPair) : Prop :=
  ∀ t v, a.wall (t,-v) = b.wall (t,v)

/-- Relation by an orthogonal transformation. -/
def StepO (O : Mat 3 3) (a b : GravPair) : Prop :=
  let C := O.map Complex.ofReal
  ∀ t (v w : S2), O *ᵥ v.val = w.val → Cᵀ * a.wall (t,w) * C = b.wall (t,v)

/-! ## Real diagonal coefficients -/

abbrev RDisk := FG.Disk ℝ ℝ
abbrev RWall := cyl → Mat 3 3

def affineR (u k : RDisk) : RDisk :=
  fun x => u x + (x 0 / (2 * Real.pi)) • k x

def wallR (u : RDisk) : RWall :=
  fun p => FG.wall u p.1 p.2.1

def realATF (u : RDisk) : RWall :=
  fun p => atf p.2.1 (FG.coef 3 u p.1 p.2.1)

structure RealField (h : RDisk) : Prop where
  smooth : ContDiff ℝ ∞ h
  symm (x) : (h x).IsSymm
  per : shiftT (2 * Real.pi) h = h
  radial (x) : x ∈ tube → 9/10 < Collar.radius (Collar.tail x) → FG.RadialVar h x

structure RealExact (h : RDisk) : Prop extends RealField h where
  quiet (p : cyl) : FG.Quiet h p.1 p.2.1
  tf (p : cyl) : FG.CubicTF bg h p.1 p.2.1
  fixed : wallR h = 0

section
variable [SecMetric]

def rl1 (x : GravOsc) : RDisk := ReT (med1 (apo x))

def rl2 (x : GravOsc) : RDisk := ReT (med2 (apo x) (apo x))

def rl3 (x : GravOsc) : RDisk := ReT (med3 (apo x) (apo x) (apo x))

def rl4 (x : GravOsc) : GravOsc := (sec3 (apo x) (apo x) (apo x)).1

def rtilde (x : GravOsc) : RDisk := affineR (rl3 x) (rl1 (rl4 x))

structure RealCubic (x : GravOsc) : Prop where
  exact1 : RealExact (rl1 x)
  exact2 : RealExact (rl2 x)
  exact3 : RealExact (rl3 x)
  state : Grav.State (rl4 x)
  corner : realATF (rl1 x) = Grav.wallReal x

  vac1 (p) : p ∈ tube →
    WAction.dN defZ bg (rl1 x) p = 0
  vac2 (p) : p ∈ tube →
    WAction.dN defZ bg (rl2 x) p +
      WAction.d2N defZ bg (rl1 x) (rl1 x) p = 0
  vac3 (p) : p ∈ tube →
    WAction.dN defZ bg (rtilde x) p +
      WAction.d3N defZ bg (rl1 x) (rl1 x) (rl1 x) p +
      (3 : ℝ) • WAction.d2N defZ bg (rl1 x) (rl2 x) p = 0

end

/-! ## Real drive normalization -/

structure RealDrive (Λ : RWall) : Prop where
  smooth : Cm cyl ∞ Λ
  per : wallShift (2*Real.pi) Λ = Λ
  symm (p) : (Λ p).IsSymm
  angular (p) : Λ p *ᵥ p.2.1 = 0
  tf (p) : (Λ p).trace = 0

def wallIP (h : TWall) (Λ : RWall) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ v,
    ((h (t,v))ᴴ * (Λ (t,v)).map Complex.ofReal).trace ∂area2

structure Response [SecNorm] (Λ : RWall) (u k : RDisk) (z : GravOsc) : Prop where
  good_u : RealField u
  good_k : RealExact k
  state : Grav.State z
  wall : wallR u = Λ
  vac (p) : p ∈ tube → WAction.dN defZ bg (affineR u k) p = 0
  corner : realATF k = Grav.wallReal z
  work {y} : Grav.State y →
    ip2 y z = 2 * Complex.I * qDrive * wallIP (Grav.wall y) Λ

/-! ## Interface -/

set_option genSizeOf false in
set_option genInjectivity false in
class MetricTheory [SecNorm] [SecMetric] : Prop where
  corner1 {a : GravPair} : a.State → ∀ p : cyl,
    atf p.2.1 (corner (med1 a) p) = a.wall p

  weyl1 {a : GravPair} : a.State → ∀ x ∈ tube,
    EE.Spot.linWeyl baseB (med1 a) x =
      defZ x • WCart.disk x (a.weyl (ESU.stereo.symm x))

  rotate1 {a b : GravPair} : a.State → b.State → ∀ {O : Mat 3 3}, Oᵀ * O = 1 →
    StepO O a b → rotate O (med1 a) = med1 b

  vacuum1 {a : GravPair} : a.State → ∀ x ∈ tube,
    WAction.dN defZ baseB (med1 a) x = 0

  vacuum2 {a b : GravPair} : a.State → b.State → ∀ x ∈ tube,
    WAction.dN defZ baseB (med2 a b) x +
      WAction.d2N defZ baseB (med1 a) (med1 b) x = 0

  vacuum3 {a b c : GravPair} : a.State → b.State → c.State → ∀ x ∈ tube,
    WAction.dN defZ baseB (aug3 a b c) x +
      WAction.d3N defZ baseB (med1 a) (med1 b) (med1 c) x +
      WAction.d2N defZ baseB (med2 a b) (med1 c) x +
      WAction.d2N defZ baseB (med2 a c) (med1 b) x +
      WAction.d2N defZ baseB (med2 b c) (med1 a) x = 0

  diagonal {x y} : Grav.State x → Grav.State y →
    ip2 y (sec3 (apo x) (apo x) (apo x)).1 = 12 * Complex.I * actualB x x y x

  -- med1
  exact1 {a : GravPair} : a.State →
    Exact (med1 a)
  normal1 {a : GravPair} : a.State →
    Normal (med1 a)
  odd1 {a : GravPair} : a.State →
    POdd (med1 a)
  add1 {a a' : GravPair} : a.State → a'.State →
    med1 (a + a') = med1 a + med1 a'
  smul1 (z : ℂ) {a : GravPair} : a.State →
    med1 (z • a) = z • med1 a
  flip1 {a : GravPair} : a.State →
    med1 a.flip = star (med1 a)
  time1 {s : ℝ} {a a' : GravPair} :
    a.State → a'.State →
    StepT s a a' →
    shiftT s (med1 a) = med1 a'
  invert1 {a a' : GravPair} :
    a.State → a'.State →
    StepI a a' →
    invert (med1 a) = med1 a'
  estimate1 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a : GravPair},
    a.State →
    ∀ x, jnorm k (med1 a) x ≤
      C * power (loss k) a

  -- med2
  exact2 {a b : GravPair} : a.State → b.State →
    Exact (med2 a b)
  normal2 {a b : GravPair} : a.State → b.State →
    Normal (med2 a b)
  even2 {a b : GravPair} : a.State → b.State →
    PEven (med2 a b)
  swap2 {a b : GravPair} : a.State → b.State →
    med2 a b = med2 b a
  add2 {a a' b : GravPair} : a.State → a'.State → b.State →
    med2 (a + a') b = med2 a b + med2 a' b
  smul2 (z : ℂ) {a b : GravPair} : a.State → b.State →
    med2 (z • a) b = z • med2 a b
  flip2 {a b : GravPair} : a.State → b.State →
    med2 a.flip b.flip = star (med2 a b)
  time2 {s : ℝ} {a b a' b' : GravPair} :
    a.State → b.State → a'.State → b'.State →
    StepT s a a' → StepT s b b' →
    shiftT s (med2 a b) = med2 a' b'
  invert2 {a b a' b' : GravPair} :
    a.State → b.State → a'.State → b'.State →
    StepI a a' → StepI b b' →
    invert (med2 a b) = med2 a' b'
  estimate2 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a b : GravPair},
    a.State → b.State →
    ∀ x, jnorm k (med2 a b) x ≤
      C * power (loss k) a * power (loss k) b

  -- med3
  exact3 {a b c : GravPair} : a.State → b.State → c.State →
    Exact (med3 a b c)
  normal3 {a b c : GravPair} : a.State → b.State → c.State →
    Normal (med3 a b c)
  odd3 {a b c : GravPair} : a.State → b.State → c.State →
    POdd (med3 a b c)
  swap3 {a b c : GravPair} : a.State → b.State → c.State →
    med3 a b c = med3 b a c
  cycle3 {a b c : GravPair} : a.State → b.State → c.State →
    med3 a b c = med3 b c a
  add3 {a a' b c : GravPair} : a.State → a'.State → b.State → c.State →
    med3 (a + a') b c = med3 a b c + med3 a' b c
  smul3 (z : ℂ) {a b c : GravPair} : a.State → b.State → c.State →
    med3 (z • a) b c = z • med3 a b c
  flip3 {a b c : GravPair} : a.State → b.State → c.State →
    med3 a.flip b.flip c.flip = star (med3 a b c)
  time3 {s : ℝ} {a b c a' b' c' : GravPair} :
    a.State → b.State → c.State → a'.State → b'.State → c'.State →
    StepT s a a' → StepT s b b' → StepT s c c' →
    shiftT s (med3 a b c) = med3 a' b' c'
  invert3 {a b c a' b' c' : GravPair} :
    a.State → b.State → c.State → a'.State → b'.State → c'.State →
    StepI a a' → StepI b b' → StepI c c' →
    invert (med3 a b c) = med3 a' b' c'
  estimate3 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a b c : GravPair},
    a.State → b.State → c.State →
    ∀ x, jnorm k (med3 a b c) x ≤
      C * power (loss k) a * power (loss k) b * power (loss k) c

  -- sec3
  state4 {a b c : GravPair} : a.State → b.State → c.State →
    (sec3 a b c).State
  swap4 {a b c : GravPair} : a.State → b.State → c.State →
    sec3 a b c = sec3 b a c
  cycle4 {a b c : GravPair} : a.State → b.State → c.State →
    sec3 a b c = sec3 b c a
  add4 {a a' b c : GravPair} : a.State → a'.State → b.State → c.State →
    sec3 (a + a') b c = sec3 a b c + sec3 a' b c
  smul4 (z : ℂ) {a b c : GravPair} : a.State → b.State → c.State →
    sec3 (z • a) b c = z • sec3 a b c
  flip4 {a b c : GravPair} : a.State → b.State → c.State →
    sec3 a.flip b.flip c.flip = (sec3 a b c).flip
  time4 {s : ℝ} {a b c a' b' c' : GravPair} :
    a.State → b.State → c.State → a'.State → b'.State → c'.State →
    StepT s a a' → StepT s b b' → StepT s c c' →
    StepT s (sec3 a b c) (sec3 a' b' c')
  invert4 {a b c a' b' c' : GravPair} :
    a.State → b.State → c.State → a'.State → b'.State → c'.State →
    StepI a a' → StepI b b' → StepI c c' →
    StepI (sec3 a b c) (sec3 a' b' c')
  estimate4 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a b c : GravPair},
    a.State → b.State → c.State →
    power k (sec3 a b c) ≤
      C * power (loss k) a * power (loss k) b * power (loss k) c

  real_cubic {x} : Grav.State x → RealCubic x

  wall_sft {x} : Grav.State x → ∀ t v,
    Grav.wallReal (SFT x) (t,v) = Grav.wallReal x (t,-v)

  real_drive : ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
    ∀ {Λ}, RealDrive Λ → ∃ u k z, Response Λ u k z ∧
      ∀ n p,
        jnorm n u p + jnorm n k p + spn n z ≤ C n * bSup (loss n) Λ Set.univ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
