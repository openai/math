module

public import OAI.MathematicalPhysics.NewtonianGravity.Ultra
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale.CoarseScale
public import OAI.MathematicalPhysics.NewtonianGravity.Pair.Plane

import OAI.MathematicalPhysics.NewtonianGravity.UltraJets
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge Pair Real

/-- Planar base variables (center, binding). -/
abbrev Bed := Pair

/-- Relative spin and two planar bases. -/
abbrev Window := ℝ × Bed × Bed

namespace Exp

-- Calibration scales: r in exponent notation, slightly adjusted from the text.
abbrev r : ℚ := 0.667
abbrev w : ℚ := 3 - r
abbrev L : ℚ := 1.5 * w
abbrev L' : ℚ := 3.5 * L
abbrev p : ℚ := 6 + 0.5 * w
abbrev n : ℚ := p - 2 + 2.5 * L
abbrev χ : ℚ := p / 3

end Exp

variable [World]

/--
Passage tuned at a fold. Exterior spin control is relative: physical spin
`σ * u`. The winding convention subtracts `2πk` from the wind increment.
-/
structure Cal where
  s : Gauge.Scale (Ul ℝ)
  W : Ul Window → Ul ℝ
  p : Ul Bed
  σ : Ul ℝ
  u : Ul ℝ
  i : Ul ℝ
  k : Ul ℤ

namespace Window

def eu : Ul Window := pair 1 0
def ey : Ul Window := pair 0 (pair (pair 1 0) 0)
def ei : Ul Window := pair 0 (pair (pair 0 1) 0)
def ez : Ul Window := pair 0 (pair 0 (pair 1 0))
def ej : Ul Window := pair 0 (pair 0 (pair 0 1))

end Window

namespace Cal

open Window

variable (c : Cal)

/-- Point of calibration. -/
def base : Ul Window :=
  pair c.u (pair (pair 0 c.i) 0)

/-- Physical wind increment with no full turns removed. -/
@[ultra] def wind (e : Ul ℝ) : Ul ℝ :=
  -(std (2 * π) * c.p.snd / sqrt (e * (2 * c.p.fst + e)) ^ 3)

@[ultra] def turn (m : Ul ℤ) (e : Ul ℝ) : Ul ℝ :=
  c.wind e - std (2 * π) * (std (Int.cast : ℤ → ℝ) m)

/-!
Partial derivative subscripts list the differentiations in the order applied;
i, j for initial, terminal binding.
-/

def Wy (x : Ul Window) : Ul ℝ := ud c.W x ey
def Wi (x : Ul Window) : Ul ℝ := ud c.W x ei
def Wz (x : Ul Window) : Ul ℝ := ud c.W x ez
def Wj (x : Ul Window) : Ul ℝ := ud c.W x ej

def inGrad (x : Ul Window) : Ul Bed := pair (c.Wy x) (c.Wi x)
def outGrad (x : Ul Window) : Ul Bed := pair (c.Wz x) (c.Wj x)

def Wyy (x : Ul Window) : Ul ℝ := ud c.Wy x ey
def Wyz (x : Ul Window) : Ul ℝ := ud c.Wy x ez
def Wyj (x : Ul Window) : Ul ℝ := ud c.Wy x ej
def Wzz (x : Ul Window) : Ul ℝ := ud c.Wz x ez
def Wzi (x : Ul Window) : Ul ℝ := ud c.Wz x ei
def Wyyu (x : Ul Window) : Ul ℝ := ud c.Wyy x eu
def Wyyz (x : Ul Window) : Ul ℝ := ud c.Wyy x ez
def Wyyy (x : Ul Window) : Ul ℝ := ud c.Wyy x ey
def Wyyyy (x : Ul Window) : Ul ℝ := ud c.Wyyy x ey

/-- Coarse gauge (comparisons modulo units of the exponential scale). -/
abbrev g : Gauge (Ul ℝ) := c.s.gauge

structure Valid : Prop where
  small : c.s.Small
  σ_pos : 0 < c.σ
  u : c.u - 1 ≺⟦⊥⟧ 1
  W : Good c.g ⊤ c.W c.base 1
  p1_pos : 0 < c.p.fst
  p2_pos : 0 < c.p.snd
  p1 : c.p.fst ≍⟦c.g⟧ 1
  p2 : c.p.snd ≍⟦c.g⟧ 1
  i_pos : 0 < c.i
  i : c.i ≍⟦c.g⟧ c.s 0.4
  wind : 2 * c.Wi c.base + c.turn c.k c.i = 0
  yy : c.Wyy c.base = 0
  yz : c.Wyz c.base ≍⟦c.g⟧ c.s 1
  yj : c.Wyj c.base ≍⟦c.g⟧ c.s Exp.r
  zz_pos : 0 < c.Wzz c.base
  zz : c.Wzz c.base ≍⟦c.g⟧ 1
  zi : c.Wzi c.base ≍⟦c.g⟧ 1
  yyu : c.Wyyu c.base ≍⟦c.g⟧ 1
  yyz : c.Wyyz c.base ≍⟦c.g⟧ 1
  delta : c.Wzz c.base * c.Wyyyy c.base / c.Wyyz c.base ^ 2 ≺⟦⊥⟧ 1
  sign : 0 < -c.Wyz c.base / c.Wyyz c.base * c.Wyj c.base

end Cal

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Tuning interface for §F

Output of the tuning argument of “Choosing the short and long excursions”.

Clarifications of conventions and minor changes relative to the text:

* Here only scalar action data, no physical space. The `Valid` structures are
  packages of estimates, formulated in an ultrapower.
* We refer to three scales of canonical pairs.
  1. Physical (unscaled). For a forward passage, the physical input and output
     momenta will be **minus** the first gradient of W and the second gradient,
     respectively. (`Cal.inGrad`, `Cal.outGrad` are the gradients without signs.)
  2. Dimensionless. Coordinates `(s,l)` on the short site, `(u,m)` on the long.
     Half-link gradients `Gs,Gl,Gu,Gm` are in these coordinates, action unit
     `Half.act`, subtracting constants.
  3. Raw. On the two ends of a link (short → long → short), coordinates
     `(x,f),(y,g)` centered on the alternating mode (`Tuned.A`, `Tuned.f`
     in raw units). Each end uses a gauge on the momenta; momentum convention
     here is **plus** gradient on the input side, minus gradient on the output.
     Approximate law: the gradient of the polynomial
     $D(x²+y²)/2 + Sxy − (y−x)³/3 + fy − gx + t(f²+g²)/2$.
* We don't ask that the alternating mode solve the equations exactly.
* Uniform raw gradient estimates with power-law errors over a broad range of
  scales (for both compact-return and escape arguments). No need for estimates
  on derivatives of these errors.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
open scoped Gauge Pair

/-- Pair of base points. -/
abbrev Patch := Bed × Bed

variable [World]

namespace Patch

def es : Ul Patch := pair (pair 1 0) 0
def el : Ul Patch := pair (pair 0 1) 0
def eu : Ul Patch := pair 0 (pair 1 0)
def em : Ul Patch := pair 0 (pair 0 1)

end Patch

/-- Reversal of a base point. -/
@[ultra] def flect (x : Ul Bed) : Ul Bed :=
  pair (-x.fst) x.snd

/-- Wind reference: turn number and binding bias. -/
structure Bias where
  k : Ul ℤ
  b : Ul ℝ

/-- Half-link data. -/
structure Half where
  u : Ul ℝ
  Z : Ul ℝ
  J : Ul ℝ
  act : Ul ℝ
  short : Bias
  long : Bias
  y : Ul Patch → Ul ℝ
  i : Ul Patch → Ul ℝ

namespace Half
open Patch
variable (h : Half) (c : Cal)

/-- Physical terminal base. -/
@[ultra] def base (a : Bias) (x : Ul Bed) : Ul Bed :=
  pair (h.Z * x.fst) (h.J * (a.b + x.snd))

/-- Dimensionless centered wind increment. -/
@[ultra] def wind (a : Bias) (l : Ul ℝ) : Ul ℝ :=
  h.J / h.act * (c.wind (h.J * (a.b + l)) - c.wind (h.J * a.b))

def tick (x : Ul Patch) : Ul Bed := pair (h.y x) (h.i x)

/-- Arguments of W for the reversed passage (leaving the short site). -/
def back (x : Ul Patch) : Ul Window :=
  pair h.u (pair (flect (h.tick x)) (flect (h.base h.short x.fst)))

/-- Arguments of W for the forward passage (arriving at the long site). -/
def fwd (x : Ul Patch) : Ul Window :=
  pair h.u (pair (h.tick x) (h.base h.long x.snd))

def Gs (x : Ul Patch) : Ul ℝ :=
  -h.Z / h.act * (c.Wz (h.back x) - c.Wz (h.back 0))

def Gl (x : Ul Patch) : Ul ℝ :=
  h.J / h.act * (c.Wj (h.back x) - c.Wj (h.back 0))

def Gu (x : Ul Patch) : Ul ℝ :=
  h.Z / h.act * (c.Wz (h.fwd x) - c.Wz (h.fwd 0))

def Gm (x : Ul Patch) : Ul ℝ :=
  h.J / h.act * (c.Wj (h.fwd x) - c.Wj (h.fwd 0))

/-- Half-link laws, including spin finalization and wind equations. -/
structure Valid : Prop where
  u : h.u - c.u ≼⟦c.g⟧ c.s 2
  rat : ∃ j : Ul ℚ, c.σ * h.u = std (Rat.cast : ℚ → ℝ) j
  Z : h.Z ≍⟦c.g⟧ c.s 2
  J_pos : 0 < h.J
  J : h.J ≍⟦c.g⟧ c.s Exp.w
  act_pos : 0 < h.act
  act : h.act ≍⟦c.g⟧ c.s 4
  short_pos : 0 < h.short.b
  short : h.short.b ≍⟦c.g⟧ 1
  long_pos : 0 < h.long.b
  long : h.long.b ≍⟦c.g⟧ c.s Exp.L
  y : Good c.g ⊤ h.y 0 (c.s 1)
  i : Good c.g ⊤ (fun x => h.i x - c.i) 0 (c.s 2)
  ys : ud h.y 0 es ≍⟦c.g⟧ c.s 1
  joinY {x} : un x ≺⟦c.g⟧ 1 →
    -c.Wy (h.back x) + c.Wy (h.fwd x) = 0
  joinI {x} : un x ≺⟦c.g⟧ 1 →
    c.Wi (h.back x) + c.Wi (h.fwd x) + c.turn c.k (h.i x) = 0
  windShort : 2 * c.Wj (h.back 0) + c.turn h.short.k (h.J * h.short.b) = 0
  windLong : 2 * c.Wj (h.fwd 0) + c.turn h.long.k (h.J * h.long.b) = 0
  Gs : Good c.g ⊤ (h.Gs c) 0 1
  Gl : Good c.g ⊤ (h.Gl c) 0 1
  Gu : Good c.g ⊤ (h.Gu c) 0 1
  Gm : Good c.g ⊤ (h.Gm c) 0 1
  ss : ud (h.Gs c) 0 es ≼⟦c.g⟧ c.s Exp.n
  su : ud (h.Gs c) 0 eu ≍⟦c.g⟧ c.s (Exp.n / 2)
  sm : ud (h.Gs c) 0 em ≍⟦c.g⟧ 1
  lu : ud (h.Gl c) 0 eu ≍⟦c.g⟧ c.s 1
  us : ud (h.Gu c) 0 es ≍⟦c.g⟧ c.s (Exp.n / 2)
  ms : ud (h.Gm c) 0 es ≍⟦c.g⟧ 1
  ul : ud (h.Gu c) 0 el ≍⟦c.g⟧ c.s 1
  ssu : ud (fun x => ud (h.Gs c) x es) 0 eu ≍⟦c.g⟧ 1
  uss : ud (fun x => ud (h.Gu c) x es) 0 es ≍⟦c.g⟧ 1
  suu : ud (fun x => ud (h.Gs c) x eu) 0 eu ≼⟦c.g⟧ c.s 1

end Half

/-- Raw momentum gauge, a gradient. -/
structure Shift where
  a : Ul ℝ
  b : Ul ℝ
  c : Ul ℝ
  d : Ul ℝ
  e : Ul ℝ
  h : Ul ℝ

/-- Site sign (`true`: before strong edge). -/
def signQ (q : Bool) : Ul ℝ := cond q 1 (-1)

/-- Gauge is negative under reversal, with reversal swapping the parities. -/
@[ultra] def Shift.val (g : Shift) (q : Bool) (x : Ul Bed) : Ul Bed :=
  pair (g.a + signQ q * g.b * x.fst + g.c * x.snd + g.d * x.fst^2)
    (signQ q * g.e + g.c * x.fst + signQ q * g.h * x.snd)

/-- Tuned link data. -/
structure Tuned extends Half where
  v : Ul Patch → Ul ℝ
  m : Ul Patch → Ul ℝ
  X : Ul ℝ
  Y : Ul ℝ
  E : Ul ℝ
  A : Ul ℝ
  f : Ul ℝ
  shift : Shift
  ρ : Ul ℝ

namespace Tuned

variable (t : Tuned) (c : Cal)

/-- Eliminated long station given two short sites on either side. -/
def elim (x : Ul Patch) : Ul Bed := pair (t.v x) (t.m x)

/-- Decode raw to dimensionless. -/
@[ultra] def decode (q : Bool) (x : Ul Bed) : Ul Bed :=
  pair (t.X * (x.fst + signQ q * t.A)) (t.Y * (x.snd + t.f))

@[ultra] def ends (q : Bool) (x y : Ul Bed) : Ul Patch :=
  pair (t.decode q x) (t.decode (!q) y)

/-- Input raw gradient. -/
def grad (q : Bool) (x y : Ul Bed) : Ul Bed :=
  let a := t.ends q x y
  let z := pair a.fst (t.elim a)
  pair (t.X / t.E * t.Gs c z)
    (t.Y / t.E * (t.Gl c z + t.wind c t.short z.fst.snd / 2)) +
  t.shift.val q x

variable (H h : Ul ℝ)

def D (q : Bool) : Ul ℝ := cond q (2 / t.ρ) (2 + (H / 4 - h) * t.ρ)

def S (q : Bool) : Ul ℝ := cond q (2 / t.ρ) (2 - h * t.ρ)

def wall (q : Bool) : Ul ℝ := cond q 0 1

/-- Law for raw gradients uniformly on many scales. -/
def Approx : Prop :=
  ∀ a b : Ul ℝ, t.ρ ≼⟦c.g⟧ a → a ≼⟦c.g⟧ c.s (-3.9) →
    ((a ≼⟦c.g⟧ 1 ∧ b = a) ∨ (1 ≼⟦c.g⟧ a ∧ b = a^2)) →
    ∀ (q : Bool) (x y : Ul Bed),
      x.fst ≼⟦c.g⟧ a → x.snd ≼⟦c.g⟧ b →
      y.fst ≼⟦c.g⟧ a → y.snd ≼⟦c.g⟧ b →
      let g := t.grad c q x y
      let g1 := t.D H h q * x.fst + t.S h q * y.fst + (y.fst - x.fst)^2 - y.snd
      let g2 := y.fst + wall q * x.snd
      (g.fst - g1) ≼⟦c.g⟧ c.s 0.05 * a^2 ∧
      (g.snd - g2) ≼⟦c.g⟧ c.s 0.05 * a ∧
      (g.snd - g2) ≼⟦c.g⟧ c.s 0.05 * t.ρ * b

structure Valid : Prop extends Half.Valid t.toHalf c where
  elim_zero : t.elim 0 = 0
  elim_flect {x : Ul Patch} : un x ≺⟦c.g⟧ 1 →
    t.elim (pair (flect x.snd) (flect x.fst)) = flect (t.elim x)
  long_eq {x : Ul Patch} : un x ≺⟦c.g⟧ 1 →
    let y := t.elim x
    let a := pair x.fst y
    let b := pair (flect x.snd) (flect y)
    t.Gu c a - t.Gu c b = 0 ∧
    t.Gm c a + t.Gm c b + t.wind c t.long y.snd = 0
  v : Good c.g ⊤ t.v 0 1
  m : Good c.g ⊤ t.m 0 (c.s Exp.n)
  vs : ud t.v 0 Patch.es ≼⟦c.g⟧ c.s (Exp.n / 2)
  vu : ud t.v 0 Patch.eu ≼⟦c.g⟧ c.s (Exp.n / 2)
  X : t.X ≍⟦c.g⟧ c.s (Exp.n / 2 + Exp.p)
  Y : t.Y ≍⟦c.g⟧ c.s (Exp.n + 2 * Exp.p - 1)
  E_pos : 0 < t.E
  E : t.E ≍⟦c.g⟧ c.s (2 * Exp.n + 3 * Exp.p)
  A : t.A ≼⟦c.g⟧ c.s (-Exp.χ)
  f : t.f ≼⟦c.g⟧ 1
  shift :
    t.shift.a ≼⟦c.g⟧ c.s (-1000) ∧
    t.shift.b ≼⟦c.g⟧ c.s (-1000) ∧
    t.shift.c ≼⟦c.g⟧ c.s (-1000) ∧
    t.shift.d ≼⟦c.g⟧ c.s (-1000) ∧
    t.shift.e ≼⟦c.g⟧ c.s (-1000) ∧
    t.shift.h ≼⟦c.g⟧ c.s (-1000)
  ρ_neg : t.ρ < 0
  ρ : t.ρ ≍⟦c.g⟧ c.s Exp.χ
  approx : t.Approx c H h

end Tuned

/-- Output of the scalar tuning argument. H is m+2mb+2, h is mb/2. -/
def Action.Spec : Prop :=
  ∀ [World] (c : Cal), c.Valid →
    ∀ H h : Ul ℝ, 0 < H → H ≍⟦c.g⟧ 1 → h ≼⟦c.g⟧ 1 →
    ∃ t : Tuned, t.Valid c H h

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-!
## Wind on the relative binding scale

Rescale the wind about any positive tiny binding. It gives (up to a factor)
a standard smooth kernel with small parameter. Record also the nonzero
linear coefficient.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Cal

open Ul
open scoped Gauge ContDiff Pair Real Topology

private def kernel (p : Pair) : ℝ :=
  (√((1 + p.2) * (1 + p.1 * p.2)) ^ 3)⁻¹

private theorem smooth_kernel : ContDiffAt ℝ ∞ kernel 0 := by
  unfold kernel
  fun_prop (disch := simp)

private theorem deriv_kernel (M a : ℝ) :
    deriv (fun z => M * kernel (a, z)) 0 = M * (-(3*(1+a)/2)) := by
  have d := hasDerivAt_id' (0 : ℝ)
  have h := (d.const_add 1).fun_mul ((d.const_mul a).const_add 1)
  have hs := (h.sqrt (by simp)).fun_pow 3
  refine (((hs.fun_inv (by simp)).const_mul M).congr_deriv ?_).deriv
  simp only [mul_zero, add_zero, mul_one, Real.sqrt_one, one_pow]
  ring

private theorem factor (p q e z : ℝ) (he : 0 < e) (hp : 0 < p) :
    let wind r := -(2 * π * q / √(r * (2*p + r))^3)
    wind (e*(1+z)) = wind e * kernel (e/(2*p+e), z) := by
  have h : 0 < 2*p+e := by positivity
  have heq : e*(1+z)*(2*p+e*(1+z)) =
      e*(2*p+e)*((1+z)*(1+e/(2*p+e)*z)) := by
    field_simp; ring
  dsimp only [kernel]
  rw [heq, Real.sqrt_mul (mul_pos he h).le, mul_pow, div_mul_eq_div_div,
    div_eq_mul_inv (_ / _), neg_mul]

variable [World] {c : Cal} {e : Ul ℝ}

/-- Wind as function of the relative binding displacement. -/
@[ultra] def profile (c : Cal) (e z : Ul ℝ) : Ul ℝ :=
  c.wind (e*(1+z))

structure ProfileOK (c : Cal) (e : Ul ℝ) : Prop where
  wind : c.wind e ≍⟦c.g⟧ (sqrt e ^ 3)⁻¹
  good : Good c.g ⊤ (c.profile e) 0 ((sqrt e ^ 3)⁻¹)
  d : ud (c.profile e) 0 1 ≍⟦c.g⟧ (sqrt e ^ 3)⁻¹
  d_pos : 0 < ud (c.profile e) 0 1

theorem Valid.profile (hc : c.Valid) (he : 0 < e) (he' : e ≺⟦c.g⟧ 1) :
    ProfileOK c e := by
  have hπ : 0 < std (2 * π) := by transfer; positivity
  let a := e / (2*c.p.fst + e)
  have hp : 2*c.p.fst + e ≍⟦c.g⟧ 1 := by trop [hc.p1, he']
  have ha : 0 < a ∧ a ≺⟦c.g⟧ 1 := by dsimp only [a]; trop [he, he', hp, hc.p1_pos]
  have hw : c.wind e ≍⟦c.g⟧ (sqrt e ^ 3)⁻¹ ∧ c.wind e < 0 := by
    unfold Cal.wind
    trop [hp, hc.p1_pos, he, hc.p2, hc.p2_pos, hπ]
  have eq : c.profile e = fun z => c.wind e * std kernel (pair a z) := by
    dsimp only [a]
    funext z
    transfer [he,hc.p1_pos]
    exact fun h k => factor _ _ _ _ h k
  have d : ud (c.profile e) 0 1 = c.wind e * (-(3*(1+a)/2)) := by
    rw [eq]
    transfer
    exact deriv_kernel _ _
  have hkg : Good c.g ⊤ (std kernel) (pair a 0) 1 :=
    (Good.std smooth_kernel).shift (by
      rw [show std (0 : Pair) = 0 by transfer; rfl, sub_zero]
      trop [ha])
  have hg := hkg.comp (f := fun z => pair a z)
    (((Good.const a).mono (by trop [ha])).pair (Good.id (by trop))) le_top
  have final := ((Good.const (c.wind e)).mul hg).mono
    (show _ ≼⟦c.g⟧ (sqrt e ^ 3)⁻¹ by trop [hw])
  refine ⟨hw.1, by rw [eq]; exact final, ?_, ?_⟩
  · rw [d]
    trop [ha, hw]
  · rw [d]
    trop [ha.1, hw.2]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Cal
