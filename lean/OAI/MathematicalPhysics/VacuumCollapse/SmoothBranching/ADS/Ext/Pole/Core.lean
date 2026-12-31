module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Theory

/-!
# The complementary pole

Microscopic optical response estimate. Compare ADS bchirp *Angular control by
complementary groups*
and F C12, the complementary singular block.

* A single stencil line. At each node, raw optical equations for ordinary
  squarefree coefficients; explicitly take the positive splits and delayed
  primitive terms for the optical contribution. These are true equations,
  not equations for symbols.
* A slit chamber in boosted coordinates, consuming raw data along a much
  thinner angular slice. This models working with actual physical data
  available only near comparatively small momenta.
* The exceptional divisor is that of a **pair** of complementary labels.
  On removing regular contributions, the leading response has a double pole;
  the estimate holds even for angular jets.
* Its coefficient uses affine-frame optical sources (`Tree`, `Gen`), in
  actual geometry including the yaw.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set ZoomCalc
open scoped Matrix

/-! ## Slit chamber -/

section

variable [Zoom]

abbrev Vec := Fin 4 → K
abbrev Mat := Matrix (Fin 4) (Fin 4) K
abbrev CV := Fin 4 → KC
abbrev CM := Matrix (Fin 4) (Fin 4) KC
abbrev Phase := OpticK.Phase 4

/-- Covector over K, read with complex coefficients. -/
def vu (u : Vec) : CV := KC.ofK ∘ u

/-- Evaluate on velocity data. -/
def quad (M : CM) (u : Vec) : KC := vu u ⬝ᵥ M *ᵥ vu u

/-- Screen indices in Rosen order $(U,Y_1,Y_2,s)$. -/
def screen (i : Fin 2) : Fin 4 := i.succ.castSucc

/-- Geometry, rates, and probe. `inv` is the background *inverse* metric
in boosted coordinates. $Q,A,N$ are, respectively, the price of the
optical displacement scale, price of the boost, and negative price of
the frequency. $w$ is a fee, $h$ for gains and error, $r$ a radial price. -/
structure Slit where
  inv : Vec → CM
  w : ℝ
  h : ℝ
  N : ℝ
  Q : ℝ
  A : ℝ
  z : Vec
  q : KC
  r : ℝ

namespace Slit

variable (d : Slit)

def xFee (b : ℝ) (i : Fin 4) : ℝ := if i = 0 then b - d.Q else b

def around (b : ℝ) : Set Vec :=
  {x | ∀ i, High (d.xFee b i) (x i - d.z i)}

def room : Set Vec := d.around (d.N/4)

def parent : Set Vec := d.around (d.N/5)

/-- Velocity. -/
def P (x u : Vec) : CV := d.inv x *ᵥ vu u

def rho (u : Vec) : KC := -vu u 3

def Z (u : Vec) (i : Fin 2) : KC := d.P d.z u (screen i) / (rho u * d.q)

structure Thick (u : Vec) : Prop where
  radial : ExactPrice d.r (rho u)
  angle : High 0 (d.Z u)
  long : Price (d.Q + d.h/8) (u 0)
  across (i : Fin 2) : Price (d.Q - 4*d.w) (u (screen i))

/-- Angular validity selected by the scaled velocity $Z$. -/
def thick : Set Vec := {u | d.Thick u}

/-- Typically posed at small momenta in physical coordinates. -/
structure Spot (u : Vec) : Prop extends d.Thick u where
  sharp (i : Fin 2) : Price (d.A - 4*d.w) (u (screen i))

def uFee (i : Fin 4) : ℝ :=
  (if i = 0 then 2*d.A else if i = 3 then 0 else d.A) + d.N/4

def thin (u : Vec) : Set Vec :=
  {v | ∀ i, High (d.uFee i) (v i - u i)}

/-- Hypotheses on the chamber itself. -/
structure Good : Prop where
  positive : 0 < d.w
  fee : 10 ^ 10 * d.w ≤ d.h
  freq : 10 ^ 10 * d.h ≤ d.N
  scale : 10 ^ 10 * d.h ≤ d.Q
  boost : d.Q ≤ d.A
  lower : -d.w ≤ d.r
  upper : d.r ≤ d.w
  displacement : ExactPrice d.Q d.q

  hol : Hol d.inv d.parent
  symm {x} : x ∈ d.parent → (d.inv x).IsSymm
  price {x} : x ∈ d.parent → Price (-d.w) (d.inv x)
  row {x} : x ∈ d.parent → ∀ i, d.inv x 0 i = if i = 3 then -1 else 0
  cross {x} : x ∈ d.parent → ∀ i, Price (d.A - d.w) (d.inv x (screen i) 3)
  last {x} : x ∈ d.parent → Price (2*d.A - d.w) (d.inv x 3 3)

/-- Phase chamber required of raw data at a spot. -/
def inset (u : Vec) : Set Phase := d.room ×ˢ d.thin u

/-- Affine incidence denominating the double pole. -/
def inc (n : KC) (b : Gen.V2 KC) (u : Vec) : KC := n + b ⬝ᵥ d.Z u

end Slit

/-! ## Optical observable -/

structure Plate where
  hit : Vec → Vec
  jac : Vec → Mat
  scale : KC

namespace Plate

/-- Return to physical coordinates. -/
def launch (l : Plate) (z : Phase) : Phase := (l.hit z.1, ((l.jac z.1)⁻¹)ᵀ *ᵥ z.2)

structure Good (l : Plate) (d : Slit) : Prop where
  nonzero : l.scale ≠ 0
  hit {x} : x ∈ d.room → HolAt l.hit x
  regular {x} : x ∈ d.room → HolAt l.jac x
  jac {x} : x ∈ d.room → ∀ v, difZ l.hit x v = l.jac x *ᵥ v
  unit {x} : x ∈ d.room → (l.jac x).det ≠ 0

end Plate

/-- Raw Hamiltonians and primitive series. -/
structure Raw (σ : Type) where
  H : Finset σ → Phase → KC
  G : Finset σ → ℕ → Phase → KC

/-- Positive splits, indexed by the first label. -/
def cuts {σ : Type} [DecidableEq σ] (S : Finset σ) : Finset (Finset σ) :=
  S.powerset.filter fun I => I.Nonempty ∧ I ≠ S

/-- Term minus predecessor with zero predecessor at level zero. -/
def deltaSeq {α : Type} [Sub α] (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n+1 => f (n+1) - f n

/-- Nonempty proper label. -/
def Mid {σ : Type} [Fintype σ] (S : Finset σ) : Prop := S.Nonempty ∧ S ≠ Finset.univ

namespace Raw

variable {σ : Type} [DecidableEq σ] (r : Raw σ)

def bias (S : Finset σ) (n : ℕ) (z : Phase) : KC :=
  ∑ I ∈ cuts S, OpticK.brC (r.H I) (deltaSeq (r.G (S \ I)) n) z

def gain [Fintype σ] (z : Phase) : KC :=
  ∑ n ∈ Finset.range 24, (n + 1 : KC)⁻¹ * r.bias Finset.univ n z

variable [Fintype σ]

/-- Generator with the oscillatory charge removed, in boosted coordinates. -/
def body (p : Plate) (θ : Finset σ → Vec → KC) (I : Finset σ) (n : ℕ) (z : Phase) : KC :=
  r.G I n (p.launch z) / θ I z.1

/-- Optical equations through the inset. The `body` after charge
extraction is holomorphic with some uniform price, but *no* specific
price is required. -/
structure Live (d : Slit) (u : Vec) (p : Plate) (θ : Finset σ → Vec → KC) : Prop where
  plate : p.Good d
  kinetic {I : Finset σ} {z : Phase} : I ≠ Finset.univ → z ∈ d.inset u →
    HolAt (r.H I) (p.launch z)
  gen {I : Finset σ} {n : ℕ} {z : Phase} : Mid I → n < 24 → z ∈ d.inset u →
    HolAt (r.G I n) (p.launch z)
  hol {I : Finset σ} {n : ℕ} : Mid I → n < 24 → Hol (r.body p θ I n) (d.inset u)
  bounded {I : Finset σ} {n : ℕ} : Mid I → n < 24 →
    ∃ b : ℝ, ∀ z ∈ d.inset u, Price b (r.body p θ I n z)
  equation {I : Finset σ} {n : ℕ} {z : Phase} : Mid I → n < 24 → z ∈ d.inset u →
    OpticK.brC (r.H ∅) (r.G I n) (p.launch z) =
      -((if n = 0 then r.H I (p.launch z) else 0) + r.bias I n (p.launch z))

end Raw

end

/-! ## Pole coefficient -/

/-- Double-pole coefficient in polarized optical channels, for a screen
metric $Γ$, inverse $G$ and polarization frame $E$. -/
def Wy {σ R : Type} [Fintype σ] [DecidableEq σ] [Field R] [CharZero R]
    (I : Finset σ) (Γ G E : Gen.M2 R)
    (t : σ → Gen.V2 R) (w : σ → R) (b : Gen.V2 R) (k : Gen.Word σ) : R :=
  Gen.stretch G b / 2 *
    Gen.opticRow Γ G E t w I k * Gen.opticRow Γ G E t w Iᶜ k

/-! ## Input for one node -/

open Solo (Band Line Swatch Cyan)

section
variable [Zoom]

/-- Node data, including exact incidence data used for calibration.
`b` is normalized so that the exceptional denominator is proportional
to `node + b ⬝ᵥ Z`. -/
structure Cue (σ : Type) where
  band : Band σ
  line : Line σ
  node : KC
  b : Gen.V2 KC
  unit : KC
  freq : σ → KC
  word : Gen.Word σ
  seed : σ → KC

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure Raw.Tunes (r : Raw σ) (d : Slit) (u : Vec) (p : Plate)
    (l : Line σ) (leaf : σ → KC) : Prop extends r.Live d u p l.phase where
  ties {S : Finset σ} {z : Phase} : S ≠ Finset.univ → z ∈ d.inset u →
    p.scale * r.H S (p.launch z) =
      (∏ i ∈ S, leaf i) * quad (l.up S z.1) z.2

namespace Cue

variable (a : Cue σ) (c : Solo.Scene) (d : Slit) (I : Finset σ)

def coef : KC :=
  a.line.payment d.z * c.amp d.z ^ 24 * (∏ i, a.seed i) *
    Wy I (c.Γ d.z) (c.G d.z) (c.pol d.z) a.band.v a.freq a.b a.word

def leading (u : Vec) : KC :=
  a.coef c d I * (Slit.rho u ^ 2 * ((d.inc a.node a.b u)⁻¹)^2)

def hz (S : Finset σ) : KC := ∑ i ∈ S, a.band.refHz i

def k (S : Finset σ) (x : Vec) : CV := ∑ i ∈ S, a.line.k i x

structure Shift (S : Finset σ) (v : KC) : Prop where
  long {x} : x ∈ d.room → Price (d.Q + d.h/2) (a.k S x 0 - d.q * (a.node * v))
  side {x} : x ∈ d.room → ∀ j, Price (d.h/2) (a.k S x (screen j) - v * a.b j)

structure Good : Prop where
  slit : d.Good
  line : a.line.Good c a.band
  size : Fintype.card σ = 24
  half : I.card = 12

  w : d.w = c.w
  h : d.h = c.h
  N : d.N = c.N
  room : d.room ⊆ c.D
  inv {x} : x ∈ d.room → d.inv x = (c.bg x)⁻¹
  taper : c.taper d.z = 1
  y {S} : Mid S → Hol (a.line.y c S) d.room
  k (i) : Hol (a.line.k i) d.room

  gauge {S} : Solo.Virtual S → (S ⊂ I ∨ S ⊂ Iᶜ) →
    ∀ x ∈ d.room, a.band.gauge S x = SW.Rosen.gauge ((a.hz S)⁻¹)
  regular {S} : Mid S → S ≠ I → S ≠ Iᶜ → Low c.p (a.hz S)
  node : ExactPrice 0 a.node
  slope : Price 0 a.b
  unit : ExactPrice 0 a.unit
  left : a.Shift d I a.unit
  right : a.Shift d Iᶜ (-a.unit)

  freq (i) : Price (d.h/2) (a.band.refHz i - a.freq i)
  incidence (S : Finset σ) : (S = I ∨ S = Iᶜ) → ∑ i ∈ S, a.freq i = 0
  seed (i) : a.line.input i d.z = Pi.single (a.word i) (a.seed i)

/-- The angular continuation, with regular part `V` and singular
part `W - V`. The expansion has substantial error price *after*
multiplication by the square of the optical displacement. -/
structure Output (W V : Vec → KC) : Prop where
  hol : Hol W d.thick
  hol_reg : Hol V d.thick
  hol_leading : Hol (a.leading c d I) d.thick
  coef : Price (-d.h/100) (a.coef c d I)
  error {u} : d.Thick u →
    Price (d.h/16) (d.q^2 * (W u - V u) - a.leading c d I u)
  exact {u p} {r : Raw σ} {leaf} : d.Spot u → r.Tunes d u p a.line leaf →
    p.scale * r.gain (p.launch (d.z, u)) = (∏ i, leaf i) * W u

end Cue

/-! ## Stencil regularity -/

end

def halfStep {ι : Type} (s : Swatch ι) : Swatch ι :=
  s.step (s.δ/2) (div_nonneg s.nonneg (by norm_num))

section

variable [Zoom]
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
variable (s : Swatch ι) (c : Solo.Scene) (d : Slit) (I : Finset σ) (a : ι → Cue σ)

/-- Typically use the standard nodes `s.z` as the optical nodes too,
though for the expansion itself we needn't assume this. -/
structure Staged : Prop where
  slit : d.Good
  good : ∀ t, (a t).Good c d I
  ink : Solo.Inked s c (fun t => (a t).band) (fun t => (a t).line)
  width : 1000*d.w ≤ s.δ

def Slit.fee (d : Slit) : ℝ := 10^40 * (d.N + d.Q)

structure Response (W V : ι → Vec → KC) : Prop where
  slit : d.Good
  output : ∀ t, (a t).Output c d I (W t) (V t)
  regular {u} : d.Thick u → Cyan (halfStep s) (-d.fee) (fun t => V t u)

end

/-- Estimate at the complementary double pole. -/
class Theory : Prop where
  expansion [Zoom] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
      {s : Swatch ι} {c : Solo.Scene} {d : Slit} {I : Finset σ} {a : ι → Cue σ} :
    Staged s c d I a → ∃ W V, Response s c d I a W V

/-! ### After stencil -/

variable [Zoom]
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
variable {s : Swatch ι} {c : Solo.Scene} {d : Slit} {I : Finset σ} {a : ι → Cue σ}
variable {W V : ι → Vec → KC} {u : Vec} {p : ℝ}

/-- Through holomorphic probes one can in particular compare coefficients
using this bound. -/
theorem Response.test (h : Response s c d I a W V) {w : ι → K} (n : ℕ)
    (stop : 4*d.fee ≤ s.δ * n)
    (hw : ∀ i, Price p (w i))
    (mom : ∀ j : ℕ, j < n → ∑ i, w i * s.x i ^ j = 0)
    (hu : d.Thick u) :
    Price (p + d.h/16)
      (d.q^2 * (∑ i, w i • W i u) - ∑ i, w i • (a i).leading c d I u) := by
  have cv := (h.regular hu).test n hw mom
  have cheap := h.slit
  have v : Price (p + d.h/16) (d.q^2 * ∑ i, w i • V i u) := by
    refine ((cheap.displacement.price.pow 2).mul cv).mono ?_
    change _ ≤ _ + (_ + s.δ/2 * n)
    unfold Slit.fee at stop ⊢
    push_cast
    linarith only [cheap.positive, cheap.fee, cheap.freq, cheap.scale, stop]
  have back {x y : KC} (hx : Price (p + d.h/16) (x-y)) (hy : Price (p + d.h/16) y) :
      Price (p + d.h/16) x :=
    sub_add_cancel x y ▸ hx.add hy
  refine back ?_ v
  rw [sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [← smul_sub, mul_smul_comm, ← smul_sub]
  exact (hw i).smul ((h.output i).error hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
