module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# Knot frame

As in ADS bchirp, use null-direction coordinates relative to ruling
geometry. Here they're used to take angular samples. A **knot** is a
sample momentum `send ξ`.

The geometry is given by a metric and a Rosen frame (ruling tangent
`plus`, optical covector dual to `-plus`, two transverse axes). We
center using a reference covector `d` (e.g. coordinate dt). We use
transverse *velocity* coordinates; the screen metric may not be
orthonormal.

Besides the algebra and some price estimates we include movement:
whether an arc of poses still produces an arc (with quantitative
movement control) when we take a knot in each frame. We formulate this
for small motions paid in **core position**, including spectator, with
separate cost for strip offset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc DSL Wing Stave
open scoped Matrix

section

variable [Zoom]

/-- Data to set up null-direction coordinates for a given Rosen frame.
`F` gives columns in Rosen order, `m` is the metric in ambient coordinates,
`d` is a reference covector. -/
structure KnotFrame where
  F : M4
  m : M4
  d : K4

/-- Frame at a pose of a wing. -/
def Wing.poseFrame (f : Wing K) (g : K4 → M4) (d : K4) (z : K) (a : Coord K) : KnotFrame :=
  ⟨f.frame 0 z a, g (f.hit z a), d⟩

namespace KnotFrame

abbrev Y := Fin 2 → K

variable (f : KnotFrame)

def sharp (p : K4) : K4 := f.m⁻¹ *ᵥ p

def flat (v : K4) : K4 := f.m *ᵥ v

def pair (v w : K4) : K := v ⬝ᵥ f.flat w

def quad (p : K4) : K := p ⬝ᵥ f.sharp p

def plus : K4 := f.F.col 3

/-- Amplitude, or ruling component with the minus sign. -/
def amp (p : K4) : K := -(p ⬝ᵥ f.plus)

/-- The `y` velocity in this Rosen frame. -/
def y (v : K4) : Y := fun i => (f.F⁻¹ *ᵥ v) (ys i)

def mF : M4 := f.Fᵀ * f.m * f.F

/-- Screen metric. -/
def G : M2 := f.mF.submatrix ys ys

/-- Elevation relative to the conjugate null vector. -/
def rise (ξ : Y) : K := (ξ ⬝ᵥ (f.G *ᵥ ξ)) / 2

/-- A null conjugate to `plus`. -/
def minus : K4 :=
  let v := (f.amp f.d)⁻¹ • f.sharp f.d
  v + (f.pair v v / 2) • f.plus

/-- Modification of the two Rosen-frame screen vectors:
orthogonal also to `minus`. -/
def screen : Matrix (Fin 4) (Fin 2) K :=
  Matrix.of fun i j => f.F i (ys j) + f.pair f.minus (f.F.col (ys j)) * f.plus i

def dir (ξ : Y) : K4 := f.minus + f.screen *ᵥ ξ + f.rise ξ • f.plus

/-- Knot amplitude. -/
def rho : K := 2 * f.amp f.d

/-- Momentum knot. -/
def send (ξ : Y) : K4 := f.rho • f.flat (f.dir ξ)

def angle (p : K4) : Y :=
  (f.amp p)⁻¹ • f.y (f.sharp p) - f.y f.minus

def factor (p : K4) : K :=
  f.amp p / f.rho

theorem dir_zero : f.dir 0 = f.minus := by simp [dir, rise]

theorem send_def (ξ : Y) :
    f.send ξ = f.rho • f.flat (f.minus + f.screen *ᵥ ξ + f.rise ξ • f.plus) :=
  rfl

theorem amp_smul (c : K) (p : K4) :
    f.amp (c • p) = c * f.amp p := by simp [amp]

theorem quad_smul (c : K) (p : K4) :
    f.quad (c • p) = c ^ 2 * f.quad p := by
  rw [quad, sharp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact congrArg (· * f.quad p) (sq c).symm

theorem y_smul (c : K) (v : K4) :
    f.y (c • v) = c • f.y v := by
  funext i
  simp [y, Matrix.mulVec_smul]

theorem angle_smul {c : K} (hc : c ≠ 0) (p : K4) :
    f.angle (c • p) = f.angle p := by
  unfold angle sharp
  rw [amp_smul, Matrix.mulVec_smul, y_smul, mul_inv_rev, mul_smul, inv_smul_smul₀ hc]

/-! ## Frame laws -/

/-- We require the reference covector to be sufficiently non-orthogonal
to the ruling. -/
structure Test (b : ℝ) : Prop where
  price : Price (-b) f.d
  low : Low b (f.amp f.d)

/-- Rosen frame and centering hypotheses. -/
structure Legible (b : ℝ) : Prop extends f.Test b where
  nonneg : 0 ≤ b
  symm : f.m.IsSymm
  rosen (i) : f.mF 3 i = if i = 0 then -1 else 0
  m_det : f.m.det ≠ 0
  F_det : f.F.det ≠ 0
  m : Price (-b) f.m
  m_inv : Price (-b) f.m⁻¹
  F : Price (-10 * b) f.F
  F_inv : Price (-10 * b) f.F⁻¹

/-- Allowance to use angular geometry and take knot motions. -/
def fee (b : ℝ) : ℝ := 10 ^ 4 * b

/-- Algebra, null-direction chart. -/
structure Laws : Prop where
  rho_ne : f.rho ≠ 0
  plus_null : f.pair f.plus f.plus = 0
  plus_row (v) : f.pair f.plus v = -((f.F⁻¹ *ᵥ v) 0)
  minus_null : f.pair f.minus f.minus = 0
  pair_null : f.pair f.minus f.plus = -1
  plus_ortho (ξ) : f.pair f.plus (f.screen *ᵥ ξ) = 0
  minus_ortho (ξ) : f.pair f.minus (f.screen *ᵥ ξ) = 0
  screen : f.screenᵀ * f.m * f.screen = f.G
  y_screen (ξ) : f.y (f.screen *ᵥ ξ) = ξ
  pair_dir (ξ) : f.pair (f.dir ξ) (f.dir ξ) = 0
  y_dir (ξ) : f.y (f.dir ξ) = f.y f.minus + ξ
  amp_sharp (p) : (f.F⁻¹ *ᵥ f.sharp p) 0 = f.amp p
  quad_send (ξ) : f.quad (f.send ξ) = 0
  amp_send (ξ) : f.amp (f.send ξ) = f.rho
  sharp_send (ξ) : f.sharp (f.send ξ) = f.rho • f.dir ξ
  send_zero :
    f.send 0 = (2 : K) • f.d + (f.quad f.d / f.amp f.d) • f.flat f.plus
  angle_send (ξ) : f.angle (f.send ξ) = ξ
  null_eq {p} : f.quad p = 0 → f.amp p ≠ 0 →
    p = f.factor p • f.send (f.angle p)

/-- Estimates. Even very large angles are permitted. -/
structure Valid (b : ℝ) : Prop extends f.Laws where
  legible : f.Legible b
  rho_low : Low b f.rho
  rho : Price (-11 * b) f.rho
  minus : Price (-fee b) f.minus
  screen_price : Price (-fee b) f.screen
  dir {p ξ} : 0 ≤ p → Price (-p) ξ → Price (-2 * p - fee b) (f.dir ξ)
  send {p ξ} : 0 ≤ p → Price (-p) ξ → Price (-2 * p - fee b) (f.send ξ)
  lip {p ξ ζ} : 0 ≤ p → Price (-p) ξ → Price (-p) ζ →
    ∀ q, Price q (ξ - ζ) → Price (q - p - fee b) (f.send ξ - f.send ζ)
  angle {w p} : 0 ≤ w → Price (-w) p → Low w (f.amp p) →
    Price (-2 * w - fee b) (f.angle p)
  factor {w p} : Price w p → Price (w - fee b) (f.factor p)
  send_hol : Hol f.send Set.univ

/-! ## Pose motions -/

/-- For knots along a family of poses. -/
structure Family (σ : Type) where
  wing : (σ → K) → Wing K
  g : (σ → K) → K4 → M4
  d : K4

namespace Family

abbrev Site (σ : Type) := K × (σ → K) × Coord K

variable {σ : Type} (u : Family σ)

def core (q : Site σ) : K4 :=
  (u.wing q.2.1).chart.pos q.2.2

def pose (q : Site σ) : KnotFrame :=
  (u.wing q.2.1).poseFrame (u.g q.2.1) u.d q.1 q.2.2

def area (r : Gear) : Set (Site σ) :=
  {q | q.1 ∈ r.band (-1) 1 ∧ Bright ((u.wing q.2.1).chart.light q.2.2)}

def region (r : Gear) : Set (Site σ) :=
  {q | q ∈ u.area r ∧ (u.pose q).Test r.b}

variable (r : Gear) (s : ℝ) (o : Site σ)

/-- Neighborhood of poses with small movement in core position and
spectator. We include also a base-cost locality hypothesis on `a`. -/
def oval : Set (Site σ) :=
  {q | q.1 ∈ disc r.offset o.1 ∧ q.2.1 ∈ disc s o.2.1 ∧
       q.2.2 ∈ disc r.b o.2.2 ∧ u.core q ∈ disc s (u.core o)}

/-- Knot wages on the oval. -/
structure Wage : Prop where
  sub : u.oval r s o ⊆ u.region r
  rho : Hol (fun q => (u.pose q).rho) (u.oval r s o)
  rho_inv : Hol (fun q => (u.pose q).rho⁻¹) (u.oval r s o)
  minus : Hol (fun q => (u.pose q).minus) (u.oval r s o)
  screen : Hol (fun q => (u.pose q).screen) (u.oval r s o)
  send : Hol (fun z => (u.pose z.1).send z.2) (u.oval r s o ×ˢ Set.univ)
  move {q ξ} : q ∈ u.oval r s o → Price 0 ξ →
    (u.pose q).send ξ ∈ disc (s - fee r.b) ((u.pose o).send ξ)

/-- Package for a family. -/
structure Ready : Prop where
  valid {q} : q ∈ u.region r → (u.pose q).Valid r.b

  rho : LiftsOn (fun q => (u.pose q).rho) (u.region r)
  rho_inv : LiftsOn (fun q => (u.pose q).rho⁻¹) (u.region r)
  minus : LiftsOn (fun q => (u.pose q).minus) (u.region r)
  screen : LiftsOn (fun q => (u.pose q).screen) (u.region r)
  send : LiftsOn (fun z => (u.pose z.1).send z.2) (u.region r ×ˢ Set.univ)

  wage {s : ℝ} {o : Site σ} : fee r.b ≤ s → 2 * s ≤ r.pitch → o ∈ u.region r →
    o.1 ∈ r.band (-19 / 20) (19 / 20) → u.Wage r s o

end Family

end KnotFrame

end

namespace KnotFrame

/-- Contract for frames and wage geometry. -/
class Theory : Prop where
  valid [Zoom] {f : KnotFrame} {b : ℝ} : f.Legible b → f.Valid b
  ready [Zoom] {σ : Type} [Finite σ] {r : Gear}
      {g : (σ → K) → K4 → M4} {s : (σ → K) → Stave K}
      (quality : Stave.Quality r g s) (e : Bool) (d : K4) :
      Family.Ready ⟨fun v => (s v).wing e, g, d⟩ r

end KnotFrame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
