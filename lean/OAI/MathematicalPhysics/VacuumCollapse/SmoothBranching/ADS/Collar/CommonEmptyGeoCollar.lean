module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Base

/-!
# FG collar geometry

Chart for metric computations both over the reals and in the zoom calculus
at the reflecting boundary (cylinder convention of ADS, e.g. ch Q).
On the stereographic disk we write
`r = |x|,` `w = x / r,` `z = (1-r²)/(1+r²).`
The background compact metric is
`g = -dt² + (1+z)² dx².`
Use the FG defining function
`y = 2(1-r)/(1+r)`
near the wall. In FG coordinates the background compact metric with this
change of defining function is
`(1+y²/4)² g = dy² - (1+y²/4)² dt² + (1-y²/4)² dw².`

We use smooth coordinates on the wall
`v = (1+t-p) w,`
re-centering the time-offset p as needed. Thus our FG collar chart map
`col` goes from FG coordinates (y,v) to disk coordinates (t,x).
In particular `frame y w` gives the Jacobian when p is centered (p=t).
Even off-center we can use these frames: a change of coordinates involving
the matrix `turn v` takes care of the difference.

Also record the tilted background (pullback by a constant axial rotation
rate and time rescaling), needed for detuning computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix

section

open Cal

abbrev V3 (F : Type*) := Fin 3 → F
abbrev V4 (F : Type*) := Fin 4 → F
abbrev M3 (F : Type*) := Matrix (Fin 3) (Fin 3) F
abbrev M4 (F : Type*) := Matrix (Fin 4) (Fin 4) F

section
variable {F : Type*}

/-- Pack spacetime or collar coordinates (`tx` convention). -/
def put (t : F) (x : V3 F) : V4 F := Fin.cons t x
def tail (X : V4 F) : V3 F := fun i => X i.succ

@[simp] theorem put_zero (t : F) (x : V3 F) : put t x 0 = t := rfl
theorem put_succ (t : F) (x : V3 F) (i : Fin 3) : put t x i.succ = x i := Fin.cons_succ ..
@[simp] theorem tail_put (t : F) (x : V3 F) : tail (put t x) = x := Fin.tail_cons ..
theorem put_tail (X : V4 F) : put (X 0) (tail X) = X := by
  funext i
  cases i using Fin.cases
  · rfl
  · exact put_succ ..

def block (a : F) (b c : V3 F) (d : M3 F) : M4 F :=
  Matrix.of (put (put a b) fun i => put (c i) (d i))

@[simp] theorem block_zero (a : F) (b c : V3 F) (d : M3 F) :
    block a b c d 0 = put a b := rfl
theorem block_succ (a : F) (b c : V3 F) (d : M3 F) (i : Fin 3) :
    block a b c d i.succ = put (c i) (d i) := put_succ (put a b) (fun j => put (c j) (d j)) i

def border [Zero F] [One F] (d : M3 F) : M4 F := block 1 0 0 d
end

variable {F : Type} [Field F]

def factor (x : V3 F) : F := 2 / (1 + x ⬝ᵥ x)
def z (X : V4 F) : F := factor (tail X) - 1
def g (X : V4 F) : M4 F :=
  Matrix.diagonal fun i => if i = 0 then -1 else factor (tail X) ^ 2

/-- Collar conversion factors. -/
def rad (y : F) : F := (2 - y) / (2 + y)
def invRad (r : F) : F := 2 * (1 - r) / (1 + r)
def co (y : F) : F := 1 + y^2 / 4
def slope (y : F) : F := -4 / (2 + y)^2

def pt (y t : F) (w : V3 F) : V4 F := put t (rad y • w)

def nn (w : V3 F) : M3 F := Matrix.vecMulVec w w
def proj (w : V3 F) : M3 F := 1 - nn w

/-- Matrix of tangential compact metric in FG coordinates (centered). -/
def tang (y : F) (w : V3 F) : M3 F :=
  (-(co y ^ 2)) • nn w + (1 - y^2 / 4)^2 • proj w

/-- Coordinate frame, centered (i.e. tail has unit radius). -/
def frame (y : F) (w : V3 F) : M4 F :=
  block 0 w (slope y • w) (rad y • proj w)
def invFrame (y : F) (w : V3 F) : M4 F :=
  block 0 ((slope y)⁻¹ • w) w ((rad y)⁻¹ • proj w)

/-- Angular rotation generator. Agrees definitionally with `cross3`. -/
def spin (ω x : V3 F) : V3 F := fun i =>
  if i.val == 0 then ω 1 * x 2 - ω 2 * x 1
  else if i.val == 1 then ω 2 * x 0 - ω 0 * x 2
  else ω 0 * x 1 - ω 1 * x 0

def tilt (d0 : F) (ω x : V3 F) : M4 F :=
  block (1 + d0) 0 (-(spin ω x)) 1
def wtilt (d0 : F) (ω w : V3 F) : M3 F :=
  1 + Matrix.vecMulVec (d0 • w - spin ω w) w

def shift (d0 : F) (ω : V3 F) (X : V4 F) : M4 F :=
  (tilt d0 ω (tail X))ᵀ * g X * tilt d0 ω (tail X)

variable [Streets F]

def radius (x : V3 F) : F := rt (x ⬝ᵥ x)
def unit (x : V3 F) : V3 F := (radius x)⁻¹ • x
def yOf (x : V3 F) : F := invRad (radius x)

def slide (δ : F) (v : V3 F) : V3 F := v + δ • unit v

def turn (v : V3 F) : M3 F := nn (unit v) + (radius v)⁻¹ • proj (unit v)
def invTurn (v : V3 F) : M3 F := nn (unit v) + radius v • proj (unit v)

/-- FG collar chart map. -/
def col (p : F) (X : V4 F) : V4 F :=
  pt (X 0) (p + radius (tail X) - 1) (unit (tail X))

def invCol (p : F) (X : V4 F) : V4 F :=
  put (yOf (tail X)) ((1 + X 0 - p) • unit (tail X))

def jacCol (X : V4 F) : M4 F :=
  frame (X 0) (unit (tail X)) * border (turn (tail X))

end

section
variable {F : Type*} [CommSemiring F]

theorem dot_put (a b : F) (x y : V3 F) :
    put a x ⬝ᵥ put b y = a*b + x ⬝ᵥ y := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [put_zero, put_succ]
  rfl

omit [CommSemiring F] in
theorem block_transpose (a : F) (b c : V3 F) (d : M3 F) :
    (block a b c d)ᵀ = block a c b dᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Matrix.transpose_apply, block_zero, block_succ, put_zero, put_succ]

theorem block_mulVec (a : F) (b c : V3 F) (d : M3 F) (t : F) (x : V3 F) :
    block a b c d *ᵥ put t x = put (a*t + b ⬝ᵥ x) (t • c + d *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec]
  cases i using Fin.cases
  · rw [block_zero, put_zero, dot_put]
  · rw [block_succ, put_succ, dot_put, mul_comm _ t]
    rfl

theorem block_mul (a : F) (b c : V3 F) (d : M3 F) (e : F) (f h : V3 F) (k : M3 F) :
    block a b c d * block e f h k =
      block (a*e + b ⬝ᵥ h) (a • f + b ᵥ* k) (e • c + d *ᵥ h) (Matrix.vecMulVec c f + d*k) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_zero, block_succ, put_zero, put_succ]
  · rfl
  · rfl
  · rw [mul_comm _ e]; rfl
  · rfl

theorem border_transpose (d : M3 F) : (border d)ᵀ = border dᵀ :=
  block_transpose ..

theorem border_mul (d k : M3 F) : border d * border k = border (d * k) := by
  simp [border, block_mul]

theorem border_one : border (1 : M3 F) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, block_zero, block_succ, put_zero, put_succ,
      Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

end

open Cal

def jacCal {F : Type} [Spots F F] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → F) → (κ → F)) (x : ι → F) : Matrix κ ι F :=
  Matrix.of fun a i => D i (fun y => f y a) x

/-! ## Collar interface -/

local macro "∀ᴄ " F:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$F : Type} [Field $F] [LinearOrder $F] [IsStrictOrderedRing $F]
      [Streets $F] [Spots $F $F] [City $F] [Laws $F $F] $bs:bracketedBinder*, $t)

/-- Properties of the collar charts, over any local scalar calculus. -/
class Theory : Prop where
  -- Radial scalar relations
  radius_nonneg : ∀ᴄ F (x : V3 F), 0 ≤ radius x
  radius_pos : ∀ᴄ F {x : V3 F} (_h : x ≠ 0), 0 < radius x
  radius_sq : ∀ᴄ F (x : V3 F), radius x ^ 2 = x ⬝ᵥ x
  radius_smul : ∀ᴄ F (r : F) (x : V3 F), radius (r • x) = |r| * radius x
  dot_unit : ∀ᴄ F {x : V3 F} (_h : x ≠ 0), unit x ⬝ᵥ unit x = 1
  radius_unit : ∀ᴄ F {w : V3 F} (_h : w ⬝ᵥ w = 1), radius w = 1
  unit_smul : ∀ᴄ F {r : F} (_hr : 0 < r) (x : V3 F), unit (r • x) = unit x
  radius_smul_unit : ∀ᴄ F (x : V3 F), radius x • unit x = x
  unit_eq : ∀ᴄ F {w : V3 F} (_h : w ⬝ᵥ w = 1), unit w = w
  co_pos : ∀ᴄ F (y : F), 0 < co y
  rad_pos : ∀ᴄ F {y : F} (_hy : |y| < 2), 0 < rad y

  rad_yOf : ∀ᴄ F (x : V3 F), rad (yOf x) = radius x
  abs_yOf_lt : ∀ᴄ F {x : V3 F} (_h : x ≠ 0), |yOf x| < 2
  yOf_pt : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    yOf (rad y • w) = y
  z_pt : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t : F),
    co y * z (pt y t w) = y
  col_put : ∀ᴄ F {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t y : F),
    col t (put y w) = pt y t w
  invCol_col : ∀ᴄ F (p : F) {X : V4 F} (_hy : |X 0| < 2) (_hv : tail X ≠ 0),
    invCol p (col p X) = X
  col_invCol : ∀ᴄ F {p : F} {X : V4 F} (_hx : tail X ≠ 0) (_ht : p < 1 + X 0),
    col p (invCol p X) = X

  -- Metric
  col_metric : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t : F),
    co y ^ 2 • ((frame y w)ᵀ * g (pt y t w) * frame y w) = border (tang y w)
  tang_neg : ∀ᴄ F (y : F) (w : V3 F), tang (-y) w = tang y w
  tilt_frame : ∀ᴄ F {w : V3 F} (_hw : w ⬝ᵥ w = 1) (y d0 : F) (ω : V3 F),
    tilt d0 ω (rad y • w) * frame y w = frame y w * border (wtilt d0 ω w)

  col_shift : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1)
      (t d0 : F) (ω : V3 F),
    co y ^ 2 • ((frame y w)ᵀ * shift d0 ω (pt y t w) * frame y w) =
      border ((wtilt d0 ω w)ᵀ * tang y w * wtilt d0 ω w)

  -- Invertibility and Jacobians
  frame_invFrame : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    frame y w * invFrame y w = 1
  invFrame_frame : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    invFrame y w * frame y w = 1
  turn_unit : ∀ᴄ F {w : V3 F} (_hw : w ⬝ᵥ w = 1), turn w = 1
  turn_invTurn : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), turn v * invTurn v = 1
  invTurn_turn : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), invTurn v * turn v = 1
  det_border : ∀ᴄ F (d : M3 F), (border d).det = d.det
  det_frame : ∀ᴄ F (y : F) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    (frame y w).det = - slope y * rad y ^ 2
  det_turn : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), (turn v).det = ((radius v)⁻¹)^2
  det_tilt : ∀ᴄ F (d0 : F) (ω x : V3 F), (tilt d0 ω x).det = 1 + d0

  det_wtilt : ∀ᴄ F (d0 : F) (ω : V3 F) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    (wtilt d0 ω w).det = 1 + d0
  nice_radius : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), nice radius v
  nice_unit : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), niceV unit v
  nice_turn : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0), niceM turn v
  nice_col : ∀ᴄ F (p : F) {X : V4 F} (_hy : |X 0| < 2) (_hv : tail X ≠ 0), niceV (col p) X
  nice_invCol : ∀ᴄ F (p : F) {X : V4 F} (_hx : tail X ≠ 0), niceV (invCol p) X
  nice_g : ∀ᴄ F (X : V4 F), niceM g X
  nice_z : ∀ᴄ F (X : V4 F), nice z X
  nice_yOf : ∀ᴄ F {x : V3 F} (_hx : x ≠ 0), nice yOf x
  nice_shift : ∀ᴄ F (d0 : F) (ω : V3 F) (X : V4 F), niceM (shift d0 ω) X
  D_radius : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0) (i : Fin 3), D i radius v = unit v i
  jac_unit : ∀ᴄ F {v : V3 F} (_hv : v ≠ 0),
    jacCal unit v = (radius v)⁻¹ • proj (unit v)
  jac_col : ∀ᴄ F (p : F) {X : V4 F} (_hy : |X 0| < 2) (_hv : tail X ≠ 0),
    jacCal (col p) X = jacCol X
  jac_col_put : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t : F),
    jacCal (col t) (put y w) = frame y w

  det_jacCol_pos : ∀ᴄ F {X : V4 F} (_hy : |X 0| < 2) (_hv : tail X ≠ 0),
    0 < (jacCol X).det

  -- Slide between chart centers
  nice_slide : ∀ᴄ F (δ : F) {v : V3 F} (_hv : v ≠ 0), niceV (slide δ) v
  radius_slide : ∀ᴄ F {δ : F} {v : V3 F} (_hv : v ≠ 0) (_h : 0 < radius v + δ),
    radius (slide δ v) = radius v + δ
  unit_slide : ∀ᴄ F {δ : F} {v : V3 F} (_hv : v ≠ 0) (_h : 0 < radius v + δ),
    unit (slide δ v) = unit v
  col_slide : ∀ᴄ F {δ : F} {v : V3 F} (_hv : v ≠ 0) (_h : 0 < radius v + δ) (p y : F),
    col p (put y (slide δ v)) = col (p + δ) (put y v)
  turn_slide : ∀ᴄ F {δ : F} {v : V3 F} (_hv : v ≠ 0) (_h : 0 < radius v + δ),
    turn (slide δ v) * jacCal (slide δ) v = turn v

export Theory
  (radius_nonneg radius_pos radius_sq radius_smul dot_unit radius_unit unit_smul radius_smul_unit
   unit_eq co_pos rad_pos rad_yOf abs_yOf_lt yOf_pt z_pt col_put invCol_col col_invCol
   col_metric tang_neg tilt_frame col_shift frame_invFrame invFrame_frame turn_unit turn_invTurn
   invTurn_turn det_border det_frame det_turn det_tilt det_wtilt nice_radius nice_unit nice_turn
   nice_col nice_invCol nice_g nice_z nice_yOf nice_shift D_radius jac_unit jac_col jac_col_put
   det_jacCol_pos nice_slide radius_slide unit_slide col_slide turn_slide)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar
