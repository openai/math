module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Point

/-!
# Kinematics in a plane

In a plane transverse to an axis, track the metric induced by
an evolving frame. Paper III §RD (eq:RD7), §RL.b. Shape
coordinates `((Q,η),D)`:

* `D` is the length of the axial leg.
* Project perpendicular to that leg. Then for the remaining
  two legs, denoting their projections by `x,y`, put `q = |x|`, `Q = q⁻²`. In axes oriented
  along `x` then towards `y`, the two projected columns in
  complex notation are `q` and `q * (η + i r)` with `r = Q / D`
  (unit absolute determinant). Thus `η = Q * ⟨x,y⟩`.

Tests have tangent coordinates in the same space: e.g., δQ
is the test variation (not logarithmic).

`actFrom`: Darboux shear's action on shape history. Change
plane frame by the flag appropriate for that shear; add to
η a multiple of the clock (primitive of Q); change back.
Initial time argument `a`.

`dactFrom`: induced action on tangents with retarded or
advanced rule. The endpoint `e` replaces `a` in the clock
variation, not in the clock.

Here we also package two-way passage to Gram entries. The
shape can be packed from the first Gram row and D. Recovering
the matching Gram matrix uses the determinant; recovering its
variation uses the determinant variation too.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PlaneKinematics

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

/-- Shape (or tangent), as `((Q,η),D)`. -/
abbrev Shape := (𝓡 × 𝓡) × 𝓡

namespace Shape

def Q (g : Shape) := g.1.1
def η (g : Shape) := g.1.2
def D (g : Shape) := g.2

def r (g : Shape) := g.Q / g.D

def Pos (g : Shape) : Prop := 0 < g.Q ∧ 0 < g.D

def shift (g : Shape) (z : 𝓡) : Shape := ((g.Q, g.η + z), g.D)

/-- Projected Gram entries. -/
def gram11 (g : Shape) := g.Q⁻¹
def gram12 (g : Shape) := g.gram11 * g.η
def gram22 (g : Shape) := g.gram12 * g.η + g.Q * (g.D⁻¹) ^ 2

def dgram11 (g v : Shape) := -(g.Q⁻¹) ^ 2 * v.Q
def dgram12 (g v : Shape) := g.dgram11 v * g.η + g.gram11 * v.η
def dgram22 (g v : Shape) :=
  g.dgram12 v * g.η + g.gram12 * v.η +
  (v.Q * (g.D⁻¹) ^ 2 - 2 * g.Q * (g.D⁻¹) ^ 3 * v.D)

def bil (a b c : 𝓡) (x y : 𝓡 × 𝓡) :=
  a * (x.1 * y.1) + b * (x.1 * y.2 + x.2 * y.1) + c * (x.2 * y.2)

def gram (g : Shape) := bil g.gram11 g.gram12 g.gram22
def dgram (g v : Shape) := bil (g.dgram11 v) (g.dgram12 v) (g.dgram22 v)

/-- Shape (tangent) from first Gram row (tangent), given D (δD). -/
def pack (a b D : 𝓡) : Shape := ((a⁻¹, a⁻¹ * b), D)

def dpack (a b da db dD : 𝓡) : Shape :=
  let dQ := -(a⁻¹) ^ 2 * da
  ((dQ, dQ * b + a⁻¹ * db), dD)

def clock (g : 𝓡 → Shape) (e t : 𝓡) := intervalIntegral e t fun s => (g s).Q

def hor (amp e : 𝓡) (g : 𝓡 → Shape) (t : 𝓡) := (g t).shift (amp * clock g e t)

end Shape

/-- Basis change (columns) in the quotient plane. -/
abbrev Flag := (𝓡 × 𝓡) × (𝓡 × 𝓡)

namespace Flag

def x (f : Flag) := f.1
def y (f : Flag) := f.2

def det (f : Flag) := f.x.1 * f.y.2 - f.x.2 * f.y.1

def inv (f : Flag) : Flag := ((f.y.2, -f.x.2), (-f.y.1, f.x.1))

def unit : Flag := ((1, 0), (0, 1))

def mul (f : Flag) (z : 𝓡 × 𝓡) := z.1 • f.x + z.2 • f.y

def compose (f h : Flag) : Flag := (f.mul h.x, f.mul h.y)

/-- Shape in a new flag. -/
def rotate (f : Flag) (g : Shape) : Shape :=
  Shape.pack (g.gram f.x f.x) (g.gram f.x f.y) g.D

def drotate (f : Flag) (g v : Shape) : Shape :=
  Shape.dpack (g.gram f.x f.x) (g.gram f.x f.y)
    (g.dgram v f.x f.x) (g.dgram v f.x f.y) v.D

end Flag

/-- A (plateau value of a) Darboux shear. -/
abbrev Shear := Flag × 𝓡

namespace Shear

def flag (b : Shear) := b.1
def amp (b : Shear) := b.2

def actFrom (b : Shear) (a : 𝓡) (g : 𝓡 → Shape) (t : 𝓡) : Shape :=
  b.flag.inv.rotate (Shape.hor b.amp a (fun s => b.flag.rotate (g s)) t)

def dactFrom (b : Shear) (a e : 𝓡) (g v : 𝓡 → Shape) (t : 𝓡) : Shape :=
  b.flag.inv.drotate
    (Shape.hor b.amp a (fun s => b.flag.rotate (g s)) t)
    (Shape.hor b.amp e (fun s => b.flag.drotate (g s) (v s)) t)

variable {m : ℕ}

/-- Apply a prefix. -/
def playFrom (w : Fin m → Shear) (a : 𝓡) (g : 𝓡 → Shape) : Fin (m + 1) → 𝓡 → Shape :=
  Fin.induction g fun i prev => (w i).actFrom a prev

def dplayFrom (w : Fin m → Shear) (a e : 𝓡) (g v : 𝓡 → Shape) : Fin (m + 1) → 𝓡 → Shape :=
  Fin.induction v fun i prev => (w i).dactFrom a e (playFrom w a g i.castSucc) prev

variable (w : Fin m → Shear) (a e : 𝓡) (g v : 𝓡 → Shape)

@[simp] theorem playFrom_zero : playFrom w a g 0 = g := rfl

@[simp] theorem dplayFrom_zero : dplayFrom w a e g v 0 = v := rfl

theorem playFrom_succ (i : Fin m) :
    playFrom w a g i.succ = (w i).actFrom a (playFrom w a g i.castSucc) := by
  simp only [playFrom, Fin.induction_succ]

theorem dplayFrom_succ (i : Fin m) :
    dplayFrom w a e g v i.succ =
      (w i).dactFrom a e (playFrom w a g i.castSucc) (dplayFrom w a e g v i.castSucc) := by
  simp only [dplayFrom, Fin.induction_succ]

end Shear

/-! ## Local identities -/

namespace Shape

theorem ext {g h : Shape} (hQ : g.Q = h.Q) (hη : g.η = h.η) (hD : g.D = h.D) :
    g = h := Prod.ext (Prod.ext hQ hη) hD

variable (g : Shape)

@[simp] theorem shift_Q (z : 𝓡) : (g.shift z).Q = g.Q := rfl

@[simp] theorem shift_η (z : 𝓡) : (g.shift z).η = g.η + z := rfl

@[simp] theorem shift_D (z : 𝓡) : (g.shift z).D = g.D := rfl

@[simp] theorem shift_zero : g.shift 0 = g := ext rfl (add_zero _) rfl

variable {g : Shape}

theorem Pos.shift (hg : g.Pos) (z : 𝓡) : (g.shift z).Pos := hg

/-! ### Gram entries and packing -/

theorem det_gram (hq : g.Q ≠ 0) :
    g.gram11 * g.gram22 - g.gram12 ^ 2 = (g.D⁻¹) ^ 2 := by
  unfold gram22 gram12 gram11
  linear_combination (g.D⁻¹) ^ 2 * mul_inv_cancel₀ hq

theorem det_dgram (hq : g.Q ≠ 0) (v : Shape) :
    g.gram11 * g.dgram22 v + g.dgram11 v * g.gram22 -
      2 * g.gram12 * g.dgram12 v = -2 * (g.D⁻¹) ^ 3 * v.D := by
  unfold dgram22 dgram12 dgram11 gram22 gram12 gram11
  linear_combination
    -(g.Q⁻¹ * v.Q * (g.D⁻¹) ^ 2 + 2 * (g.D⁻¹) ^ 3 * v.D) * mul_inv_cancel₀ hq

theorem pack_gram (hq : g.Q ≠ 0) : pack g.gram11 g.gram12 g.D = g := by
  simp only [pack, gram12, gram11, inv_inv, mul_inv_cancel_left₀ hq]
  rfl

section
variable {a : 𝓡} (ha : a ≠ 0)

theorem pack_gram11 (a b D : 𝓡) : (pack a b D).gram11 = a := inv_inv _

include ha
variable (b D da db dD : 𝓡)

theorem pack_gram12 : (pack a b D).gram12 = b := by
  rw [gram12, pack_gram11]
  exact mul_inv_cancel_left₀ ha b

theorem dpack_dgram11 : (pack a b D).dgram11 (dpack a b da db dD) = da := by
  simp only [dgram11, Q, pack, dpack, inv_inv]
  field_simp

theorem dpack_dgram12 : (pack a b D).dgram12 (dpack a b da db dD) = db := by
  rw [dgram12, dpack_dgram11 ha, pack_gram11]
  simp only [η, pack, dpack]
  field_simp
  ring

variable {b D da db dD} {c dc : 𝓡}

theorem pack_gram22 (h : a * c - b ^ 2 = (D⁻¹) ^ 2) :
    (pack a b D).gram22 = c := by
  have H : (pack a b D).Q ≠ 0 := inv_ne_zero ha
  have k := (det_gram H).trans h.symm
  rw [pack_gram11, pack_gram12 ha] at k
  exact mul_left_cancel₀ ha (sub_left_inj.mp k)

theorem dpack_dgram22 (h : a * c - b ^ 2 = (D⁻¹) ^ 2)
    (dh : a * dc + da * c - 2 * b * db = -2 * (D⁻¹) ^ 3 * dD) :
    (pack a b D).dgram22 (dpack a b da db dD) = dc := by
  have H : (pack a b D).Q ≠ 0 := inv_ne_zero ha
  have k := (det_dgram H (dpack a b da db dD)).trans dh.symm
  rw [pack_gram11, pack_gram12 ha, pack_gram22 ha h,
      dpack_dgram11 ha, dpack_dgram12 ha] at k
  exact mul_left_cancel₀ ha (add_right_cancel (sub_left_inj.mp k))

end

/-! ### Coordinate projections -/

theorem zero_Q : (0 : Shape).Q = 0 := rfl
theorem zero_η : (0 : Shape).η = 0 := rfl
theorem zero_D : (0 : Shape).D = 0 := rfl

theorem add_Q (v w : Shape) : (v + w).Q = v.Q + w.Q := rfl
theorem add_η (v w : Shape) : (v + w).η = v.η + w.η := rfl
theorem add_D (v w : Shape) : (v + w).D = v.D + w.D := rfl

theorem smul_Q (c : 𝓡) (v : Shape) : (c • v).Q = c * v.Q := rfl
theorem smul_η (c : 𝓡) (v : Shape) : (c • v).η = c * v.η := rfl
theorem smul_D (c : 𝓡) (v : Shape) : (c • v).D = c * v.D := rfl

end Shape

/-! ### Flag algebra -/

namespace Flag

variable (f h : Flag) (g v : Shape)

theorem ext {f h : Flag} (hx : f.x = h.x) (hy : f.y = h.y) : f = h := Prod.ext hx hy

@[simp] theorem inv_inv : f.inv.inv = f := by simp [inv, x, y]

@[simp] theorem unit_inv : unit.inv = unit := by simp [inv, x, y, unit]

@[simp] theorem inv_det : f.inv.det = f.det := by simp [inv, det, x, y, mul_comm]

@[simp] theorem unit_det : unit.det = 1 := by simp [unit, det, x, y]

theorem compose_det : (f.compose h).det = f.det * h.det := by
  simp [det, x, y, compose, mul]
  ring

@[simp] theorem unit_mul (z : 𝓡 × 𝓡) : unit.mul z = z := by
  apply Prod.ext <;> simp [unit, x, y, mul]

theorem compose_mul (z : 𝓡 × 𝓡) : (f.compose h).mul z = f.mul (h.mul z) := by
  apply Prod.ext <;> simp [compose, mul, x, y] <;> ring

@[simp] theorem rotate_D : (f.rotate g).D = g.D := rfl

@[simp] theorem drotate_D : (f.drotate g v).D = v.D := rfl

variable {f}

theorem compose_inv (hf : f.det = 1) : f.compose f.inv = unit := by
  apply ext <;> apply Prod.ext <;> simp [inv, compose, mul, x, y, unit, ← hf, det] <;> ring

theorem inv_compose (hf : f.det = 1) : f.inv.compose f = unit := by
  simpa using compose_inv (f.inv_det.trans hf)

/-- Relative flag for a kick with pitch b. -/
abbrev kicker (b : 𝓡) : Flag := ((-b, 1), (-1, 0))

lemma kicker_det (b : 𝓡) : (kicker b).det = 1 := by
  simp [Flag.det, Flag.x, Flag.y]

end Flag

end PressureFeedback.PlaneKinematics

end

end OAI.MathematicalPhysics.NavierStokes
