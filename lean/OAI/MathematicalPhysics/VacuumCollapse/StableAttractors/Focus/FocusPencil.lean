module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusRows

/-!
# Polynomial wave pencil for the focused expansion

([V] K2.1, K3.1.) Algebra at the heart of the focused recurrence and
evaluation. Aligned tensor components and derivative indices, even
in calculations in node coordinates.

To explain with regular metrics, actual jets, slow settings
(no circle dependence) and no denominator trouble, write

    g = G + p A(x, Θ),    p = a⁴/s,    Θ = Φ(x)/a⁴.

Here `G` is the circle mean; `q = dΦ`. `s` is a local length unit.
Examples: 1 for outer calculations, radius in punctured node
coordinates, or regularized radius (using wavelength scale) in the
inner model. Thus `A = s V` for amplitude `V` in unit scaling.
Entries of `Slot` are scaled jets, including for the settings. A target
acceleration `F₀` goes in as drive `s² F₀`.

We want the reduced wave equation; clearing and scaling yields

    full = M s² (reduced − (g⁻¹)⁰⁰ F₀),     M = det(G) det(g)².

But `s² ∂²g` has a dangerous term `(1/p) q q ∂_Θ² A`. Delete:

    wave = full − M (1/p) G⁻¹(q,q) ∂_Θ² A.

Indeed this gives `wave = full` if the eikonal equation holds for `G`.
And after deletion the dangerous contribution enters only with a
factor `g⁻¹ − G⁻¹ = −p G⁻¹ A g⁻¹`; so after clearing, via adjugates,
we have a polynomial with no inverse powers of `p`. That is
`Pencil.wave`; it's key for order counting at the corner.
See `Pencil.full_eq` (`DiagonalAPI`).

The algebra applies much more generally:
`Pencil.wave` works even with `p` a non-unit; where `p` is invertible,
`Pencil.full` lets us work even with a phase not satisfying the eikonal
equation (e.g., in inner columns).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER

/-! ### Slots -/

/-- Slots for settings and target acceleration (in aligned coordinates).
In scaled variables each entry includes s to its weight. -/
inductive Port
  | setting (i : IdD)
  | drive (i : IdS)
  deriving DecidableEq, Fintype

def Port.weight : Port → ℕ
  | .setting i => i.weight
  | .drive _ => 2

/-- Pencil slots (scaled jets):
* p = a⁴/s.
* G, G1 = s∂G, G2 = s²∂²G.
* q = dΦ, q1 = s∂q.
* A = sV, A1 = s²∂V, A2 = s³∂²V, with phase held fixed.
* `dot = ∂_Θ A`, `ddot = ∂_Θ² A`, `dot1 = ∂_Θ A1`.
-/
inductive Slot
  | p
  | port (i : Port)
  | G (i : IdS)
  | G1 (s : Fin 4) (i : IdS)
  | G2 (s t : Fin 4) (i : IdS)
  | q (s : Fin 4)
  | q1 (s t : Fin 4)
  | A (i : IdS)
  | A1 (s : Fin 4) (i : IdS)
  | A2 (s t : Fin 4) (i : IdS)
  | dot (i : IdS)
  | ddot (i : IdS)
  | dot1 (s : Fin 4) (i : IdS)
  deriving DecidableEq, Fintype

/-- Scaling weight (dummy value for `p`, whose weight is −1). -/
def Slot.weight : Slot → ℕ
  | .p | .G .. | .q .. => 0
  | .port i => i.weight
  | .G1 .. | .q1 .. | .A .. | .dot .. | .ddot .. => 1
  | .G2 .. | .A1 .. | .dot1 .. => 2
  | .A2 .. => 3

abbrev Ports (R : Type*) := Port → R
abbrev Pencil (R : Type*) := Slot → R

variable {R : Type*}

def Ports.mk (d : Data R) (drive : Ten R) : Ports R
  | .setting i => d i
  | .drive i => drive i

namespace Pencil

variable (P : Pencil R)

def p : R := P .p
def G : Ten R := fun i => P (.G i)
def G1 : Four (Ten R) := fun s i => P (.G1 s i)
def G2 : Four (Four (Ten R)) := fun s t i => P (.G2 s t i)
def q : Four R := fun s => P (.q s)
def q1 : Four (Four R) := fun s t => P (.q1 s t)
def A : Ten R := fun i => P (.A i)
def A1 : Four (Ten R) := fun s i => P (.A1 s i)
def A2 : Four (Four (Ten R)) := fun s t i => P (.A2 s t i)
def dot : Ten R := fun i => P (.dot i)
def ddot : Ten R := fun i => P (.ddot i)
def dot1 : Four (Ten R) := fun s i => P (.dot1 s i)

def settings : Data R := fun i => P (.port (.setting i))
def drive : Ten R := fun i => P (.port (.drive i))

def slow : Inp R := Inp.mk P.G P.G1 P.G2 P.settings

/-! ### Computation -/

variable [CommRing R]

def g : Ten R := P.G + P.p • P.A

def g1 : Four (Ten R) :=
  fun s => P.G1 s + P.p • P.A1 s + P.q s • P.dot

/-- Scaled second derivative omitting the dangerous term. -/
def g2 : Four (Four (Ten R)) :=
  fun s t => P.G2 s t + P.p • P.A2 s t + P.q1 s t • P.dot
    + P.q s • P.dot1 t + P.q t • P.dot1 s

def regular : Inp R := Inp.mk P.g P.g1 P.g2 P.settings

def total (ip : R) : Inp R :=
  Inp.mk P.g P.g1 (fun s t => P.g2 s t + (ip * P.q s * P.q t) • P.ddot) P.settings

variable [Algebra ℚ R]

/-- Eikonal residual (multiplied by det G). -/
def eik : R := Raw.quad (Raw.adj P.G) P.q

/-- Regularized equation after deletion. -/
def wave : Ten R :=
  (Raw.det P.G) • (P.regular.num - P.regular.den • P.drive)
  - (Raw.det P.g * Raw.bil P.A (Raw.mv (Raw.adj P.G) P.q)
      (Raw.mv (Raw.adj P.g) P.q)) • P.ddot

/-- Full equation (ip denotes 1/p). -/
def full (ip : R) : Ten R :=
  (Raw.det P.G) • ((P.total ip).num - (P.total ip).den • P.drive)

end Pencil

/-! ### Filling slots -/

variable [CommRing R]

/-- Assemble the scaled pencil.
`D`: scaled derivative s∂ (circle held fixed). `ds`: scale gradient ∂s. `δ`: circle derivative.
Inputs G, q = dΦ, A and ports already scaled. (Binders `s` and `t`
in code: derivative indices, not scale or time.) -/
def pencil (D : Four (R → R)) (ds : Four R) (δ : R → R)
    (p : R) (ports : Ports R) (G : Ten R) (q : Four R) (A : Ten R) : Pencil R :=
  let G1 s i := D s (G i)
  let A1 s i := D s (A i) - ds s * A i
  fun
  | .p => p
  | .port i => ports i
  | .G i => G i
  | .G1 s i => G1 s i
  | .G2 s t i => D s (G1 t i) - ds s * G1 t i
  | .q s => q s
  | .q1 s t => D s (q t)
  | .A i => A i
  | .A1 s i => A1 s i
  | .A2 s t i => D s (A1 t i) - 2 * ds s * A1 t i
  | .dot i => δ (A i)
  | .ddot i => δ (δ (A i))
  | .dot1 s i => δ (A1 s i)

/-- Formal `a⁴` (representing `1/K`); raises order by four. -/
def Rows.period : Rows R := Rows.oneAt ⟨2, 2, false⟩ 1

/-- Pencil in standard scaling, used off axes. -/
def outer (ports : Ports Sheet) (G : Ten Sheet) (Φ : Sheet) (A : Ten Sheet) :
    Pencil Sheet :=
  pencil sdiff 0 Rows.angDer Rows.period ports G (fun s => sdiff s Φ) A

/-- Near an axis write Φ = t + s χ.
Given D = s∂ and ds = ∂s, fill the phase gradient. -/
def axisQ (D : Four (R → R)) (ds : Four R) (χ : R) : Four R :=
  fun s => (if s = 0 then 1 else 0) + ds s * χ + D s χ

def Ports.scale (s : R) (b : Ports R) : Ports R := fun i => s ^ i.weight * b i

def Pencil.scale (s inv : R) (P : Pencil R) : Pencil R :=
  fun i => (if i = .p then inv else s ^ i.weight) * P i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
