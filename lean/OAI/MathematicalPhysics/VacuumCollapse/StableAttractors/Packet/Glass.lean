module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Defs

/-!
# Principal branch coordinates

Compare paper EPacket.Symbol. We use geometric tensor components,
typically in coordinates aligned with a marked ray. We build a screen
in "Eulerian" coordinates by Gram–Schmidt, then rotate.

For the branch calculus we keep a *full* set of components (constraint,
physical, gauge); here we define the principal coordinates of the displacement,
with flux normalization, and their transport at order zero.

See `GlassAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

/-- The constraint, physical and gauge coordinates respectively. -/
abbrev BIndex := Fin 4 ⊕ Fin 2 ⊕ Fin 4

namespace BIndex

abbrev c (i : Fin 4) : BIndex := .inl i
abbrev y (i : Fin 2) : BIndex := .inr (.inl i)
abbrev x (i : Fin 4) : BIndex := .inr (.inr i)

def build {R : Type*} (v : Four R) (w : Two R) (u : Four R) : BIndex → R :=
  Sum.elim v (Sum.elim w u)

end BIndex

/-- Matrix of columns obtained by testing the basis. -/
def columns {ι κ R : Type*} [DecidableEq κ] [Zero R] [One R]
    (f : (κ → R) → (ι → R)) : Matrix ι κ R :=
  Matrix.of fun i k => f (Pi.single k 1) i

/-- Geometry to view the wave through: rescaled metric, frozen settings,
and axis convention fields. We have in mind a time-preserving Jacobian
`j` to Eulerian coordinates but certainly do not require integrability.
Thus, e.g., we can freeze both `j` and `θ` in studying chart changes. -/
structure Glass where
  g : TenF
  fr : Frozen
  j : X 4 → Mat 4
  θ : X 4 → ℝ

namespace Glass

/-- Magnitude of the (negative) longitudinal frequency. -/
def n (z : Z4) : ℝ := -z.2 0

variable (G : Glass)

/-- Hamiltonian in slice time, future-directed null. -/
def ham (z : Z4) : ℝ := Ray.ham (tensor G.g z.1) 0 z.2

def cov (z : Z4) : X 4 := Ray.cov (tensor G.g z.1) 0 z.2

def inv (x : X 4) : Ten ℝ := invTen (G.g x)

def speed (z : Z4) : ℝ := Raw.mv (G.inv z.1) (G.cov z) 0

/-- Partner null covector, chosen in the span of `cov` and dt. -/
def partner (z : Z4) : X 4 := timePartner (G.inv z.1) (G.cov z)

/-- Hamiltonian flow velocity (including unit time increment). -/
def path (z : Z4) : Z4 :=
  let v := Ray.rhs (tensor G.g) 0 (z.1 0) (X.tail z.1, z.2)
  (X.cons 1 v.1, v.2)

def D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Z4 → E) (z : Z4) : E :=
  fderiv ℝ f z (G.path z)

def flux (z : Z4) : ℝ :=
  Real.sqrt (Real.sqrt |(tensor G.g z.1).det| * G.speed z)

/-- Eulerian spatial frequency. -/
def eu (z : Z4) : X 3 :=
  X.tail ((G.j z.1).inv.tp.mv (G.cov z))

def rotated (m : Mat 4) (p : X 3) (θ : ℝ) : Basis2 ℝ :=
  let y := Cyl.screenY m p
  let w := Cyl.screenZ m p
  ![Real.cos θ • y + Real.sin θ • w,
    -(Real.sin θ) • y + Real.cos θ • w]

/-- Screen vectors in current coordinates, by change of coordinates
to Eulerian (metric pullback by A) and back. -/
def axes (z : Z4) : Basis2 ℝ :=
  let A := (G.j z.1).inv
  fun i => A.mv (rotated ((tensor G.g z.1).pull A) (G.eu z) (G.θ z.1) i)

/-- Point conditions. -/
structure Good (z : Z4) : Prop where
  metric : Temporal (tensor G.g z.1)
  det : (G.j z.1).det ≠ 0
  time : G.j z.1 0 = dtCov
  cone : 0 < n z
  euler : G.eu z 0 < 0

/-- Null splitting, degree zero (columns: `split`; inverse: `merge`). -/
def components (z : Z4) (h : Ten ℝ) : BIndex → ℝ :=
  BIndex.build
    ((n z)⁻¹ • Raw.symC (G.inv z.1) (G.cov z) h)
    (Raw.readTT (G.axes z) h)
    (n z • Raw.readX (G.inv z.1) (G.cov z) (G.partner z) h)

def lift (z : Z4) (u : BIndex → ℝ) : Ten ℝ :=
  n z • Raw.liftC (G.g z.1) (G.inv z.1) (G.cov z) (G.partner z) (u ∘ BIndex.c) +
    Raw.liftTT (G.g z.1) (G.axes z) (u ∘ BIndex.y) +
    (n z)⁻¹ • Raw.symJ (G.g z.1) (G.cov z) (u ∘ BIndex.x)

def split (z : Z4) : Matrix BIndex IdS ℝ := columns (G.components z)

def merge (z : Z4) : Matrix IdS BIndex ℝ := columns (G.lift z)

/-- Principal coordinates, order one-half. -/
def topB (z : Z4) : Matrix BIndex IdS ℝ := G.flux z • G.split z

def topLift (z : Z4) : Matrix IdS BIndex ℝ := (G.flux z)⁻¹ • G.merge z

/-! ## Transport -/

/-- Scalar rate induced by variation of physical scale along ray. -/
def gain (z : Z4) : ℝ :=
  -(Raw.z (G.fr.a z.1) ⬝ᵥ (G.path z).1)

/-- Log rate of longitudinal frequency. -/
def nRate (z : Z4) : ℝ := G.D n z / n z

/-- Spin rate in our axes. -/
def spin (z : Z4) : ℝ :=
  Raw.spin (G.g z.1) (G.inv z.1) (grad4 G.g z.1) (G.cov z)
    (G.axes z) (G.speed z • G.D G.axes z) / G.speed z

/-- Action drift in displacement coordinates. -/
def drift (z : Z4) : Matrix IdS IdS ℝ :=
  (G.speed z)⁻¹ • columns
    (Raw.eDrift (G.g z.1) (G.inv z.1) (grad4 G.g z.1) (G.fr.a z.1) (G.cov z))

/-- Weyl order-zero generator in branch coordinates. -/
def turn (z : Z4) : Matrix BIndex BIndex ℝ :=
  G.gain z • 1 + (G.split z * G.drift z + G.D G.split z) * G.merge z

/-- Constraint diagonal block. -/
def turnC (z : Z4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (G.gain z - G.nRate z) • 1 + (G.speed z)⁻¹ • columns
    (Raw.cDrift (G.g z.1) (G.inv z.1) (G.fr.a z.1) (G.fr.C G.g z.1) (G.cov z))

/-- Infinitesimal scalar and spin action on two polarizations. -/
def pol (a ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • 1 + columns (Raw.ttDrift ω)

/-- Physical diagonal block. -/
def turnY (z : Z4) : Matrix (Fin 2) (Fin 2) ℝ :=
  pol (G.gain z) (G.spin z)

/-- Gauge diagonal block. -/
def turnX (z : Z4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (G.gain z + G.nRate z) • 1 + (G.speed z)⁻¹ • columns
    (Raw.xDrift (G.inv z.1) (G.fr.a z.1) (G.fr.C G.g z.1) (G.cov z))

def div (z : Z4) : ℝ :=
  ∑ i, pd (.inl i.succ) (pd (.inr i) G.ham) z

/-- Left (rather than Weyl) order-zero term. -/
def turnLeft (z : Z4) : Matrix BIndex BIndex ℝ :=
  G.turn z - (G.div z / 2) • 1

/-! ## Finite-jet factorization conventions -/

/-- Point data for the splitting. -/
abbrev Optic := Ten ℝ × Mat 4 × ℝ

/-- Complete point data. -/
abbrev Film := Optic × Aux ℝ × ℝ × Ten ℝ

def optic (x : X 4) : Optic := (G.g x, G.j x, G.θ x)

def film (x : X 4) : Film :=
  (G.optic x, G.fr.a x, G.fr.lam x, G.fr.f x)

def ofFilm (f : X 4 → Film) : Glass where
  g x := (f x).1.1
  j x := (f x).1.2.1
  θ x := (f x).1.2.2
  fr := ⟨fun x => (f x).2.1, fun x => (f x).2.2.1, fun x => (f x).2.2.2⟩

open Topology

/-- Point conditions plus first-order regularity of the optic and local row condition. -/
structure Reg (z : Z4) : Prop extends G.Good z where
  reg : CAt 1 G.optic z.1
  row : ∀ᶠ x in 𝓝 z.1, G.j x 0 = dtCov

abbrev View := Optic × X 3

/-- Besides optic value and momentum, first derivatives and first-order setting. -/
abbrev FilmJet := View × Four Optic × Aux ℝ

def view (z : Z4) : View := (G.optic z.1, z.2)

def jet (z : Z4) : FilmJet := (G.view z, grad4 G.optic z.1, G.fr.a z.1)

def blank (s : Optic) : Glass := ofFilm (fun _ => (s, 0))

def good (v : View) : Prop := (blank v.1).Good (0, v.2)

def localJet (s : FilmJet) : Glass :=
  ofFilm fun x => (s.1.1 + ∑ i, x i • s.2.1 i, s.2.2, 0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointFn (f : Glass → Z4 → E) (s : View) := f (blank s.1) (0, s.2)

def jetFn (f : Glass → Z4 → E) (s : FilmJet) := f (localJet s) (0, s.1.2)

/-- Factors through the optic data and momentum, smoothly at good data,
with homogeneity in momentum of specified degree. -/
structure OfPoint (w : ℝ) (f : Glass → Z4 → E) : Prop where
  raw {G : Glass} {z : Z4} : f G z = pointFn f (G.view z)
  reg {s : View} : good s → CAt ⊤ (pointFn f) s
  dil {G : Glass} {z : Z4} : G.Good z → ∀ {t : ℝ}, 0 < t →
    f G (z.1, t • z.2) = (t ^ w) • f G z

/-- At regular data, factorization of a transport quantity through first-order jet data,
with homogeneity in momentum of specified degree. Factoring function is smooth, linear in
the positive-order inputs. -/
structure OfJet (w : ℝ) (f : Glass → Z4 → E) : Prop where
  eq {G : Glass} {z : Z4} : G.Reg z → f G z = jetFn f (G.jet z)
  reg {s : FilmJet} : good s.1 → CAt ⊤ (jetFn f) s
  linear {s : View} : good s → IsLinearMap ℝ (fun d => jetFn f (s, d))
  dil {G : Glass} {z : Z4} : G.Reg z → ∀ {t : ℝ}, 0 < t →
    f G (z.1, t • z.2) = (t ^ w) • f G z

end Glass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
