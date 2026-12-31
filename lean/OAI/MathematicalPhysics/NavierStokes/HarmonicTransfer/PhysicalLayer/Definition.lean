module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Representatives

/-!
# Returning a layer to physical space

For Paper II (§A4, §A16). The input geometry is given by an unwrapped chart
for a moving layer on a closed meridian. The chart need not be material.
We can include a passive parameter for variations. Any consistent system of
units (slot or terminal) can be used.

The bottom/top of the layer are the two faces (`faces`). Require the chart on
an open slab, embedded modulo periods even through the faces. Its signed
Jacobian is the volume density, possibly negative depending on orientation.
For periodicity we only ask for the one-step identities. The verification
joins a layer to an exterior vacuum by deriving agreement of velocity jets
across the faces.

We carry out the return in
the same Col (nearly-internal) calculus as the construction: e.g. "agrees to
all orders" as an identity of all standard-order derivatives. This includes
gluing back to a *single* representative class in physical space.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter
open Analysis.AsymptoticField
open scoped Topology Matrix

variable [Scale]

/-- ((time, parameter), (meridian, angle, height)). In physical space the
last triple is the Cartesian position instead. -/
abbrev Spot := (𝓡 × 𝓡) × AsymptoticVector3

/-- Unit time. -/
def dt : Spot := ((1, 0), 0)
def ax (i : Fin 3) : Spot := (0, asymptoticUnitVec i)

variable {E : Type}

/-- The chart and its ranges. -/
structure Slab where
  top : 𝓡
  levels : Set 𝓡
  period : 𝓡
  base : Set (𝓡 × 𝓡)
  Y : Spot → AsymptoticVector3

namespace Slab

variable (M : Slab)

def world : Set Spot := M.base ×ˢ univ
def strip (D : Set 𝓡) : Set Spot := M.base ×ˢ {x | x 2 ∈ D}
def full := M.strip M.levels
def film := M.strip (Icc 0 M.top)
def inside := M.strip (Ioo 0 M.top)
def faces := M.strip {0, M.top}

/-- Map to physical space. -/
def place (s : Spot) : Spot := (s.1, M.Y s)
/-- Image of the closed film. -/
def wet : Set Spot := M.place '' M.film
/-- Complement of the open film. -/
def vacuum : Set Spot := M.world \ (M.place '' M.inside)

/-- Film, chart slice (at any point of the base). -/
def sleeve := {x : AsymptoticVector3 | x 2 ∈ Icc 0 M.top}

/-- Film, physical-space slice. -/
def shell (μ t : 𝓡) : Set AsymptoticVector3 := {x | ((t, μ), x) ∈ M.wet}

def J (s : Spot) : 𝓡 :=
  (jacobianWithin univ (fun x ↦ M.Y (s.1, x)) s.2).det

structure Deck (x : AsymptoticVector3) : Prop where
  meridian : x 0 / M.period ∈ cInt
  angle : x 1 / (2 * cpi) ∈ cInt
  height : x 2 = 0

def dx : Spot := (0, M.period • asymptoticUnitVec 0)
def da : Spot := (0, (2 * cpi) • asymptoticUnitVec 1)

structure Periodic (f : Spot → E) : Prop where
  meridian : ∀ s ∈ M.full, f (s + M.dx) = f s
  angle : ∀ s ∈ M.full, f (s + da) = f s

variable {M}

theorem interiorFilm : M.inside ⊆ M.film := fun _ hs => ⟨hs.1, Ioo_subset_Icc_self hs.2⟩

theorem mem_wet {p x} : (p, x) ∈ M.wet ↔ ∃ z, (p, z) ∈ M.film ∧ M.Y (p, z) = x := by
  constructor
  · rintro ⟨⟨q, z⟩, hz, he⟩
    obtain ⟨rfl, hy⟩ := Prod.mk.inj he
    exact ⟨z, hz, hy⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(p, z), hz, rfl⟩

theorem mem_shell {μ t x} :
    x ∈ M.shell μ t ↔ ∃ z, ((t, μ), z) ∈ M.film ∧ M.Y ((t, μ), z) = x := mem_wet

theorem vacuum_of_outside {s : Spot} (hs : s.1 ∈ M.base) (hx : s ∉ M.wet) :
    s ∈ M.vacuum :=
  ⟨⟨hs, trivial⟩, fun h => hx (image_mono interiorFilm h)⟩

end Slab

structure Atlas (M : Slab) : Prop where
  top_pos : 0 < M.top
  period_pos : 0 < M.period
  levels_open : IsOpen M.levels
  cover : Icc 0 M.top ⊆ M.levels
  base_open : IsOpen M.base
  regular : RegularOn M.Y M.full
  nonsingular : ∀ s ∈ M.full, M.J s ≠ 0
  periodic : M.Periodic M.Y
  embedded : ∀ ⦃t x y⦄, (t, x) ∈ M.full → (t, y) ∈ M.full → M.Y (t, x) = M.Y (t, y) →
    M.Deck (x - y)

namespace Atlas

open Slab

variable {M : Slab} {s : Spot} (h : Atlas M)
include h

theorem placement {r} (hr : r ∈ M.full) (hs : s ∈ M.full)
    (he : M.place r = M.place s) :
    r.1 = s.1 ∧ M.Deck (r.2 - s.2) := by
  rcases r; rcases s
  obtain ⟨rfl, he'⟩ := Prod.mk.inj he
  exact ⟨rfl, h.embedded hr hs he'⟩

theorem filmFull : M.film ⊆ M.full := fun _ hs => ⟨hs.1, h.cover hs.2⟩

theorem insideFull : M.inside ⊆ M.full := interiorFilm.trans h.filmFull

theorem facesFilm : M.faces ⊆ M.film := by
  rintro s ⟨hs, hf⟩
  refine ⟨hs, ?_⟩
  change s.2 2 ∈ Icc 0 M.top
  rcases show s.2 2 = 0 ∨ s.2 2 = M.top from hf with h' | h' <;>
    simp [h', h.top_pos.le]

theorem facesFull : M.faces ⊆ M.full := h.facesFilm.trans h.filmFull

theorem stripOpen {D} (hd : IsOpen D) : IsOpen (M.strip D) :=
  h.base_open.prod (hd.preimage
    (show Continuous (fun x : AsymptoticVector3 => x 2) from continuous_apply 2))

theorem fullOpen : IsOpen M.full := h.stripOpen h.levels_open

theorem insideOpen : IsOpen M.inside := h.stripOpen isOpen_Ioo

theorem vac_iff (hs : s ∈ M.full) :
    M.place s ∈ M.vacuum ↔ s ∉ M.inside := by
  constructor
  · exact fun hv hi => hv.2 ⟨s, hi, rfl⟩
  · refine fun hi => ⟨⟨hs.1, trivial⟩, ?_⟩
    rintro ⟨r, hr, he⟩
    have hz : r.2 2 = s.2 2 := sub_eq_zero.mp
      (h.placement (h.insideFull hr) hs he).2.height
    exact hi ⟨hs.1, (show s.2 2 ∈ Ioo _ _ from hz ▸ hr.2)⟩

theorem seam_iff (hs : s ∈ M.film) :
    M.place s ∈ M.vacuum ↔ s ∈ M.faces := by
  rw [h.vac_iff (h.filmFull hs)]
  simp only [inside, faces, strip, mem_prod, hs.1, true_and, mem_ofPred, mem_Ioo,
    mem_insert_iff, mem_singleton_iff]
  obtain ⟨hl, hr⟩ := hs.2
  constructor
  · intro h
    rcases lt_or_eq_of_le hl with hg | he
    · exact .inr (hr.eq_or_lt.resolve_right (fun hlt => h ⟨hg, hlt⟩))
    · exact .inl he.symm
  · rintro (he | he) <;> simp [he]

theorem vac_face (hs : s ∈ M.faces) : M.place s ∈ M.vacuum :=
  (h.seam_iff (h.facesFilm hs)).mpr hs

end Atlas

/-! ### Mechanical data -/

/-- Mechanical data. The incident field `H` in physical space. Outside the film any regular
extension is fine; it need only be harmonic in the film. `bVac` in physical
space excludes `H`, but in chart coordinates we refer to
the total velocity. Namely, `v` is the particle velocity in chart coordinates,
so physical velocity is `V`, the material derivative of the chart map `Y`.
`coeff` is a scalar coefficient of the force (may vary
in time and parameter). `w` is the transported angular tangent
*before* cutting off. `a` the root of the material weight, `cut` a separate cutoff to
make the string field compactly supported. The pressure may absorb any
time-only gauge (no condition of matching absolute pressures). -/
structure Trial extends Slab where
  H : Spot → AsymptoticVector3
  bVac : Spot → AsymptoticVector3
  coeff : (𝓡 × 𝓡) → 𝓡
  v : Spot → AsymptoticVector3
  p : Spot → 𝓡
  w : Spot → AsymptoticVector3
  a : 𝓡 → 𝓡
  cut : 𝓡 → 𝓡

/-- Direction of a nonzero vector (returns zero at zero). -/
def unitVec (x : AsymptoticVector3) := (csqrt (x ⬝ᵥ x))⁻¹ • x

def divX (f : Spot → AsymptoticVector3) (s : Spot) :=
  cdiv univ (fun x ↦ f (s.1, x)) s.2

def curlX (f : Spot → AsymptoticVector3) (s : Spot) :=
  ccurl univ (fun x ↦ f (s.1, x)) s.2

def HarmonicAt (f : Spot → AsymptoticVector3) (s : Spot) :=
  divX f s = 0 ∧ curlX f s = 0

namespace Trial
variable (T : Trial)

def D [NormedAddCommGroup E] [NormedSpace 𝓡 E] (f : Spot → E) (s : Spot) :=
  dirDerivWithin univ ((1, 0), T.v s) f s

def V := T.D T.Y

def Vvac (s : Spot) := T.bVac s + T.H s

def strand (s : Spot) :=
  dirDerivWithin univ (0, T.w s) T.Y s

def tension (s : Spot) :=
  (T.a (s.2 2) ^ 2) • dirDerivWithin univ (0, T.w s) (unitVec ∘ T.strand) s

structure EquationsAt (s : Spot) : Prop where
  /-- Divergence zero. -/
  continuity : T.D T.J s + (divX T.v s) * T.J s = 0
  /-- Euler, tested against chart tangents. -/
  momentum : ∀ i, (T.D T.V s - T.coeff s.1 • T.tension s) ⬝ᵥ dirDerivWithin univ (ax i) T.Y s +
    dirDerivWithin univ (ax i) T.p s = 0
  /-- Frozen-in angular tangent. -/
  transported : T.D T.w s = dirDerivWithin univ (0, T.w s) T.v s
  weight : T.v s 2 * dirDerivWithin univ 1 T.a (s.2 2) = 0
  cutoff : T.v s 2 * dirDerivWithin univ 1 T.cut (s.2 2) = 0

end Trial

/-- Regularity, periodicity, equations of motion in the film. -/
structure Interior (T : Trial) : Prop extends Atlas T.toSlab where
  vReg : RegularOn T.v T.full
  pReg : RegularOn T.p T.full
  wReg : RegularOn T.w T.full
  vPeriodic : T.Periodic T.v
  wPeriodic : T.Periodic T.w
  equations : ∀ s ∈ T.film, T.EquationsAt s
  aReg : RegularOn T.a T.levels
  cutReg : RegularOn T.cut T.levels
  buffer : ∀ z ∈ T.levels, T.a z ≠ 0 → T.cut z = 1
  edge : ∀ z ∈ ({0, T.top} : Set 𝓡), ∀ᶠ w in 𝓝 z, T.cut w = 0
  coeffReg : RegularOn T.coeff T.base

/-- Also conditions on the incident and vacuum fields. -/
structure Scene (T : Trial) : Prop extends Interior T where
  incidentReg : RegularOn T.H T.world
  incident : ∀ s ∈ T.film, HarmonicAt T.H (T.place s)
  vacuumReg : ∃ S, IsOpen S ∧ T.vacuum ⊆ S ∧ RegularOn T.bVac S
  vacuum : ∀ s ∈ T.vacuum, HarmonicAt T.bVac s
  decay : ∀ t ∈ T.base, Tendsto (fun x ↦ T.bVac (t, x)) (Bornology.cobounded _) (𝓝 0)

/-- Irrotationality, tested in chart coordinates. -/
def Trial.ClosedAt (T : Trial) (s : Spot) : Prop :=
  ∀ i j, dirDerivWithin univ (ax i) T.V s ⬝ᵥ dirDerivWithin univ (ax j) T.Y s =
    dirDerivWithin univ (ax j) T.V s ⬝ᵥ dirDerivWithin univ (ax i) T.Y s

structure Sewn (T : Trial) : Prop where
  agrees : ∀ s ∈ T.faces, T.V s = T.Vvac (T.place s)
  closed : ∀ s ∈ T.faces, ∀ᶠ z in 𝓝 s, z ∈ T.inside → T.ClosedAt z

/-- First verification criterion. Suited to axisymmetric flows where
velocity agreement at the faces is already known and `w` is simply angular.
Does not require a material label for each parcel of the fluid. -/
structure Direct (T : Trial) : Prop extends Scene T, Sewn T where
  angular : ∀ s ∈ T.film, T.w s = asymptoticUnitVec 1
  symmetric : ∀ s ∈ T.film, dirDerivWithin univ (ax 1) T.J s = 0

structure Trial.HasForward (T : Trial) (t₀ : 𝓡) (F : Spot → AsymptoticVector3) : Prop where
  regular : RegularOn F T.full
  maps : ∀ s ∈ T.film, (s.1, F s) ∈ T.film
  boundary : ∀ s ∈ T.faces, (s.1, F s) ∈ T.faces
  periods : T.Periodic (fun s ↦ F s - s.2)
  start : ∀ s ∈ T.full, s.1.1 = t₀ → F s = s.2
  speed : ∀ s ∈ T.full, dirDerivWithin univ dt F s = T.v (s.1, F s)
  covers : ∀ s ∈ T.film, ∃ x, (s.1, x) ∈ T.film ∧ F (s.1, x) = s.2

/-- Second verification criterion. A flow chart carries the film to itself and
the faces into the faces. Launch occurs at `t₀`. Instead of velocity agreement
at the faces, impose kinematic and dynamic conditions and launch compatibility.
The dynamic condition expresses the equality of tangential *pressure
gradients*, via vacuum acceleration. -/
structure Dynamic (T : Trial) (t₀ : 𝓡) : Prop extends Scene T where
  interval : ∀ p ∈ T.base, ∀ t ∈ uIcc t₀ p.1, (t, p.2) ∈ T.base
  forward : ∃ F, T.HasForward t₀ F
  angular : ∀ s ∈ T.film, s.1.1 = t₀ → T.w s = asymptoticUnitVec 1
  symmetric : ∀ s ∈ T.film, s.1.1 = t₀ → dirDerivWithin univ (ax 1) T.J s = 0
  agrees : ∀ s ∈ T.faces, s.1.1 = t₀ → T.V s = T.Vvac (T.place s)
  closed : ∀ s ∈ T.faces, s.1.1 = t₀ →
    ∀ᶠ z in 𝓝 s, z ∈ T.inside → z.1.1 = t₀ → T.ClosedAt z
  kinematic : ∀ s ∈ T.faces, ∃ h : AsymptoticVector3, h 2 = 0 ∧
    T.V s - T.Vvac (T.place s) = dirDerivWithin univ (0, h) T.Y s
  dynamic : ∀ s ∈ T.faces, ∀ i ≠ 2,
    dirDerivWithin univ ((1, 0), T.Vvac (T.place s)) T.Vvac
      (T.place s) ⬝ᵥ dirDerivWithin univ (ax i) T.Y s +
      dirDerivWithin univ (ax i) T.p s = 0

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
