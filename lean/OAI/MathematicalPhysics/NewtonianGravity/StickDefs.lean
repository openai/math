module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs

/-!
# Triple and sticking coordinates

Paper III (§ on coordinates and reference data), also used by Paper I.

During an encounter, separate three labels (the triple); lump these at their center
of mass and use sticking coordinates for this center and the exterior sites. Couple
these exterior variables with any split of the internal triple. By convention:
* Masses, full particle state, triple phase point, time and energies are all in
  **encounter units**. In particular, the triple has not been renormalized to mass one
  here; use `Triple.Scale` separately for triple units.
* Only the sticking coordinates have flight units: their positions have been multiplied
  by `ε = 1/L`, their momenta are unchanged. Thus their symplectic form takes factor
  `L` and their Poisson tensor factor `ε`. Use `ε` as parameter (not L), including zero
  in analytic arguments.
* At ε > 0 on the regular domain, the centered Hamiltonian decomposes as
  `H_triple + Ho(y) + ε R(ε Id,q,y)`, where the triple particle offsets q are recovered
  from the internal Jacobi vectors.

`StickIdx.tide` extends this Hamiltonian in two ways to study the effect of interaction:
matrix `U` in place of `ε Id`, and dynamical coefficient `δ` in place of the multiplier `ε`
outside `R`. The resulting synthetic system on `TidePt` allows analytic variation about
isolated passages (with the appropriate clearance); δ stays constant, and minus the
change in its conjugate momentum gives the integral of `R`.

`StickIdx.remote` uses `X = σ x` for the outer triple position and tidal matrix `σ U`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM

open ContinuousLinearMap

variable {ι κ : Type} {d : ℕ}

/-- Layout of an encounter. `ι`: all body labels; `κ`: indexes exterior-to-triple bodies.
There are also station labels `Option κ`: base station is `none`, leaves `some`.
In sticking coordinates, the triple occupies station `visit`. -/
structure StickIdx (ι κ : Type) where
  lab : (Fin 3 ⊕ κ) ≃ ι
  visit : Option κ

namespace StickIdx

variable (I : StickIdx ι κ)

def body (a : Fin 3) : ι := I.lab (.inl a)
def ext (j : κ) : ι := I.lab (.inr j)

/-- Sends none (merged triple), some j (exterior j) to their respective station labels. -/
def station : Option κ ≃ Option κ := Y.swap I.visit

/-- Combine data of merged triple and exteriors into a station array. -/
def stations {α : Type} (merged : α) (outer : κ → α) (j : Option κ) : α :=
  (I.station.symm j).elim merged outer

/-- Combine data for triple bodies and exteriors into a body array. -/
def bodies {α : Type} (t : Fin 3 → α) (outer : κ → α) (i : ι) : α :=
  Sum.elim t outer (I.lab.symm i)

def triple (m : Mass ι) : Triple.M := m ∘ I.body
def M (m : Mass ι) : ℝ := (I.triple m).total
def unitMass (m : Mass ι) : Triple.M := (I.M m)⁻¹ • I.triple m

def site (m : Mass ι) : Mass (Option κ) :=
  I.stations (I.M m) (m ∘ I.ext)

/-- Triple units with velocity `c`. -/
def units (m : Mass ι) (c : ℝ) : Triple.Scale := (I.M m, c)

/-- Restrict to triple bodies. -/
def sub : Config ι d →L[ℝ] Config (Fin 3) d :=
  pi fun a => proj (I.body a)

/-- Lump triple at its center, preserving encounter units. -/
def lump (m : Mass ι) : Config ι d →L[ℝ] Config (Option κ) d :=
  pi (I.stations ((I.triple m).cm.comp I.sub) (fun j => proj (I.ext j)))

/-- Insert internal triple offsets into the full array, zero exterior. -/
def insert : Config (Fin 3) d →L[ℝ] Config ι d :=
  pi (I.bodies (fun a => proj a) (fun _ => 0))

/-- Broadcast station values, duplicating at triple. -/
def spread : Config (Option κ) d →L[ℝ] Config ι d :=
  pi (I.bodies (fun _ => proj I.visit) (fun j => proj (I.station (some j))))

/-- Read the triple and sticking data. -/
def read [Fintype κ] (s : Triple.Split) (m : Mass ι) (ε : ℝ) :
    Phase ι d →L[ℝ] (Triple.Pt d × Y κ d) :=
  ContinuousLinearMap.prod
    ((s.read (I.triple m)).comp (prodMap I.sub I.sub))
    ((Y.ofPhase (I.site m)).comp (prodMap (ε • I.lump m) (I.lump m)))

/-- Reconstruct a centered state. Inverse formulas require ε ≠ 0. -/
def write [Fintype κ] (s : Triple.Split) (m : Mass ι) (ε : ℝ) :
    (Triple.Pt d × Y κ d) →L[ℝ] Phase ι d :=
  ((prodMap I.insert I.insert).comp (s.write (I.triple m))).comp (fst ℝ _ _) +
  ((prodMap (ε⁻¹ • I.spread) I.spread).comp (Y.phase (I.site m))).comp (snd ℝ _ _)

def Ho [Fintype κ] (m : Mass ι) (ε : ℝ) (y : Y κ d) : ℝ := Y.H (I.site m) ε y

/-- Exterior position from triple center. -/
def D (j : κ) : Y κ d →L[ℝ] V d :=
  Y.gap (I.station (some j)) - Y.gap I.visit

/-- Tidal Hamiltonian term.
Each full exterior potential appears with a minus sign, adding back the monopole.
Dipoles cancel when `q` has center zero. -/
def R [Fintype κ] (m : Mass ι) (U : V d →L[ℝ] V d) (q : Config (Fin 3) d) (y : Y κ d) : ℝ :=
  ∑ j, m (I.ext j) *
    (I.M m / ‖I.D j y‖ - ∑ a, I.triple m a / ‖I.D j y - U (q a)‖)

/-- Clearance, including that of nominal sticking sites. -/
def Clear (U : V d →L[ℝ] V d) (q : Config (Fin 3) d) (y : Y κ d) : Prop :=
  y ∈ Y.dom κ d ∧ ∀ j a, I.D j y - U (q a) ≠ 0

end StickIdx

/-! ### Coupling and extended system -/

namespace RegSys

variable {α Z W : Type}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Attach an exterior system and add `F` to the Hamiltonian. -/
def couple (S : RegSys α d Z) (P : (W →L[ℝ] ℝ) →L[ℝ] W)
    (D : Set (Z × W)) (F : Z × W → ℝ) : RegSys α d (Z × W) where
  proj i := (S.proj i).comp (fst ℝ _ _)
  inj i := (inl ℝ _ _).comp (S.inj i)
  k := S.k
  dom := {z | z.1 ∈ S.dom ∧ z ∈ D}
  h0 z := S.h0 z.1 + F z
  pois := ContinuousLinearMap.prod
    (S.pois.comp ((compL ℝ Z (Z × W) ℝ).flip (inl ℝ _ _)))
    (P.comp ((compL ℝ W (Z × W) ℝ).flip (inr ℝ _ _)))

end RegSys

/-- Coupled phase space, extended by one pair `(δ,pδ)`. -/
abbrev TidePt (κ : Type) (d : ℕ) :=
  (Triple.Pt d × Y κ d) × (ℝ × ℝ)

namespace StickIdx

variable [Fintype κ]
variable (I : StickIdx ι κ)

/-- Common recipe for the compact (full) and remote systems. `pos` gives internal
particle offsets (multiplied by σ in the remote case). -/
def tideCore {α : Type} (m : Mass ι) (ε : ℝ) (U : V d →L[ℝ] V d)
    (S : RegSys α d (Triple.Pt d)) (pos : Triple.Q d →L[ℝ] Config (Fin 3) d) :
    RegSys α d (TidePt κ d) :=
  let S₀ := S.couple (ε • (Y.omega κ d).inverse) {z | z.2 ∈ Y.dom κ d}
    (fun z => I.Ho m ε z.2)
  S₀.couple (Symp.canon ℝ).inverse
    {w | I.Clear U (pos w.1.1.1) w.1.2}
    (fun w => w.2.1 * I.R m U (pos w.1.1.1) w.1.2)

/-- Extended system with the full triple. The physical slice has
`ε = L⁻¹`, `U = ε • id`, `δ = ε`. -/
def tide (s : Triple.Split) (m : Mass ι) (ε : ℝ) (U : V d →L[ℝ] V d) :
    RegSys Triple.Split d (TidePt κ d) :=
  I.tideCore m ε U (s.reg (I.triple m) d) (s.writeQ (I.triple m))

/-- Use remote triple coordinates and physical tidal matrix `σ U`. -/
def remote (s : Triple.Split) (m : Mass ι) (σ ε : ℝ) (U : V d →L[ℝ] V d) :
    RegSys Unit d (TidePt κ d) :=
  I.tideCore m ε U (s.remote (I.triple m) σ d) (s.remotePos (I.triple m) σ)

end StickIdx

variable (κ d) [Fintype κ]

/-- Form on internal and sticking variables, for `ε ≠ 0`. -/
def stickForm (ε : ℝ) : Symp.Bil (Triple.Pt d × Y κ d) :=
  Symp.prodForm (Triple.form d) (ε⁻¹ • Y.omega κ d)

def tideForm (ε : ℝ) : Symp.Bil (TidePt κ d) :=
  Symp.prodForm (stickForm κ d ε) (Symp.canon ℝ)

def remoteTideForm (σ ε : ℝ) : Symp.Bil (TidePt κ d) :=
  Symp.prodForm
    (Symp.prodForm (Triple.remoteForm σ d) (ε⁻¹ • Y.omega κ d))
    (Symp.canon ℝ)

end OAI.MathematicalPhysics.NewtonianGravity
