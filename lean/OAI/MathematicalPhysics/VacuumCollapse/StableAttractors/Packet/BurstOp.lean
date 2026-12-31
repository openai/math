module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstBirth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs

/-!
# Left symbol action on packet profiles

Used in PLine, for injection.

`cpOp` applies a symbol to a profile on a slice:
band-restricted Fourier synthesis, multiplying by the symbol
as in left quantization. The symbol is sampled in aligned phase
coordinates (not recentered); packet variables remain comoving.
`cpOpT` does this with time dependence.

We need the output still to be a profile. Hence the criteria
`SliceOK` (and `FlightOK` when acting on rolling profiles).
Crucially these include a Laurent-in-radius condition, which
enables a reduction to specific longitudinal multipliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)
open PS (Z3 Z4 Join)

variable [Epoch]

section
variable [Cur] {A E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommMonoid F] [SMul ℂ F] [Join A E F]

/-- Slice action. -/
def cpOp (b : Birth) (t : ℝ) (a : Z3 → A) (f : X 3 → E)
    (y : X 3) : F :=
  ∑ k ∈ b.parcel.band, Net.plane k y •
    Join.m (a (b.pos t y, b.freq t (Net.eta k))) (b.parcel.hear f k)

/-- Time-family action. -/
def cpOpT (b : Birth) (a : Z4 → A) (f : X 4 → E)
    (x : X 4) : F :=
  cpOp b (x 0) (fun z => a (X.cons (x 0) z.1, z.2))
    (fun y => f (X.cons (x 0) y)) (X.tail x)

end

open Ep (p)

/-- Flight depth range for the calculus. -/
def Air (b : ℋ Birth) (t : ℋ ℝ) : Prop :=
  K.Bd (-0.97 * p) (b.d t) ∧ K.Lo (-1.03 * p) (b.d t)

/-- Position slope. -/
def pslope : ℝ := 0.02 * Ep.α * Ep.p

def NearPos (x : ℋ (X 3)) : Prop :=
  K.Bd (-pslope) (x - Cyl.focus)

def NearFreq (b : ℋ Birth) (t : ℋ ℝ) (ξ : ℋ (X 3)) : Prop :=
  Ev (-ξ 0 / b.L t ∈ Set.Icc (0.88 : ℝ) 1.12) ∧
    K.Bd (0.84 * p) (X.tail ξ)

def cpCaps : ℋ (Fin 3 ⊕ Fin 3 → ℝ) :=
  Sum.elim (fun _ => K.val ^ pslope) (fun _ => K.val ^ (-0.90 * p))

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Laurent plot in axial frequency radius, near the central direction.

Fixed position x. Along each ray under consideration, allow the
test interval to be centered at axial frequency magnitude `r * b.L t`,
for some r within 4% of 1. Use Laurent polynomials in **half**
powers. -/
def RayPoly (b : ℋ Birth) (t : ℋ ℝ) (a : ℋ (Z3 → A)) (x : ℋ (X 3)) : Prop :=
  ∀ θ : ℋ (X 2), K.Bd (-0.5 * p) θ →
    ∃ r : ℋ ℝ, Ev (r ∈ Set.Icc (0.96 : ℝ) 1.04) ∧
      K.Plot .laur (fun u => a (x, (u * r * b.L t) • X.cons (-1) θ))

/-- Smooth symbol on a slice. -/
def SliceSym (b : ℋ Birth) (t : ℋ ℝ) (a : ℋ (Z3 → A)) (m : ℝ) : Prop :=
  ∀ x ξ : ℋ (X 3), NearPos x → NearFreq b t ξ →
    K.g.Sym ⊤ a (x, ξ) cpCaps (K.val ^ m)

/-- Symbol on a slice. -/
structure SliceOK (b : ℋ Birth) (t : ℋ ℝ) (a : ℋ (Z3 → A)) (m : ℝ) : Prop where
  sym : SliceSym b t a m
  radial (x : ℋ (X 3)) (_ : NearPos x) : RayPoly b t a x

def cpCapsT (b : ℋ Birth) (t : ℋ ℝ) : ℋ (Fin 4 ⊕ Fin 3 → ℝ) :=
  Sum.elim (X.cons fastT (fun _ => K.val ^ pslope)) (fun _ => fastT / b.L t)

/-- Conditions used for time-dependent symbols acting on rolling profiles
throughout a flight interval. -/
structure FlightOK (b : ℋ Birth) (t : ℋ ℝ) (a : ℋ (Z4 → A)) (m : ℝ) : Prop where
  sym (x ξ : ℋ (X 3)) (_ : NearPos x) (_ : NearFreq b t ξ) :
    K.g.Sym ⊤ a (X.cons t x, ξ) (cpCapsT b t) (K.val ^ m)
  radial (x : ℋ (X 3)) (_ : NearPos x) :
    RayPoly b t (fun z => a (X.cons t z.1, z.2)) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
