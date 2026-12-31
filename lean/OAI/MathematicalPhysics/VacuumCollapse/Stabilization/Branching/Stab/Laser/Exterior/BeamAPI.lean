module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamSolver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Radio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserGlobalKBouquet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Beams for the laser campaign

Contracts for the fast part of the exterior expansion (Hl; [V] K):

* `BeamDecoderAPI`: decoding, estimates (including the indicial
  gain in the linear equation terms), echo and incoming tail.
* `Sprig`, `BeamSolverAPI`: leading data and matching-game solvers.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped ContDiff Real
open scoped SmoothBranching.FastInstances

set_option genInjectivity false
set_option genSizeOf false

namespace Board

variable {θ : Turf} (B : Board θ)

def limitsOf (f : FlashRaw B.count) : B.Limits :=
  fun i l => l.1 + f.1.2 i l

section
variable (φ : Scalar)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set X)

/-- Conclusions for base decoding at amplitude one. -/
structure Flashes (l : Hy (X → Lilt θ)) (f : Hy (X → FlashRaw B.count)) : Prop where
  spark : B.Spark U l (fun p => B.reveal φ (l p) (f p))
  hears {p : Hy X} : Ev (p ∈ U) →
    B.Hears (B.limitsOf (f p)) (f p).2.2
      ((B.reveal φ (l p) (f p)).φ ∘ (l p).Y)
      ((B.reveal φ (l p) (f p)).amp ∘ (l p).YA)
      (B.stem (l p)).J
  shine (s : ℝ) : 0 < s →
    (B.flashRaw false false 1).FamilyOk .base 1 U (fun p _ => f p) →
    Ev (∀ p ∈ U, B.Shine s (l p) (B.reveal φ (l p) (f p)))

/-- Conclusions for tangent decoding.
`w` and `dw` here will be the base and tangent decoded waves. -/
structure FlashPair (pin silent : Bool) (z : Hy ℂ)
    (l : Hy (X → Lilt θ)) (dl : Hy (X → Duo (Lilt θ)))
    (f : Hy (X → FlashRaw B.count)) (df : Hy (X → Duo (FlashRaw B.count)))
    (w : Hy (X → Wave)) (dw : Hy (X → Duo Wave)) : Prop where
  spark : B.SparkPair z U l dl w dw
  comet (i) : B.Comet z U (fun p => ⟨l p, w p⟩) (fun p => ⟨dl p i, dw p i⟩)
  frequency (i) : B.Frequency U (fun p => (df p i).1.2)
  pinned : pin = true → Ev (∀ p ∈ U, ∀ i, (df p i).1.2 = 0)
  hears {p : Hy X} : Ev (p ∈ U) → silent = true → ∀ i,
    B.HearsPair z (df p i).1.2 (f p).2.2
      ((l p).follow (dl p i) (w p).φ (dw p i).φ)
      ((l p).followA (dl p i) (w p).amp (dw p i).amp)
      ((B.stem (l p)).dJ (B.dStem (dl p i)))
  shine (s : ℝ) : 0 < s →
    (B.flashRaw false false 1).FamilyOk .base 1 U (fun p _ => f p) →
    (B.flashRaw pin silent z).FamilyOk .base 1 U df →
    Ev (∀ p ∈ U, ∀ i, B.Shine s (l p) (dw p i))

end

variable [Cusp.Engine]

structure Decodes (φ : Scalar) : Prop where
  base {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {l : Hy (X → Lilt θ)} {f : Hy (X → FlashRaw B.count)} :
    IsOpen U → B.Medium U l →
    (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p) →
    B.Flashes φ U l f
  pair {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {pin silent : Bool} {z : Hy ℂ}
    {l : Hy (X → Lilt θ)} {dl : Hy (X → Duo (Lilt θ))}
    {f : Hy (X → FlashRaw B.count)} {df : Hy (X → Duo (FlashRaw B.count))} :
    IsOpen U → B.Allowed pin z → B.Medium U l → B.MediumPair z U l dl →
    (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p) →
    (B.weakFlash pin silent z).FamilyOk .base 1 U df →
    B.FlashPair U pin silent z l dl f df
      (fun p => B.reveal φ (l p) (f p))
      (fun p i => B.dReveal φ (l p) (dl p i) (f p) (df p i))
  radio {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {A} {f : Hy (X → FlashRaw B.count)} :
    (B.weakFlash false false 1).FamilyOk .base A U (fun p _ => f p) →
    A ≺ 1 →
    B.Radio U (fun p => B.limitsOf (f p)) (fun p => (f p).2.2)

end Board

class Sprig [Port.Control.Base] [Keys] where
  data : ∀ e : Cal.Env, Hy (Cue e →ₗ[ℝ] AmpRaw (Port.Control.Base.count e))

open Ray.Layout Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

variable [Requested] [Keys] [Album.Base] [Port.Control.Base]
variable [Layout] [Plan] [Mount] [Suit]

class BeamDecoderAPI [Cusp.Engine] : Prop where
  decodes {e} : Requested.valid e → (board e).Decodes (Suit.beam e).φ

class BeamSolverAPI [Tracks] [Sprig] [Bouquet] : Prop where
  beams {e} : Requested.valid e → {p : Hy (Cue e)} → Limited p →
    (board e).Beams (Port.Control.Base.show0 e) (Suit.beam e).φ
      (fun i => Port.Control.Base.level e i p.1 • Bouquet.seed e i)
      (Sprig.data e p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
