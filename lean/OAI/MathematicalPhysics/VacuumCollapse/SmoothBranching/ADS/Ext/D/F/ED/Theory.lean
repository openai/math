module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig

/-!
# Inversion of the projected linearized Einstein equations, hard lanes

Beyond slate inversion (including D sharp bounds), the offshell
inversion is needed in a variant with an independent glider-like
momentum, e.g., for extracting coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide Spool
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- Solve with modified momentum. -/
structure Mixer where
  solve (P : Chance.Covector) : Lane →ₗ[KC] Lane

section

variable (f : Gateway) (i : f.Stop) (A : Pair → K4) (n : ℕ) (ℓ : f.register.Label)

structure MiraInput (p : ℝ) (b : Lane) : Prop where
  mira : f.Mira i A
  cap : n ≤ f.c.wall
  allowed : f.pay.Allowed n ℓ
  d : ℓ.D ≠ 0
  e : ℓ.E = 0
  g : ℓ.G = 0
  lane : f.road.LaneAt n ℓ .glow b
  spot {q : Place} : b q ≠ 0 → Price f.c.glowWidth (q.2.1 - f.xSlot i)
  earn : Earn p b

def Steady (b : Lane) : Prop := ∀ u v z, b (u, z) = b (v, z)

def merged : Chance.Covector :=
  f.road.momentum ℓ + A ∘ Prod.snd

structure Shone (Λp : KC) (p : ℝ) (b h : Lane) : Prop where
  shape : MiraInput f i A n ℓ p h
  slice (q) : (gauge f.c true q).slice (h q)
  test (q) : (gauge f.c true q).test (f.c.lin Λp (merged f A ℓ) h q + b q) = 0
  steady : Steady b → Steady h

end

namespace Mixer

abbrev h (m : Mixer) (f : Gateway) (A : Pair → K4) (ℓ : f.register.Label) (b : Lane) :=
  m.solve (merged f A ℓ) b

structure Ready (m : Mixer) (f : Gateway) (Λp : KC) : Prop where
  shone {i A n ℓ p b} : MiraInput f i A n ℓ p b →
    Shone f i A n ℓ Λp p b (m.h f A ℓ b)
  arc {i} {A : K → Pair → K4} {n ℓ p} {b : K → Lane} :
    (∀ t ∈ delta, MiraInput f i (A t) n ℓ p (b t)) →
    (∀ z, Arc (fun t => A t z)) → (∀ q, Arc (fun t => b t q)) →
    ∀ q, Arc (fun t => m.h f (A t) ℓ (b t) q)
  family {T R : Type} [Reps T R] {U : Set T}
    {i : T → f.Stop} {A : T → Pair → K4} {n} {ℓ : T → f.register.Label} {p}
    {b : T → Lane} :
    (∀ t ∈ U, MiraInput f (i t) (A t) n (ℓ t) p (b t)) →
    LiftsOn (Function.uncurry A) (U ×ˢ Set.univ) →
    LiftsOn ℓ U →
    LiftsOn (Function.uncurry b) (U ×ˢ Set.univ) →
    LiftsOn (fun x => m.h f (A x.1) (ℓ x.1) (b x.1) x.2) (U ×ˢ Set.univ)

end Mixer

class Theory [Request] [Design] [Forecast] [Zoom] : Prop where
  slate {f : Gateway} : f.Usable → ∀ {Λp : KC}, Price 0 Λp → conj Λp = Λp →
    ∃ s : Slate f.road, s.Ready Λp
  sharp {f : Gateway} : f.Usable → ∀ {Λp}, Price 0 Λp → Sharp f Λp
  mix {f : Gateway} : f.Usable → ∀ {Λp}, Price 0 Λp → ∃ m : Mixer, m.Ready f Λp
  rings {f : Gateway} : f.Usable → Rings f.road
  ears {f : Gateway} : f.Usable → ∀ {n} {ℓ : f.register.Label} {b a}, ℓ.PureE →
    Input f.road ℓ n b a →
    Lifts (fun q => (gauge f.c false q).ears (mom f.road ℓ q) (rad f.road ℓ q) (b q))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED
