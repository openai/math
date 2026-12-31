module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstStage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra

/-!
# Packet representation of the incoming ribbon mode

Two presentations of negative-frequency data:
`Supple` envelopes on an initial cross-section,
and primitive `Put` messages in comoving space.
`Rollup` collects conversion estimates; see `Scroll`. Polarizations dealt with separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Packet Ribbon

variable [Epoch]

/-- Budget for the primitive packed message. -/
@[expose] public def freight : ℋ ℝ := H.val ^ Epoch.big 31_000_000

namespace Stitch

namespace Shear

/- Invert a global extension of (u,x) ↦ (z+u−P(u)·x, y+x) from the
portion relevant to the packet. -/

variable [Cur]

def W : ℝ := (RI ^ 2)⁻¹

def slope (s : Span) (σ : Seed) (u : ℝ) : X 2 :=
  Packet.Parcel.bell (u / (12 * s.r)) • σ.P u

def narrow (x : X 2) : X 2 := fun i =>
  Packet.Parcel.bell (x i / W) * x i

def slant (s : Span) (σ : Seed) (u : ℝ) (x : X 2) : ℝ :=
  slope s σ u ⬝ᵥ narrow x

def gap (s : Span) (σ : Seed) (z : X 3) (a : ℝ) : ℝ :=
  a - slant s σ ((z 0 - σ.z) + a) (X.tail z - σ.y)

def correction (s : Span) (σ : Seed) (z : X 3) : ℝ :=
  firstZero (-1) (gap s σ z)

def read (s : Span) (σ : Seed) (z : X 3) : X 3 :=
  X.cons ((z 0 - σ.z) + correction s σ z) (X.tail z - σ.y)

end Shear

/-- Phase normalized so negative-frequency modulation agrees along the
initial rulings in the portion relevant to the packet. -/
public def phase [Cur] (s : Span) (σ : Seed) : X 3 → ℝ :=
  fun z => -(Shear.read s σ z 0 / s.lam)

/-- Packet metadata from a ribbon seed. -/
@[expose] public def parcel [Cur] (s : Span) (σ : Seed) : Parcel where
  tone := s.lam⁻¹
  width := Real.log K.val
  ribbon := true
  label := (σ.label 0).1
  waist := s.ℓ
  phase := phase s σ

/-- Read the envelope, cut off and modulate. -/
def Shear.stamp [Cur] (s : Span) (σ : Seed) (env : CMsg) : CMsg :=
  fun z => cis (phase s σ z) • (parcel s σ).sealAt (env ∘ Shear.read s σ) z

/-- Convert a negative-frequency incoming envelope on this plane
into a packed (primitive) message. -/
public def wrap [Cur] (s : Span) (σ : Seed) (env : CMsg) : CMsg :=
  (parcel s σ).liftZ cfg.moments (Shear.stamp s σ env)

@[expose] public section

/-- Demodulate the top data induced by a message. -/
def unwrap (s : Span) (σ : Seed) (M : CMsg) : CMsg :=
  fun y => ph (y 0 / s.lam) •
    pds (List.replicate cfg.moments (0 : Fin 3)) M (plane (σ.label (y 0)) (X.tail y))

/-- Symbol estimate with rapid decay, for negative-frequency envelopes. -/
def Supple (s : ℋ Span) (f : ℋ CMsg) (a : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 3), let Y : ℋ (X 4) := Fin.snoc y s.lo
  Ev (s.Cross Y) → ∀ j : ℕ, K.g.Sym ⊤ f y (Fin.init (s.core RI))
    (a * (s.rc Y * s.rh Y) ^ j)

/-- A legitimate incoming packet. -/
structure Put (p : ℋ Parcel) (M : ℋ CMsg) (a : ℋ ℝ) : Prop where
  packed : Packed p M a
  caged : Ev (Function.support M ⊆ p.cage)

/-- The round trip recovers the envelope to arbitrary power accuracy. -/
structure Rollup (s : ℋ Span) (σ : ℋ Seed) : Prop where
  shape : Shape (parcel s σ)
  wrap_ok {f : ℋ CMsg} :
    Supple s f 1 →
    Ev (∀ y : X 3, s.r / 2 ≤ |y 0| → f y = 0) →
    Put (parcel s σ) (wrap s σ f) freight ∧
      ∀ b : ℝ, Supple s (unwrap s σ (wrap s σ f) - f) (K.val ^ b)
  reg {M : ℋ CMsg} {a : ℋ ℝ} :
    Put (parcel s σ) M a → ∀ n : ℕ, Ev (∀ y, CAt n M y)
  unwrap_ok {M : ℋ CMsg} {a : ℋ ℝ} :
    Put (parcel s σ) M a →
    Supple s (unwrap s σ M) (freight * a)

end

end Stitch

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
