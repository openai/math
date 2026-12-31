module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera

/-!
# Capacity of a batch of URI pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Almanac

variable {B : Backdrop} [GenericKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (x y : ℕ)

/-- One lot put up for acquisition across camera campaigns. -/
structure Lot where
  μ : ℝ
  manifest : Manifest (z.banner x y) z.cradle μ

variable {z x y}

variable [VelocityKit.{0}] [Serre.Available.{0}]

/-- Batch URI acquisition guarantee. The last parameter is the
synchrony depth at which the guarantee kicks in. -/
structure Lot.Advertises (r : z.Lot x y) (t : S.Timbre o.p)
    (ε : ℝ) (Ω : Plaque S) (D : Finset (Pose l × Pose l)) (d : ℝ) : Prop where
  offers : ∀ i ∈ D, z.Offer Ω i.1 i.2
  pos : 0 < d
  sale {I : Type} {U : UFrame I} [U.CI]
      {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
      {P : Placard o (z.banner x y) T s} :
    z.Locked U x (venues T) →
    (∀ᶠ i in U.f, TagSynch d ((T i).venue.tag x) t) →
    P.Equipped U r.manifest → P.Invests U r.μ →
    ∀ W : I → ℝ, Tendsto W U.f atTop →
      (1-ε) * budget r.μ Ω ≤
        rk (D.sup fun i => P.couponW U W (z.ticket x y _ i.1 i.2))

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
