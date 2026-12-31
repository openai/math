module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Folio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Circular

/-!
# URI payout display for remote Era seats
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable {shape : Script}
variable (D : Daylight S) (ask : Terrain l (fun _ => a) → shape.Request)
variable (d : Oasis.Dial l a) (ρ : ℝ)
variable (K : Career s U W) (r : Mission.Run W o l (fun _ => a))
variable (t : Terrain l (fun _ => a))

def Bundle (Q : StripPair l U (gloss K)) : Prop :=
  (origin d ρ).Pages K r (level d) Q.x Q.y

/-- URI guarantees at a given station, booking, and root receipt claim `Claim`.
`t` is the terrain predicted (climate at the appointment). -/
structure Display (fee : Qty → ℝ) (Claim : Recipe U (gloss K) (Plaque S) → Prop) : Prop where
  exists_bundle : ∃ Q, Bundle d ρ K r Q
  left {Q} : Bundle d ρ K r Q → Tiled (origin d ρ) K.m (level d).left Q.x
  right {Q} : Bundle d ρ K r Q → Tiled (origin d ρ) K.m (level d).right Q.y
  base {Q R} : Bundle d ρ K r Q → Claim R →
    Q.BaseAt (origin d ρ) (level d) K.m R
  quota {Q R} : Bundle d ρ K r Q → Claim R →
    ∀ (fc : Col → S.clock.Color) (z : S.Timbre o.p) (h : ℝ),
      (∀ c ∈ d.pair.face, t.colors c = fc c) →
      TagSynch h (t.venue.tag d.pair.x) z →
      (circular o D ask d ρ fc z).Quota (origin d ρ) (level d) K.m
        (fun q => Almanac.budget (fee q)) Q h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
