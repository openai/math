module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight.Serve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.ReadsTatted.Token

/-!
# Booking a single

Identity wires pay by actual investiture. Swatches representing
Era redemption also give tatted readings for use in activation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Stereo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {d : Deck U} {j : ℚ}

variable (g : Delight W D)
include g

variable [U.CI] {P : Solo.Donor W} {t : Terrain P.l fun _ => a} {θ : Tune P.l a}
  {dress : P.Suit} {face : Face} {sched : Schedule S.clock} {δ : S.Leg → ℝ}

local notation "parcel" => P.single dress face t sched δ

theorem single {m} (s : (parcel).stay.Scene t θ j D)
    (k : (parcel).RankDeck θ.pair.face d m) :
    ∃ r, (parcel).stay.Booked t θ j U d m r ∧
      (((parcel).stay.role d m).series θ.pair).ReadsTatted
        (((parcel).stay.office t U).meeting θ j) (θ.high j).Wide := by
  have h := g.funds s k
  have m_reads : (((parcel).stay.role d m).series θ.pair).ReadsTatted
      (((parcel).stay.office t U).meeting θ j) (θ.high j).Wide := by
    intro buoy ok Ω
    obtain ⟨x,hx,t⟩ := primary_swatch (T := fun _ => t) (b := (θ.dial j).b) h ok Ω
    exact ⟨x,hx,t.mono (fun _ => Slot.Tatted.swatch)⟩
  obtain ⟨r,b⟩ := g.serve s k m_reads.collects
  exact ⟨r,b,m_reads⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
