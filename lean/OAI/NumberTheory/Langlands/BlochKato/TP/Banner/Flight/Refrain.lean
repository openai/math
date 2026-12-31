module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flight.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Performs
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Mix
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# Playing a batch of columns: matrix comparison

When transferred note values are bounded by room at a page,
what we emit for the transferred column is obtained from the
page digits of the notes, using insertion coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open _root_.Filter Amp

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment}
variable {B : Braid D dye} {desk : Desk K} {d : Type}

open Scale
open scoped TargetRingTC
variable {epochIndex : Unit} [epoch : Epoch epochIndex]

namespace Flight

variable (f : Flight B desk d) (T : TanShift D.E) (act : Finset ℕ)
variable (U : Zoom T.target) (I : Batch)
variable {W : D.Swivel dye} {R : Rates K}

variable {T U I}
variable {sh : (W.aura (T.zoom U)).Shines R}
variable {s : ℕ} {k : ℕ → ℕ}
variable {tf : Braid.Backdrop T U W I (sheet desk s k) (desk.Page I s k)}

local notation "dig" =>
  Braid.digit B T U W R I (sheet desk s k) (desk.Page I s k)
local notation "A" => W.aura (T.zoom U)

local notation "chill" => U.ice (B.troupe T I (sheet desk s k)) room

private lemma digit_sum (ok : B.Digital T U W R I _ _ sh tf)
    {α : Type} (z : α → B.play T U I (sheet desk s k)) (hz : ∀ i, z i ∈ chill)
    (Y : Finset α) :
    dig (∑ i ∈ Y, z i) = ∑ i ∈ Y, dig (z i) := by
  classical
  induction Y using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ok.zero]
  | @insert i Y hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ok.add (hz _) (Submodule.sum_mem _
      (fun j _ => hz j)), ih]

variable {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
variable {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {rot : Rotor K p J}

lemma readout_emit (ok : B.Digital T U W R I _ _ sh tf)
    (per : desk.Performs B T U bat rot) (hk : swift k)
    (r : Echo.Radar K J) (y : Bard K d J)
    {x : Source (B := B) T U I}
    (hx : ∀ l, f.sound T act U I x s k l ∈ chill) (j) :
    desk.emit B T U W R I s k (f.readout T act U I r y x s k) j =
      ∑ i, ((bat.a.coef I (Aqp.const I (y.ins j i))).diag _).H 1
        (desk.codec ((A).dust I).X s (desk.stripe I k)
          (dig (f.sound T act U I x s k (y.mark i)))) := by
  unfold Desk.emit
  rw [readout_decant]
  rw [digit_sum ok]
  · erw [map_sum]
    exact Finset.sum_congr rfl (fun i _ =>
      per.codec_dose (desk.neat_stripe I hk) tf (hx _) _)
  · exact fun i => fixed_ice U _ (hx _) _

end Flight
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
