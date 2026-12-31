module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sign.Aligned.Anchors
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reader

/-!
# Glider ballast: tightening, fees and movement
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider

open LatticeModifications PIT Supply Anchor Stereo Cuisine Tide
open Aero Regional

variable {F : Type} [Field F] [NumberField F]

section tighten

open Emission Choreo

variable {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}
  [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {K : Career s U W} {t : Twin} {σ τ : Strait t}

lemma tighten {p d μ ν M} {r : Choreo.Score K}
    (h : Claim K p d σ τ μ ν M r) :
    Claim K p d τ τ μ ν M r :=
  { h with
    lo := h.hi
    covers := fun _ => id
    active := h.active.mono h.covers
    good := ⟨fun w => h.good.earns (h.covers _ w),
      fun wa ha wb => h.good.sends (h.covers _ wa) ha (h.covers _ wb)⟩ }

end tighten

variable {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {q p : Aero.Pole g K} {a : Pilot q p} {b : Spark g}
variable {w z : Coord g}

/-- Actual narrow stipend at the wider pigments. -/
lemma narrow_fee (l : lot b a w) (le : w ≤ z)
    {M : Type} (area : M → ℝ) :
    (fun (t : Qty) ω => area ω * g.clock.fee w.xy.shape (pigment a.v z)
      (g.clock.speed (pigment a.v z b.hub)) ((1 : ℚ) : ℝ) (fun i => t i)) =
      stipend area b a w := by
  funext t ω
  have hub : b.hub ∈ w.xy.shape := w.left.1 l.lefts
  have agree : (fun i : w.xy.shape => pigment a.v z i) =
      (fun i : w.xy.shape => pigment a.v w i) :=
    funext fun i => (pigment_mono le a.v i i.property).symm
  unfold stipend ClockData.fee
  rw [agree,← pigment_mono le a.v _ hub]

lemma width (l : lot b a w) (c : Clearance.TariffCard) :
    l.sign.band 1 c.g = tier b w c := by
  rw [Sign.band, Rat.cast_one, mul_one]
  rfl

variable [Serre.Available.{0}]

lemma seat_rise {A : Air g K} {M} {br : A.Broker b a M}
    {t d m w' z' d' m'}
    (h : br.Seat t w z d m) (h' : br.Seat t w' z' d' m')
    (le : w ≤ w') (sub : d ⊆ d') (ag : Theme.Agree d m m') :
    Rise mainU w.xy.shape m w'.xy.shape m' := by
  refine ⟨(Coord.xy_mono le).1,?_,h.ok.enlarges h'.ok sub ag⟩
  change Face.slots (w.lhs ∪ w.rhs) = Face.slots (w'.lhs ∪ w'.rhs)
  rw [Coord.slots_union,Coord.slots_union,h.land.xslot,h.land.yslot,h'.land.xslot,h'.land.yslot]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
