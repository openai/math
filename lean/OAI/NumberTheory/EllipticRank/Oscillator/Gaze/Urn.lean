module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Aim
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Glost
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Sheet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Hearth

variable (E : EC.Env) {A : Arena topS} {V : A.Obj}

theorem playable_beacon {F} (b : Briefly F) :
    Playable (beaconKeys F (1 : ReadPerm E)) := by
  apply Works.joint (playable_intent E b)
  apply playable; intro j h
  rw [sees_val]
  exact delta_tuneful (by brief [terse_tick h]) (by trop [info_bits_bound E])

theorem hears_beacon (F) :
    Hears tickDepth (beaconKeys F 1) (codon E) := by
  refine Hears.joint ((hears_intent E F).of (by
    standardize; exact fun _ _ e => (Prod.mk.inj e).1)) ?_
  intro j _; rw [sees_val]
  apply (delta_keyed _).of
  standardize; intro p q e
  have h := (Prod.mk.inj e).2
  simp [h]

abbrev Enamel := FuelObj ⟶ᵢ Schema E ⟶ᵢ Tile ⟶ᵢ Sheet E

namespace Console
variable {E}

/-- Pot for this console (enamel table provided separately). -/
def urn (c : Console E V) (e : Enamel E) : Pot c.toHorn where
  light := opack c.glint
  dark := opack c.shade
  beacon := opack fun b => c.bar tickDepth (beaconKeys (frame b) 1)
  mask := opack fun m => opack fun b => c.bar tickDepth
    (jointKeys (intentKeys (frame b) 1) (sees (withheld 1 m)))
  enamel := e

variable (c : Console E V) (e : Enamel E)
    {B : Obj.{0}} {X : Packet E ⟶ᵢ B}

theorem urn_ray (x : WideArrow X) : (c.urn e).ray X = c.beam X := by
  refine Eq.trans ?_ (c.glint_eq x)
  unfold Pot.ray; congr 1
  simp only [urn]; standardize; rfl

theorem urn_back (x : WideArrow X) : (c.urn e).back X = c.back X := by
  refine Eq.trans ?_ (c.shade_eq x)
  unfold Pot.back; congr 1
  simp only [urn]; standardize; rfl

variable [Oven V]

theorem urn_mt (b) :
    (c.urn e).mt b = c.rise (beaconKeys (frame b) 1) := by
  refine Eq.trans ?_ (c.word_bar (playable_beacon E (by brief)))
  unfold Pot.mt; congr 1
  simp only [urn]; standardize; rfl

theorem urn_seed (b) :
    (c.urn e).seed b = c.rise (beaconKeys (frame b) 1) + c.beam (letterbook E) := by
  rw [Pot.seed,c.urn_mt,c.urn_ray _ (by brief)]
