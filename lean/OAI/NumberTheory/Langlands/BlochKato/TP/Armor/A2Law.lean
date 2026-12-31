module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Archive
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit

/-!
# A2 interface: legal move system on P-side
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Scale Filter CX Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Stage K} {p : ℕ} [Fact p.Prime]
    {T : Zoom S.E}
variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

/-- A complete P-fleet Gambit, archiving ordinary data
and commuting with inked operators. -/
structure A2
    (D : Finset (Place ℚ))
    (R : Rotor K p (L × J)) (A : Rotor K p MonoT) (V : Rotor K p (L × J))
    (W : Wind J) (W' : Wind Unit)
    (G : Gambit (T.fleet (vaults S p I)) (L × J)) : Prop where
  right : G.Right D (T.fleetSpin I (pairCell S p)) W W'
  archive_r : Archive S T D R.P G.r
  archive_t : Archive S T D A.P G.t
  archive_v : Archive S T D V.P G.v
  calm {r : HD I K} {r' : RowSeq I (Paint K)} {hr : Draw r r'} {f f'} :
    T.InksOp (vaults S p I) (vaults S p I) Cart.empty hr f f' → G.Calm D f

def Armory (S : Stage K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (T : Zoom S.E) (I : Batch) {D},
  Safe p D →
  ∀ {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}
    {A : Rotor K p MonoT} {W' : Wind Unit} {V : Rotor K p (L × J)},
  (∀ g j k, V.P g j k = A.P g⁻¹ ((),()) ((),()) * R.P g j k) →
  Sound R.P D → Sound A.P D → Sound V.P D → Chime R W D → Chime A W' D →
  ∃ G : Gambit (T.fleet (vaults S p I)) (L × J), A2 D R A V W W' G

class A2Law : Prop where
  armory : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K],
    Pixel.ReceiptAPI K → ∀ {S : Stage K}, S.Ready → Armory S
