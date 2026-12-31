module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.PulseTrain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Hailer

/-! Loud implies ferry for a leaf -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands
open LatticeModifications EN Compression

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {G : Geo K}
variable {ρ : KitRep K (FB C)} {vol : Vocal ρ G} (good : vol.Good)
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {h : Chassis c} {x : Chip} {m : Micro} {l : m.Leaf}
variable {Q : Choir R G p} {t : Tuner}


variable (air : (vol.vox Q t).OnAir h x m)

include good air

lemma record {y : h.Songs p m l} (hy : y.Clear) (s : ℝ) :
    (vol.score (flash (vol.vox Q t) x y).dir).ge ((m.peak^2+s)/m.peak) = (vol.vox Q t).leaf x y s := by
  rw [(vol.vox Q t).leaf_eq _ (air.taut hy)]
  exact ge_vocal_scale good _ (by positivity) _

variable [PlayedAPI] [SpliceAPI] [FiniteAPI] [ThermalNaturalAPI] [ActAPI]
variable [Digit.ShellAPI] [Fr.API p]

lemma speak (hq : Q.Valid) (sw : SwapBound G)
    {Z : Type} [Nonempty Z] {bits : ℕ → Z → AinfC p} {Y : Z → h.Songs p m l}
    (hy : ∀ z, (Y z).Clear) (hs : ∀ r, Session bits (fun z => Y z r)) (s : ℝ) :
    Hailer vol Q.model bits (debris m) ((m.peak^2+s)/m.peak) (h.leafLab R x m l)
      (fun z => (vol.vox Q t).leaf x (Y z) s) := by
  rw [← funext (fun z => record good air (hy z) s)]
  have unit z := flash_unit air (hy z)
  refine .mk (company R h x m l) (Receiver.trip (fun z => (flash (vol.vox Q t) x (Y z)).point)
    (fun u z => run (vol.vox Q t) x (Y z) u)) ?_ _ (fun _ => rfl) unit
  intro I J U V P S loud
  exact Receiver.ferry (fun z => beam_sail (unit z))
    (fun z _ => run_error air hq (hy z))
    (fun _ => run_heard air hq sw hy hs loud)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
