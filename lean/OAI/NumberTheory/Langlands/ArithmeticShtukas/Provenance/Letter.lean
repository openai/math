module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.PlaybackPins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Heap
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
Sampling characterization through fares and clipped generators.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Emission Supply Lab _root_.CategoryTheory DG

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {L : Type} {W : UFrame L} {H : L → Type}
variable {Z : ∀ i, UFrame (H i)}
variable (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records) (mode : Seal.Mode)

abbrev stills (i) :=
  (x.pull (π.piece i)).venue (Z i) mode F (m.pull (π.piece i))

def Samples :=
  RecordsGraphs (U := W) (V := x.venue U mode F m) (A := stills x π F m mode)
    (((x.scene U F m).gen mode).pre ((x.clips π F m).forget F.plainHead.eff))
    (fun i => ((x.clips π F m).lift F.plainHead.eff i).fill (x.clipRows π F m mode i))

variable {x π F m}
variable {p : x.Buttons} {s : ℕ → ℕ}

lemma stills_ready [BareLaw] (h : x.Choir π p s F m) :
    (x.repeatBook π F m mode).Stock (F.light s) :=
  Depot.crowd_stock (BareLaw.valid K mode).toBasicLaw h.ci h.rows

lemma pins_stills [BareLaw] [UniqueLaw] [BookLaw] (h : x.Choir π p s F m) :
    Pins (Samples x π F m mode) ((bareDepot K mode).scan x π F m) := by
  have l := (BareLaw.valid K mode).toBasicLaw
  have v : (x.venue U mode F m).P.Bench (F.light s) := l.base.bench h.full
  have ok := stills_ready mode h
  have p := pins_samples mode h
  unfold Samples
  exact ⟨(records_iff ok v p.1.issues).mpr p.1,
    fun _ a => p.2 _ ((records_iff ok v p.1.issues).mp a)⟩

lemma stills_shows [BareLaw] [UniqueLaw] [BookLaw] (h : x.Choir π p s F m)
    {z} (hz : z ∈ F.cone.tube) :
    ((bareDepot K mode).scan x π F m).Shows ((x.venue U mode F m).P.price z)
      ((x.repeatBook π F m mode).book.P.price z) 1 :=
  ((pins_samples mode h).1.toPassport.open_quotes hz).shows
    ((BareLaw.valid K mode).base.bench h.full)
    (stills_ready mode h).inPrint.bench hz hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
