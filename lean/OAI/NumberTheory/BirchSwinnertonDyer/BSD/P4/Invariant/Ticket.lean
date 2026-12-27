module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Long
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InkWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Original.Coach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.TransferAPI


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open Common _root_.CategoryTheory CategoryTheory P3.Vol OpenPort Relative P5.Windows

open scoped TensorProduct

theorem itinerary {I : Type*} {B : Basin} {Y : Primary} (low : Y.Low) (d : I → Datum B)
    (p : I → Ports Y) (n : I → ℤ) (b : I → ℂ ⊗[ℤ] (Y.obj ⟶ Y.obj))
    (hb : ∀ i, tcomp (b i) (b i) = b i) :
    Itinerary Ban.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => ((longY (d i) (p i).val).obj (p i).entry).blocks.p (n i) - 𝟙 _)
      (fun i => (act (longY (d i) (p i).val) (p i).entry (p i).entry (b i)).f (n i)) := by
    obtain ⟨pan,h⟩ := OpenPort.long_upgrade_low B
    exact longY_valid p n b hb (P5.Original.cargo_coach B p n) (fun i => pan (p i).val (n i))
      ((h Y low).reindex (fun i => (p i,n i))) d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
