module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Booth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ReaderTransport

/-!
# Archimedean reading theorem

The reader defined by reading Betti coordinates is an isomorphism
under which the plate agrees with the image of sections in sections
of the slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P2 P3 P4 SharedCat

namespace P4.Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit)
variable (w : Wrd Unit)
variable {s t : ℝ} {D : Pole} {z : Cut (STw p Unit)}

@[reassoc]
theorem reader_row (h : STw.Files p (AP s t) D z) (i : w.ι) (c : Cut ℝ) :
    S.reader w s t D z ≫ S.eyeProj _ s t i ≫ S.lit _ D z =
    S.rowView w D z i c := by
  exact S.reader_row_impl w h i c

theorem isIso_reader (h : STw.Files p (AP s t) D z) :
    IsIso (S.reader w s t D z) := by
  exact S.isIso_reader_impl w h

end P4.Sense

namespace P2.Realization

abbrev slideSense (R : Realization) (B : AxBlock ℝ Unit) (p : Nat.Primes) (n : ℕ) :
    Sense R p Unit := ⟨n,B.map phy⟩

theorem plate_read (R : Realization) [R.World] (B : AxBlock ℝ Unit) (p : Nat.Primes) (n : ℕ)
    (w : Wrd Unit) {s t D z} (h : STw.Files p (AP s t) D z) :
    R.plate (B.k ()) w D s t p n =
      Limits.imageSubobject ((R.slideSense B p n).slide w s t D z) := by
    rw [plate_booth]
    exact (R.slideSense B p n).imprint_tiny_cut w h

end P2.Realization
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
