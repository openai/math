module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
public import OAI.NumberTheory.BSD.RADCOM.ST.QField
public import OAI.NumberTheory.BSD.RADCOM.RatReal
import OAI.NumberTheory.BSD.RADCOM.HMat.IntegralFrame
import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Inv

/-! # Fields of definition for spans -/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

open scoped Quaternion
variable {ι : Type} {A : HMat ι} {v : QRow ι}

lemma EntriesIn.span {S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    [StarMemClass S ℍ] [InvMemClass S ℍ] {R : S}
    (ha : A.EntriesIn R) (hv : v.EntriesIn R) (s : Finset ι) :
    (A.span s v : ℍ) ∈ R := by
  rw [HMat.span, Quaternion.coe_inv]
  exact inv_mem ((ha.restr s).inv.coe_quad_mem ((QMat.entriesIn_pick _ s).mul hv.adj))

lemma EntriesIn.ratReal_span (ha : A.EntriesIn qRat) (hv : v.EntriesIn qRat) (s : Finset ι) :
    RatReal (A.span s v) :=
  ratReal_iff_mem_qRat.mpr (ha.span hv s)

lemma EntriesIn.ratReal_spanH (ha : A.EntriesIn qRatH) (hv : v.EntriesIn qRatH) (s : Finset ι) :
    RatReal (A.span s v) :=
  coe_mem_qRatH.mp (ha.span hv s)

end OAI.NumberTheory.BSD.RADCOM.HMat
