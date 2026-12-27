module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cut.TwistImpl


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
open P4 Common Log Lambda SampleSeed

variable [HighOn] {C : Context} (P Q : Pool C) (h : Disjoint P.supp Q.supp)

/-- The twist comparison by mixed polarization, with calibrated columns. -/
lemma shift (Y : SampleSeed) (n : ℕ) :
    ((panel P Y 0).tensor (panel Q tate n) h).key = (panel Q Y (n+1)).frame.key := by
  exact Cut.shift P Q h Y n

/-- The interior flagged line F in D, quotient J⊗Tₙ;
the elliptic pairing on J⊗F realizes the next Tate line. -/
lemma polar (E : EC ℚ) (n : ℕ) :
    let D := panel Q (ell E) (n+1)
    let J := face P E
    ∃ (X : Raw C.R.A) (F : Canvas X Unit Q.supp),
      D.frame.key = F.frame.key + (J.tensor (panel Q tate n) h).key ∧
      (J.tensor F h).key = (panel Q tate (n+1)).frame.key := by
  exact Cut.polar P Q h E n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
