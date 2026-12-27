module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Classified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WidenComparison

/-!
# Privacy realization of depth-modified local jets
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P3 Jets Box

/-- On a global wire the modified local jet test is a privacy cut,
simultaneously in every modulus. -/
theorem classified_modJet (R : Realization) [R.World] (x : ℝ)
    (j : JetIndex) (fit : j.1.P.Fit)
    {s d h : ℝ} {p : Pole} {S : Sector}
    (hs : 0 < s) (hd : 0 < d) (a : S.At p h) :
    R.Classified (single x p) (fun m _ =>
      (((R.theatre x m).run S).image d
        (((R.regular x m j fit).jet S).modJet h s d)).pull
          ((R.theatre x m).read S h d p)) := by
  exact R.classified_mod_impl x j (fun m _ => R.regular x m j fit) hs hd a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
