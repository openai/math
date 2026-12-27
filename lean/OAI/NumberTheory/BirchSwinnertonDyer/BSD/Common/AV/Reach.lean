module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Expert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Mute.Sounding

/-!
# Rank zero with a perfect pairing on the Tate module
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open P4
open scoped _root_.Matrix

theorem reaches (A : AV ℚ) (p : Nat.Primes) {J : Matrix A.cof.ι A.cof.ι ℤ_[p]}
    (h : Coeff.CrossZ p A.cof A.cof J) (hs : Jᵀ = -J) (hu : IsUnit J.det)
    (o : A.Score p) (e : A.Expert p h o) :
    A.Reaches p o := by
  exact Mute.Bow.reaches ⟨J, h, hs, hu, o, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
