module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl

/-!
# Group scheme torsion and finiteness (API)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace GS

variable {K L M : Type} [Field K] [Field L] [Field M]

theorem finite_pt (G : GS K) [G.FiniteType] (f : K →+* L) [Finite L] :
    Finite (G.pt f) := by
  exact TorsionImpl.finite_pt G f

theorem finite_ntors (G : GS K) [G.FiniteType] [G.IsSmooth]
    (f : K →+* L) (n : ℕ) [NeZero (n : L)] :
    Finite (ntors (G.pt f) n) := by
  exact TorsionImpl.finite_ntors G f n

theorem surjective_nsmul (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (f : K →+* L) [IsAlgClosed L] (n : ℕ) [NeZero (n : L)] :
    Function.Surjective (fun x : G.pt f => n • x) := by
  exact TorsionImpl.surjective_nsmul G f n


theorem bijective_ntors_map (G : GS K) [G.FiniteType] [G.IsSmooth]
    [IsAlgClosed L] {f : K →+* L} {g : K →+* M}
    (i : L →+* M) (h : i.comp f = g) (n : ℕ) [NeZero (n : L)] :
    Function.Bijective (ntors.map n (G.map i h)) := by
  exact TorsionImpl.bijective_ntors_map G i h n

theorem card_ntors (G : GS K) [G.IsAV]
    (f : K →+* L) [IsAlgClosed L] (n : ℕ) [NeZero (n : L)] :
    Nat.card (ntors (G.pt f) n) = n ^ (2 * G.dim) := by
  exact TorsionImpl.card_ntors G f n

end GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
