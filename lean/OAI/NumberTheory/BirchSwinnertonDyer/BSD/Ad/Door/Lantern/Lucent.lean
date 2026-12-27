module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Kron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Accessor

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open BSD.Common.TruncPath VHS

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Loop t.base →* Matrix ι ι ℤ} {g h : L.G →* Matrix ι ι ℤ_[2]}

lemma Lantern.continuous (u : Lantern L t a M g h) : Continuous g ∧ Continuous h := by
  exact Realizable.continuous (lantern_iff.mp u)

lemma Lantern.unit : Lantern L t a (ι := ι) 1 1 1 := by
  exact lantern_iff.mpr Realizable.unit

lemma Lantern.tensor
    {M' : Loop t.base →* Matrix κ κ ℤ} {g' h' : L.G →* Matrix κ κ ℤ_[2]}
    (u : Lantern L t a M g h) (v : Lantern L t a M' g' h') :
    Lantern L t a (kronHom.comp (M.prod M')) (kronHom.comp (g.prod g')) (kronHom.comp (h.prod h')) := by
  exact lantern_iff.mpr (Realizable.tensor (lantern_iff.mp u) (lantern_iff.mp v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
