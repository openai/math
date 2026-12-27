module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Realizable
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lantern

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Loop t.base →* Matrix ι ι ℤ} {g h : L.G →* Matrix ι ι ℤ_[2]}

public lemma lantern_iff : Lantern L t a M g h ↔ Realizable L t a M g h := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
