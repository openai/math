module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bits.Bits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Start

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader

variable {k : Type} [Field k] {X : QP k}

public theorem cech (S : Reader (QP.trivial k) X) (h : S.a ≠ S.z) (d : ℕ) :
    ∃ (D : Dia (QP k)) (_ : Bits.Cech d D S.a S.z) (f : (S.W d).Hom D 0),
      ∀ e : k →+* ℂ, Function.Bijective ((f.pt e).B ℚ) := by
  exact ⟨_, RaiseCell.cech S h d, (RaiseCell.view S h d).ι, fun e => RaiseCell.view_bijective S h d e ℚ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader
