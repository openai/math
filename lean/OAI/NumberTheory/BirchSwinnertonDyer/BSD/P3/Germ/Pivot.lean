module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Apply


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Limits Vol Jensen SharedCat

variable {S : Probe} [S.Saturated] (i : Precision.Index) (B : Disk)
  {X : Entire (Ban ℂ S)} {f : X ⟶ X}

theorem mono_O (hn : NSeries (f - 𝟙 X)) (hu : ∃ z, ld f z ≠ ⊥) :
    Mono ((O i B).map f) := by
  exact ((show Impl.Main f from ⟨hn, hu⟩).pivot i B).1

theorem elen_cokernel_O (hn : NSeries (f - 𝟙 X)) (hu : ∃ z, ld f z ≠ ⊥) :
    elen (cokernel ((O i B).map f)) = Potential.riesz (ld f) B.set := by
  exact ((show Impl.Main f from ⟨hn, hu⟩).pivot i B).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
