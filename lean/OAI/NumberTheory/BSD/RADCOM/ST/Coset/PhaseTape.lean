module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Tape
import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Bridge to tape laws
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet

lemma Valid.tapeLaws [KernelTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} (h : F.Valid) {w} (hw : 0 < w) :
    ST.TapeLaws w F.fam.ρ F.intensity (F.ker w) where
  width_pos := hw
  ρ_pos := h.ρ_pos
  bot := Cut.len_bot
  sup := h.k.ker_sup w
  lip := h.k.dist_ker_le w
  frame hB hP := h.k.len_ker_of_le_box hP hB.le
  separate B d := h.k.separating B d hw

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
