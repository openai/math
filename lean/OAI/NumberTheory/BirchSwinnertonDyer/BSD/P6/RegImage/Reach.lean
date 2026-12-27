module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Finale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span.Span

/-!
# Admitted columns are motivic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


open P4

theorem reach {E : EC ℚ} {n : ℕ} (hn : 1 ≤ n)
    (s : Symbol (E.cof.shift n)) (h : s.Backed) (b : s.BK) :
    ∃ x ∈ reg E (n+1), (E.coordinates n).Aligned x s := by
  obtain ⟨T,hm,y,S,L,hy,hd,hL,bL⟩ := E.glistens n hn
  obtain ⟨a,w,hw,rfl⟩ := Span.proportional (E := E) hn hL.backed bL
    (hL.nonreal_of_ne hy hn hd) h b
  have hm' := backlot_le_reg E (n+1) (by omega) hm
  refine ⟨_, (reg E (n+1)).add_mem ((reg E _).smul_mem a hm') (reg E _).zero_mem, ?_⟩
  exact (((E.coordinates n).aligned_mark L.chip).smul a).add
    ((Cord.Coordinates.aligned_zero L.neg).mpr ⟨_,hw,rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
