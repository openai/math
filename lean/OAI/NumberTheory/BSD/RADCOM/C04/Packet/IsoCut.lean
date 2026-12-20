module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

variable {C : Sheet} {f : C.Arr} {X Y : C.Ob}

lemma iso_lat (hf : f :ₒ X ⟶ Y) (i : f.Iso) :
    LatMapOn ⊥ X.full ⊥ Y.full f.map := by
  simpa only [show f.ker = ⊥ from i.mono] using hf.epi_lat_map i.epi

lemma iso_codim [C.Length] (hf : f :ₒ X ⟶ Y) (i : f.Iso) {u : C.Cut} (hu : u ≤ X.full) :
    Y.codim (f.map u) = X.codim u := by
  rw [Ob.codim, Ob.codim, i.mono.len_map (hf.src.symm ▸ hu),
    ← hf.tgt, ← hf.src, i.rk_eq]

end OAI.NumberTheory.BSD.RADCOM.PacketRF
