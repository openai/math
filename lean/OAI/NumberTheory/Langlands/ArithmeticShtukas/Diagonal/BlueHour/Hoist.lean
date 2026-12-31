module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Transport
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Band
import OAI.NumberTheory.Langlands.Stored.Active
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Hoisting passive matrices across a fresh left unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open CategoryTheory.Langlands

open Filter
open scoped Ac Topology

variable {A : Cloud} {L X Y : A.N} {t d : ℝ}

local notation "I" => tUnit A.N
local notation "ℓ" => len A.C
local notation "cf" f:max => A.W.coeff f t
local notation "act" => A.R.active

def hoist {E} (e : Sail A I E) (X : A.N) : Sail A X (E ⊗ₒ X) :=
  (A.W.wire.iso (tLUnit X)).symm.trans (aft e X)

theorem hoist_band {E} (e : Sail A I E)
    {f : A.W.Mat X Y} (hf : A.R.stored.Supports ⊥ f) :
    Band (hoist e X) (hoist e Y) f ((act).wl E f) := by
  have b : Band (A.W.wire.iso (tLUnit X)) (A.W.wire.iso (tLUnit Y)) ((act).wl I f) f :=
    ((act).wl_unit f).symm
  have b' := aft_band hf e
  rw [Band, hoist, hoist, IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc, b',
    ← Mor.seq_assoc, b.flip, Mor.seq_assoc]

private theorem triangle (X L : A.N) :
    (tLUnit X).inv ▷ₐ L ≫ₐ (tAssoc I X L).hom = (tLUnit (X ⊗ₒ L)).inv := by
  apply (tLUnit (X ⊗ₒ L)).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, tAssoc_tLUnit, ← wr_seq, IsoA.inv_hom, IsoA.inv_hom]
  simp

private theorem hoist_assoc {E} (e : Sail A I E) (X L : A.N) :
    (aft (hoist e X) L).hom ≫ₐ A.W.wire.map (tAssoc E X L).hom = (hoist e (X ⊗ₒ L)).hom := by
  change (act).wr (A.W.wire.map (tLUnit X).inv ≫ₐ (act).wr e.hom X) L ≫ₐ _ = _
  rw [Active.wr_seq, Mor.seq_assoc, Active.wr_assoc, Active.wr_passive, ← Mor.seq_assoc,
    ← A.W.wire.map_seq, triangle]
  rfl

theorem hoist_aft {E} (e : Sail A I E)
    {f : A.W.Mat (X ⊗ₒ L) (Y ⊗ₒ L)} (hf : A.R.stored.Supports ⊥ f) :
    Band (aft (hoist e X) L) (aft (hoist e Y) L) f
      (A.W.wire.map (tAssoc E X L).hom ≫ₐ (act).wl E f ≫ₐ
        A.W.wire.map (tAssoc E Y L).inv) := by
  rw [Band, ← Mor.seq_assoc, hoist_assoc, ← Mor.seq_assoc, hoist_band e hf, ← hoist_assoc,
    Mor.seq_assoc, Mor.seq_assoc, ← A.W.wire.map_seq, IsoA.hom_inv, A.W.wire.map_aid,
    Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
