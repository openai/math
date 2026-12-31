module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.MasksAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Duplex
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Motion
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Ledger
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Transform

/-!
# Masks API proof on Aura

We instantiate the raw mask and gauge theory and use the table window
on a high rectangle as ledger.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open _root_.Filter Studio Scale CX Maskswork

section

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  {R : Rates K} {A : Aura K}
  (h : A.Shines R) (a : A.Alloy) (I : Batch) (q : QBatch I)

include h a q

private theorem run :
    Powered A.veil (A.ink.diag I) where
  theory := h.rig.grid
  portal := h.rig.raw
  br := bridge h.ink_ok (h.ink_use q).loom.toAligned.alit
    (fun n => h.bright.ready.loom (dark n))
  clear := h.clear q
  air := h.air q dark
  velvet := h.velvet
  heave := a.heave
  good f := (h.boarded q).good fun _ u => u.loom.reg f
  rate := a.row I
  square z x := row_map_mul A.ink I (fun n i => z n i • LinearMap.id) z
    (fun _ _ _ => rfl) x

variable {I} {d : HD I K}

private theorem book (t : A.Tableau d (reps d)) (hd : Pocket A.panel d) :
    Ledger (low := fun n => A.flare (mg n))
      (g := h.gauge_plate (h.sheet q t)) (run h a I q) (h.table q t) where
  high := t.high
  quarto := t.quarto
  mass := hd.mass
  print := ⟨_, fun n => ⟨_, h.flare h.ok.choose_spec (mg n)⟩⟩
  receipts := t.quarto.mono fun _ hh => h.ball_plate hh
  bij := (h.boarded q).X_use.loom.pos.castEmpty d
  presentation := ⟨h.readTable q t.draw, h.readTable_ambient q t.draw,
    fun _ hl _ _ g =>
      ((h.lit q t.high).light_rep hl).mp ((h.table_rep q t).mp g)⟩

private theorem copper :
    (run h a I q).masks.Copper A.panel (h.wallet q) (a.coef I) where
  constant hd x _ := (book h a q hd.tableau hd).constant x
  loss r v c d sound cap hd wa wb := by
    have bij : Function.Bijective ((A.dust I).X.castH c.cuts d) :=
      (Zenith.mk hd.rect hd.high).twin (h.boarded q).X_use c.xy.symm
        c.b.pole_nonneg c.a.pole_nonneg wb wa
    refine ⟨speed c.cells (-r.rate), fun j k => ?_⟩
    obtain ⟨z, eq, budget⟩ :=
      (book h a q hd.tableau hd).factor c bij wa wb r v sound cap j k
    exact ⟨z, Eventually.of_forall eq, fun _ => budget⟩

end

public theorem masksAPI : MasksAPI := by
  intro K _ _ _ _ _ _ _ _ R A h a I q
  let w := run h a I q
  exact ⟨w.masks, w.ok, w.bottom, w.pays, w.stirs (a.stir I),
    fun _ ret => w.inter ret.dark (ret.wand I), copper h a q⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
