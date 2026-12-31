module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Pads
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Sample

/-!
# Fast station validity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology
open Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}

variable {q p : Donor K} {I J : Type} {U : UFrame I} {V : UFrame J}
variable {G₀ : GGov g L}


variable {b : Spark g} {q₀ : Fuel}


private lemma pad_under {H : Face} (ne : H.Nonempty) {t : Tempo U} (ht : t.Valid) :
    ({⟨t,H,0⟩} : Deck U).Under H where
  valid := Deck.valid_singleton _ ht
  nonempty := Finset.singleton_nonempty _
  shape := by rintro c e; rw [Finset.mem_singleton.mp e]; exact ne
  sub := by rintro c e; rw [Finset.mem_singleton.mp e]

private lemma apt {S : Theme I} {A : S.Patch} {H : Face} {t : Tempo U} (ht : t.Valid) {m}
    (hok : A.OK ({⟨t,H,0⟩} : Deck U) m) :
    A.Apt H H (⟨H,t,0,m⟩ : S.Pad U) :=
  Theme.Patch.fits (β := ⊤) ⟨le_rfl,le_rfl⟩ ht hok

private lemma day_choice {S : Theme I} {x : Years L S} {a d A H}
    (hx : x.Dawn U a d A H)
    {t : Tempo U} (ht : t.Valid) :
    A.Apt H H
      (⟨H,t,0,Classical.epsilon (A.OK ({⟨t,H,0⟩} : Deck U))⟩ : S.Pad U) := by
  have hd := pad_under hx.nonempty ht
  exact apt ht (Classical.epsilon_spec ⟨_, Theme.Patch.ok_button hd.valid (hx.can hd)⟩)


private lemma rows
    {o : Afterglow g s q (Σ _ : J, I)} {row : J → Afterglow g s q I}
    (reads : ∀ i, o.Reads (row i) (fun k => ⟨i,k⟩))
    {t : Tempo (V.bind fun _ => U)} {rt : Tempo U}
    (reads_t : ∀ i, Tempo.Sync (fun k => ⟨i,k⟩) t rt)
    (ht : t.Valid) (hr : rt.Valid)
    (hR : RUp R q₀)
    {m}
    (rows : ∀ i, R.RApt (row i).land ((row i).pal b)
      (⟨b.union, rt, 0, fun k => m ⟨i,k⟩⟩ : R.Pad U)) :
    R.RApt o.land (o.pal b)
      (⟨b.union, t, 0, m⟩ : R.Pad (V.bind fun _ => U)) := by
  apply apt ht
  apply (Theme.Patch.ok_sample (.id _)
    (e := fun _ => {⟨rt, b.union, 0⟩}) (.of_forall fun i =>
      Deck.sync_singleton ⟨reads_t i, rfl, rfl⟩)).mpr
  apply Eventually.of_forall
  intro i
  let d : District g (Acre g K) I :=
    {(row i).land.district with page := fun k => o.land.acre ⟨i,k⟩}
  have h := hR.charter.drop (U := U) (d := (row i).land.district) (e := d)
    (.of_forall (reads i).drops) ((row i).pal b)
    (pad_under b.union_nonempty hr)
    (rows i).works

  have eq : (row i).pal b = ⟨b.union, fun k => (o.pal b).colors ⟨i,k⟩⟩ :=
    Ramp.ext rfl (funext ((reads i).palette o b))
  rw [eq] at h
  exact h

variable [StandardLaw]

lemma foyer_apt (hG : GUp G q₀ s) (hb : b.Short) :
    G.GApt (b.both _) (foyer G b) :=
  day_choice (hG.dawn (Sked.variegated hb)) StandardLaw.main_valid

namespace Wave.OK

variable {w : Wave g s q p I}
    (hw : w.OK U) (hf : w.Fits b) (hR : RUp R q₀)
include hw hf hR

lemma stopPad (i) :
    let o := w.flash i MainIdx
    R.RApt o.land (o.pal b) (w.stopPad R b i) :=
  day_choice (hR.dawn (hw.abs_eligible hf i _)) StandardLaw.main_valid

lemma cupPad :
    R.RApt w.cup.glow.land (w.cup.glow.pal b) (w.cupPad R U b) :=
  rows (row := fun i => w.flash i MainIdx) w.flash_reads (cupTempo_reads U)
    (cupTempo_valid U) StandardLaw.main_valid hR (hw.stopPad hf hR)

lemma labFast :
    R.RApt w.lab.glow.land (w.lab.glow.pal b) (w.labFast R U b) :=
  rows (row := fun _ => w.cup.glow) w.lab_reads (labTempo_reads U)
    (labTempo_valid U) (cupTempo_valid U) hR (fun _ => hw.cupPad hf hR)

end Wave.OK

lemma tableFast_apt {field : J → Donor K} {ws : ∀ j, Wave g s q (field j) I}
    (hw : ∀ j, (ws j).OK U) (hf : ∀ j, (ws j).Fits b) (hR : RUp R q₀)
    (V : UFrame J) {Δ : Type} (D : UFrame Δ) :
    let o := (timing ws Δ).glow
    R.RApt o.land (o.pal b) (tableFast R U V D b ws) :=
  rows (row := fun i : Head J Δ => (ws i.2.2).cup.glow)
    (timing_reads ws) (tableTempo_reads U V D)
    (tableTempo_valid U V D) (cupTempo_valid U) hR
    (fun _ => (hw _).cupPad (hf _) hR)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
