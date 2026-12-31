module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Slow

/-!
# Three sample steps in telemetry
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



/-- An exact-bind sample step between pads with the same
palette, name zero and an exact restriction of the data.
All three sample steps we use have this form. -/
structure Tape (R : RGov g K L) (s : Stage g.d.N) (q : Donor K)
    (b : Spark g) (U : UFrame I) (V : UFrame J) where
  root : Afterglow g s q (Σ _ : I, J)
  row (i : I) : Afterglow g s q J
  tempo : Tempo V
  data : (R.script.theme (Σ _ : I, J)).Records

variable {b : Spark g}

namespace Tape

variable (t : Tape R s q b U V)

def pad : R.Pad (U.bind fun _ => V) :=
  ⟨b.union,t.tempo.right U,0,t.data⟩

def strip (i : I) : R.Pad V :=
  ⟨b.union,t.tempo,0,fun j => t.data ⟨i,j⟩⟩

structure Plays (N : ℕ) : Prop where
  ci : U.CI
  seated : Seated b N t.root t.pad
  seats : ∀ᶠ i in U.f, Seated b N (t.row i) (t.strip i)
  reads (i) : t.root.Reads (t.row i) (fun j => ⟨i,j⟩)

end Tape


section

variable (R U b) (w : Wave g s q p I)

def Wave.cupTape : Tape R s q b U mainU :=
  ⟨w.cup.glow,fun i => w.flash i _,mainTempo,(w.cupPad R U b).data⟩

def Wave.labTape : Tape R s q b mainU (cupF U) :=
  ⟨w.lab.glow,fun _ => w.cup.glow,cupTempo U,(w.labFast R U b).data⟩

def tableTape (V : UFrame J) {Δ : Type} (D : UFrame Δ)
    {field : J → Donor K} (ws : ∀ j, Wave g s q (field j) I) :
    Tape R s q b (headF V D) (cupF U) :=
  ⟨(timing ws Δ).glow,fun i => (ws i.2.2).cup.glow,cupTempo U,(tableFast R U V D b ws).data⟩

end

variable {q₀ : Fuel}
section
variable [StandardLaw]

lemma Wave.OK.cupTape {w : Wave g s q p I}
    (hw : w.OK U) (hf : w.Fits b) (hr : RUp R q₀) (hb : b.Short) (ci : U.CI) (N) :
    (w.cupTape R U b).Plays N :=
  ⟨ci, hw.seated_cup hf hr hb _, hw.seated_stop hf hr _, w.flash_reads⟩


lemma Wave.OK.labTape {w : Wave g s q p I}
    (hw : w.OK U) (hf : w.Fits b) (hr : RUp R q₀) (hb : b.Short) (N) :
    (w.labTape R U b).Plays N where
  ci := main_ci
  seated :=
    have good := hw.lab.ok.glow hb
    ⟨good, good.late rfl _, hw.labFast hf hr⟩
  seats := .of_forall fun _ => hw.seated_cup hf hr hb _
  reads := w.lab_reads

lemma tableTape_plays
    {field : J → Donor K} {ws : ∀ j, Wave g s q (field j) I}
    (hw : ∀ j, (ws j).OK U) (hf : ∀ j, (ws j).Fits b) (hr : RUp R q₀) (hb : b.Short)
    (V : UFrame J) {Δ : Type} (D : UFrame Δ) (N) :
    (tableTape R U b V D ws).Plays N where
  ci := head_ci V D
  seated :=
    have good := (timing_ready ws V D hw).ok.glow hb
    ⟨good, good.late rfl _, tableFast_apt hw hf hr V D⟩
  seats := .of_forall fun i => (hw i.2.2).seated_cup (hf _) hr hb _
  reads := timing_reads ws


end

variable {N : ℕ} {E : Face}

namespace Seated

variable {x : Afterglow g s q I} {i : R.Pad U}
    (h : Seated b N x i)
include h

lemma pal : i.pal = b.union :=
  Finset.Subset.antisymm h.apt.pal.2 h.apt.pal.1

lemma fits (le : E ⊆ b.union) :
    (R.rPatch x.land (x.pal b)).Fits ⊤ E b.union i :=
  Theme.Patch.fits ⟨le.trans h.apt.pal.1,h.apt.pal.2⟩ h.apt.in_time h.apt.works

lemma ground (hr : RUp R q₀) (ne : E.Nonempty) (le : E ⊆ b.union) :
    (R.years I).Ground (⊤ : TempoBand U) (R.coupon I) g.dimensions
      (R.rPatch x.land (x.pal b)) E b.union :=
  ⟨(hr.dawn h.good.eligible).sunrise _,ne,le⟩

lemma grown (hr : RUp R q₀) (ne : E.Nonempty) (le : E ⊆ b.union) :
    (R.years I).Grown U (R.coupon I) g.dimensions E i.data :=
  (h.ground hr ne le).grown (h.fits le)

end Seated

abbrev reel (U : UFrame I) (V : UFrame J) := UFrame.Reindex.id (U.bind fun _ => V)

lemma Tape.Plays.choir
    {t : Tape R s q b U V} (h : t.Plays N)
    (hr : RUp R q₀) (ne : E.Nonempty) (le : E ⊆ b.union) :
    (R.years _).Choir (reel U V) (R.coupon _) g.dimensions E t.data :=

  ⟨h.ci,Function.bijective_id,h.seated.grown hr ne le,
    h.seats.mono fun _ hi => hi.grown hr ne le⟩


lemma Tape.Plays.sync
    {t : Tape R s q b U V} (h : t.Plays N) (i) :
    Deck.Sync ((reel U V).piece i) {t.pad.card} {(t.strip i).card} := by
  obtain ⟨_,seat⟩ := h.seats.exists
  have ok : t.tempo.Valid := seat.apt.in_time
  exact Deck.sync_singleton ⟨ok.sample U i,rfl,rfl⟩


lemma Afterglow.Late.mono {x : Afterglow g s q I} (h : x.Late U N)
    {N' : ℕ} (le : N' ≤ N) : x.Late U N' :=
  have le' : (N' : ℤ) ≤ N := by exact_mod_cast le
  Filter.Eventually.mono h fun _ hi =>
    ⟨fun _ => le'.trans (hi.high _), fun ne => le'.trans (hi.sep ne)⟩

lemma Seated.mono {x : Afterglow g s q I} {i : R.Pad U} (h : Seated b N x i)
    {N' : ℕ} (le : N' ≤ N) : Seated b N' x i :=
  ⟨h.good, h.late.mono le, h.apt⟩

lemma Tape.Plays.mono {t : Tape R s q b U V} (h : t.Plays N)
    {N' : ℕ} (le : N' ≤ N) : t.Plays N' :=
  ⟨h.ci, h.seated.mono le, h.seats.mono fun _ hi => hi.mono le, h.reads⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

