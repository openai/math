module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Afterglow
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main
public import OAI.NumberTheory.Langlands.BranchPlay

/-!
# Lag, cup, lab, table

Year frames for the SSP (special stock probe) movement. Every campaign
starts at the main year speed and traverses the lag agenda. The "lab"
traverses one chosen prime, whereas the "table" traverses an extra frame
and then all primes. The sampled "cup" at each prime no longer sees the
previous starting year, but uses a fresh copy of the main year speed
**after** each lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply

abbrev Cup (I : Type) := Σ _ : I, MainIdx
abbrev Lab (I : Type) := Σ _ : MainIdx, Cup I

abbrev cupF (U : UFrame I) : UFrame (Cup I) := U.bind fun _ => mainU
abbrev labF (U : UFrame I) : UFrame (Lab I) := mainU.bind fun _ => cupF U
abbrev labBranch (U : UFrame I) : mainU.Branch (labF U) := .left ..

namespace Wave

variable {w : Wave g s q p I} {b : Spark g}

def cup (w : Wave g s q p I) : Wave g s q p (Cup I) := w.map Sigma.fst
def lab (w : Wave g s q p I) : Wave g s q p (Lab I) := w.cup.map Sigma.snd


lemma OK.cup (h : w.OK U) : w.cup.OK (cupF U) :=
  h.map (U.bindFst _)

lemma OK.lab (h : w.OK U) : w.lab.Ready (labBranch U) := by
  have h₁ (i) : Tendsto (Sigma.snd : Lab I → Cup I) ((labBranch U).over i).f (cupF U).f :=
    fun _ he => he
  exact h.cup.ready ⟨_, (labBranch U).limits (.of_forall h₁)⟩ h₁

lemma flash_reads (w : Wave g s q p I) (i) :
    w.cup.glow.Reads (w.flash i MainIdx) (fun j => ⟨i,j⟩) :=
  ⟨fun _ => rfl, fun _ => w.drop_abs i⟩

lemma lab_reads (w : Wave g s q p I) (i) : w.lab.glow.Reads w.cup.glow (fun j => ⟨i,j⟩) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, fun _ => id⟩⟩

end Wave

variable {Δ : Type}

abbrev launch (V : UFrame J) (D : UFrame Δ) :=
  UFrame.Branch.left mainU fun _ => D.bind fun _ => V

abbrev headF (V : UFrame J) (D : UFrame Δ) := mainU.bind fun _ => D.bind fun _ => V
abbrev tableF (U : UFrame I) (V : UFrame J) (D : UFrame Δ) := (headF V D).bind fun _ => cupF U

abbrev tableBranch (U : UFrame I) (V : UFrame J) (D : UFrame Δ) :
    mainU.Branch (tableF U V D) :=
  (launch V D).trans (.left _ fun _ => cupF U)

abbrev Head (J Δ : Type) := Σ _ : MainIdx, Σ _ : Δ, J
abbrev Table (I J Δ : Type) := Σ _ : Head J Δ, Cup I

variable {field : J → Donor K} (ws : ∀ j, Wave g s q (field j) I)

def timing (Δ) : Sked g s q (Table I J Δ) :=
  .pack fun x => (ws x.2.2).cup.sked


lemma timing_ready (V : UFrame J) (D : UFrame Δ)
    (h : ∀ j, (ws j).OK U) : (timing ws Δ).Ready (tableBranch U V D) :=
  (Sked.pack_ready (headF V D) (xs := fun x => (ws x.2.2).cup.sked)
    (w := fun _ => cupF U)
    (fun _ => (h _).cup.sked)).before _

lemma timing_reads (x : Head J Δ) :
    (timing ws Δ).glow.Reads (ws x.2.2).cup.glow (fun i => ⟨x,i⟩) :=
  ⟨fun _ => rfl, fun i => (ws x.2.2).cup.drop_solo i⟩

variable (U V) (D : UFrame Δ)

def cupTempo : Tempo (cupF U) := mainTempo.right U
def labTempo : Tempo (labF U) := (cupTempo U).right mainU
def tableTempo : Tempo (tableF U V D) := (cupTempo U).right (headF V D)

lemma main_ci : mainU.CI := by unfold mainU; infer_instance

lemma head_ci : (headF V D).CI := by
  let := main_ci
  unfold headF; infer_instance

variable [StandardLaw]

lemma cupTempo_valid : (cupTempo U).Valid :=
  StandardLaw.main_valid.play _

lemma labTempo_valid : (labTempo U).Valid :=
  (cupTempo_valid U).play _

lemma tableTempo_valid : (tableTempo U V D).Valid :=
  (cupTempo_valid U).play _

lemma cupTempo_reads (i) : Tempo.Sync (fun j => ⟨i,j⟩) (cupTempo U) mainTempo :=
  StandardLaw.main_valid.sample U i

lemma labTempo_reads (i) : Tempo.Sync (fun j => ⟨i,j⟩) (labTempo U) (cupTempo U) :=
  (cupTempo_valid U).sample _ i

lemma tableTempo_reads (i) : Tempo.Sync (fun j => ⟨i,j⟩) (tableTempo U V D) (cupTempo U) :=
  (cupTempo_valid U).sample _ i

lemma roll_le_lab : mainTempo.roll (labBranch U) ≤ labTempo U := by
  rw [Tempo.roll_left]
  exact Tempo.left_le_right StandardLaw.main_valid (cupTempo_valid U)

lemma roll_le_table : mainTempo.roll (tableBranch U V D) ≤ tableTempo U V D := by
  rw [← Tempo.roll_trans, Tempo.roll_left]
  exact Tempo.left_le_right (StandardLaw.main_valid.play _) (cupTempo_valid U)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
