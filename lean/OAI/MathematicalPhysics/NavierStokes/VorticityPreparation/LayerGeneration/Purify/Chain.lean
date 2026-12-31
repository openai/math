module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.SpectralReadings
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Transcript


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify

open Set Metric
open scoped FastVector

/-! ## Chains of transcripts -/

namespace Tape.Raw
variable {d : Tape} {p : TierBudgets} {o l g} (h : d.Raw p o l g)
include h

lemma order : d.a ≤ d.b := sub_nonneg.mp h.time.1

lemma left : d.a ∈ d.I := left_mem_Icc.mpr h.order

lemma right : d.b ∈ d.I := right_mem_Icc.mpr h.order

end Tape.Raw

/-- One stroke transcript (two of these for each shear, one on
each side of the relabeling). -/
structure Log where
  tape : Tape
  fog : Tape.Fog

namespace Log

abbrev start (d : Log) := d.tape.Z d.tape.a
abbrev stop (d : Log) := d.tape.Z d.tape.b

structure Good (d : Log) (p : TierBudgets) (o : Op) (S : Set R3) : Prop where
  report : d.tape.Report p o false d.fog
  subset : S ⊆ d.tape.dom

def Then (d e : Log) (S : Set R3) : Prop :=
  ∀ i, EqOn (d.stop.get i) (e.start.get i) S

def Swap (d e : Log) {p : TierBudgets} (s : Setting p) (g : Shear) (S : Set R3) : Prop :=
  ∀ X ∈ S, ∀ i, e.start.get i X = g.mat s i X (d.stop.get i (g.back s X))

/-- On x-lines both relabeling matrix and jump are constant. -/
lemma Swap.line {d e : Log} {p : TierBudgets} {s : Setting p} {g S} (h : d.Swap e s g S)
    {X : R3} {t : ℝ} (hx : X + t • unitVec 0 ∈ S) (i) :
    e.start.get i (X + t • unitVec 0) =
      g.mat s i X (d.stop.get i (g.back s X + t • unitVec 0)) := by
  have hz : (X + t • unitVec 0 : R3) g.coord = X g.coord := by simp
  rw [h _ hx, Shear.mat_congr s i hz, Shear.back, Shear.back, Shear.jump_congr s hz,
    add_sub_right_comm]

end Log

variable {p : TierBudgets}

structure SortLog where
  scrub : Log
  mask : Log
  mask' : Log
  heat : Log
  tilt : Log
  tilt' : Log
  talk : Log
  heat' : Log

abbrev SortLog.start (d : SortLog) := d.scrub.start
abbrev SortLog.stop (d : SortLog) := d.heat'.stop

structure SortLog.Good (d : SortLog) (s : Setting p) (j : ℕ) (S : Set R3) : Prop where
  scrub : d.scrub.Good p .scrub S
  mask : d.mask.Good p (.shear .mask) S
  mask' : d.mask'.Good p (.shear .mask) S
  heat : d.heat.Good p .heat S
  tilt : d.tilt.Good p (.shear (.tilt (oddFlag j))) S
  tilt' : d.tilt'.Good p (.shear (.tilt (oddFlag j))) S
  talk : d.talk.Good p .talk S
  heat' : d.heat'.Good p .heat S

  to_mask : d.scrub.Then d.mask S
  swap_mask : d.mask.Swap d.mask' s .mask S
  to_heat : d.mask'.Then d.heat S
  to_tilt : d.heat.Then d.tilt S
  swap_tilt : d.tilt.Swap d.tilt' s (.tilt (oddFlag j)) S
  to_talk : d.tilt'.Then d.talk S
  to_heat' : d.talk.Then d.heat' S

structure AmpLog where
  scrub : Log
  amp : Log
  amp' : Log
  scrub' : Log

abbrev AmpLog.start (d : AmpLog) := d.scrub.start
abbrev AmpLog.stop (d : AmpLog) := d.scrub'.stop

structure AmpLog.Good (d : AmpLog) (s : Setting p) (i : ℕ) (S : Set R3) : Prop where
  scrub : d.scrub.Good p .scrub S
  amp : d.amp.Good p (.shear (.amplify (oddFlag i))) S
  amp' : d.amp'.Good p (.shear (.amplify (oddFlag i))) S
  scrub' : d.scrub'.Good p .scrub S

  to_amp : d.scrub.Then d.amp S
  swap_amp : d.amp.Swap d.amp' s (.amplify (oddFlag i)) S
  to_scrub' : d.amp'.Then d.scrub' S

/-! ## Sieves for LP -/

def Log.SourceSieve (d : Log) (s : Setting p) (X : R3) (keep : R2 → Prop) : Prop :=
  ∀ t ∈ d.tape.I,
    Sieve p .xy X (d.tape.Z t).W keep (p.b ^ 10) ∧
    Sieve p .xy X (d.tape.u t) keep (s.μ * p.b ^ 10) ∧
    ∀ z ∈ cube2 2, ‖plot .xy X (d.tape.u t) z‖ ≤ s.μ * p.b ^ (-3 : ℝ)

def Log.SmallLeak (d : Log) (s : Setting p) (i : ℕ) (X : R3) : Prop :=
  ∀ t ∈ d.tape.I,
    Sieve p .x X (d.tape.residue d.fog X t false)
      (fun q => |q 0| ≤ narrow p) (s.level i * p.b ^ 10)

structure SortLog.Sieved (d : SortLog) (s : Setting p) (Λ : Finset ℝ) (j : ℕ)
    (X : R3) : Prop where
  before : Sieve p .xy X d.talk.start.m (OffDouble p Λ j) (s.μ * p.b ^ 10)
  talk : d.talk.SourceSieve s X (OnEither p Λ j)
  heat : ∃ b, d.heat'.SourceSieve s X (OnDiag p Λ j b)
  after : Sieve p .xy X d.stop.m (fun q => |q 1| ≤ narrow p) (s.μ * p.b ^ 10)

structure AmpLog.Sieved (d : AmpLog) (s : Setting p) (i : ℕ) (X : R3) : Prop where
  scrub : d.scrub.SmallLeak s i X
  amp : d.amp.SmallLeak s i X
  amp' : d.amp'.SmallLeak s i X
  scrub' : d.scrub'.SmallLeak s i X

/-! ## Advancing -/

def audit (p : TierBudgets) (X : R3) := closedBall X (p.V ^ (0.651 : ℝ))

structure SpectralBudget.Rule (B : SpectralBudget p) (s : Setting p) (Λ : Finset ℝ) : Prop extends Account Λ B where
  sort {j} (hj : j < p.rounds) {S d} (hd : SortLog.Good d s j S)
    {X} (hs : audit p X ⊆ S) (hin : ∀ Y ∈ audit p X, B.HeadAt j Y d.start) :
    B.AmpAt j 0 X d.stop ∧ d.Sieved s Λ j X
  amp {j i} (hj : j < p.rounds) (hi : i < p.modules) {S d} (hd : AmpLog.Good d s i S)
    {X} (hs : audit p X ⊆ S) (hin : ∀ Y ∈ audit p X, B.AmpAt j i Y d.start) :
    B.AmpAt j (i + 1) X d.stop ∧ d.Sieved s i X

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
