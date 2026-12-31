module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast
public import OAI.NumberTheory.Langlands.UltraRealization.Ultra

/-!
# Bare, baseline, edited and rendered degrees

Formula names at words for working with the commitments to
permanent rigs, to stakes, and to edits. An arena is called a loop
if its bare degrees recover the permanent-rig degrees and its grove
degrees are defined by the total stake perturbation (totalized
at this point; concavity still to prove).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

section
variable {X : Type} [MetricSpace X]

/-- Both objectives with added terms. -/
def bump (D : DegreePair X) (w : Bool → X → ℝ) : DegreePair X where
  h := D.h.perturb (w false)
  v := D.v.perturb (w true)
  nonempty := D.nonempty

lemma bump_side (D : DegreePair X) (w) (b) :
    (bump D w).side b = (D.side b).perturb (w b) := by cases b <;> rfl


lemma orient_bump (D : DegreePair X) (w) (o : Bool) :
    (if o then (bump D w).swap else bump D w) =
      bump (if o then D.swap else D) (fun b => w (o ^^ b)) := by cases o <;> rfl

end


namespace Screen
variable (T : Screen B S) (o : Bool) (i : T.I)

/-- Permanent degrees on any label register and rig. -/
def held {X : Lab finiteKit} (rig : (T.view o i).remote.Refs X) :=
  bump ((T.view o i).free X) fun b => (T.view o i).remote.value b rig

/-- Permanent degrees on the register. -/
abbrev keep (a : T.R) := T.held o i (T.house i o a)

lemma keep_flip (a) : T.keep true i a = (T.keep false i a).swap := rfl

end Screen


namespace Venue
variable (A : Venue T)

/-- Stakes total in the horizontal orientation o. -/
def bass (o : Bool) (i : T.I) (x : T.W i a) : ℝ :=
  ∑ j ∈ Finset.range (A.s.K+1), stakeW A.s.C j * A.stakeJ o i x (5*j)

/-- Edit entries, not centered. -/
def melody (o : Bool) (q : Edit T a) (b : Bool) (i : T.I) (x : T.W i a) : ℝ :=
  (if b then 0 else q.fill * A.s.vac * A.s.P * A.axis o i (q.axis i) x) +
  T.relative o i b q.age (q.rel i) x +
  ∑ j, T.relative o i b (q.ages j) (q.priv j i) (T.meter i x (q.meter j))

end Venue

namespace Render
variable (r : Render a)

def arrayZero (i : T.I) := T.chart i r.kit (r.cov 0)

def padFee (b : Bool) (i : T.I) := ((r.E i).free _).side b (r.arrayZero i)

/-- All added entries, including the (small) free degree of the array. -/
def tune (b : Bool) (i : T.I) (x : T.W i a) :=
  r.padFee b i + (r.A.bass (r.o ^^ b) i x + r.A.melody r.o r.q b i x)

/-- Rendered degrees on the desk (without meter array). -/
def desk (i : T.I) : DegreePair (T.W i a) :=
  bump (T.keep r.o i a) fun b => r.tune b i

end Render

namespace Arena
variable (A : Arena T)

def bass (o : Bool) : A.g.X a → ℝ :=
  A.collect (A.toVenue.bass o)

def tune (o : Bool) (q : Edit T a) (b : Bool) (x) :=
  A.bass (o ^^ b) x + A.delta o q b x

abbrev corePair (o : Bool) (a : T.R) :=
  if o then (A.bare a).swap else A.bare a

structure Loop : Prop where
  good : A.toVenue.Good
  tracks a : Tracks T.U (A.rough a)
  full a : (tracks a).ur.Full
  recovers a : ∃ ch cv,
    (tracks a).ur.RecoversPair (A.bare a) (fun i => T.keep false i a) ch cv
  music a : A.g.d a = bump (A.bare a) A.bass


lemma Loop.music_oriented {A : Arena T} (l : A.Loop) (o a) :
    (A.G o).d a = bump (A.corePair o a) (fun b => A.bass (o ^^ b)) := by
  change (if o then (A.g.d a).swap else A.g.d a) =
      bump (if o then (A.bare a).swap else A.bare a) _
  rw [l.music]
  exact orient_bump ..

lemma edited_eq (o) (q : Edit T a) :
    A.edited o q = bump ((A.G o).d a) (A.delta o q) := rfl

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
