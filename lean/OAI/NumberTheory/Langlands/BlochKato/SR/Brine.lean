module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Leaves
public import OAI.NumberTheory.Langlands.BlochKato.SR.Finale

/-!
# The plus gauge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen
variable (T : Screen B S) (o : Bool) (i : T.I)

abbrev wing := T.insert i (T.bedJoin o)

def flap : (T.panel i T.bed) →+ (T.tile i) :=
  combine (fun y => y ∘ (T.bedJoin o).right) (fun _ _ => rfl)

/-- Projection to oriented wing. -/
def tailFin : Map (T.reg i T.bed).lab (T.tile i).lab :=
  ⟨(T.wing o i).r, trivial⟩

end Screen

namespace Venue

variable (A : Venue T) (o : Bool)

/-- Extra-marker reading. -/
def salt (i) : T.Vial i (T.reg i T.bed) :=
  fun l => A.honey i T.bed o l +
    combine ((T.flap o i) ∘ Prod.snd) (fun _ _ => rfl)

/-- The plus gauge on the straight meter. -/
abbrev brine (i) := A.gauge o (A.salt o i)

lemma residue_salt :
    Residue (X := T.Y i) (Y := T.panel i T.bed) (Z := T.reg i T.bed)
      (T.shell i T.bed) (A.seed i o) (A.salt o i) :=
  fun _ => ⟨T.flap o i, fun _ => rfl⟩

lemma row_salt (r i l) :
    A.row o r i l = Tone.single (A.salt o i l) r := rfl

lemma salt_onto (i l) : Function.Surjective (A.salt o i l) := by
  intro z
  obtain ⟨x,e⟩ := (T.wing o i).gate.surjective (((0 : T.Y i),0), z)
  refine ⟨x, ?_⟩
  change A.seed i o l ((T.wing o i).gate x).1.1 + ((T.wing o i).gate x).2 = z
  rw [e]
  simp

theorem Good.row_budget {A : Venue T} (h : A.Good) {s : ℝ} (hs : 0 ≤ s) (i l) :
    Piping (T.E i).X (T.reg i T.bed) (A.row o s i l) (s^2) := by
  rw [A.row_salt, ← mul_one (s^2), ← h.toRunning.rate_block i]
  exact Piping.single _ hs _ (A.salt_onto o i l)

theorem Good.row_limited {A : Venue T} (h : A.Good) {s : ℝ} (hs : 0 ≤ s) :
    (A.row o s).Limited s where
  good i l := (h.row_budget o hs i l).good
  speed i l := le_of_sq_le_sq (h.row_budget o hs i l).norm.le hs

end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
