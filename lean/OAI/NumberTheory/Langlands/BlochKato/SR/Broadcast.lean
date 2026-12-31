module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Deck
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tracks
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Recovery sketch interface

An arena's recordings can be lifted simultaneously (by `send`) to
renders of any edit (we only ask for no privates here). Also renders
sketch all degrees to within the tax.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render
variable (r : Render a) (i : T.I)

abbrev World := State (T.E i).X (r.full i).lab
abbrev engage := fun y => r.ins i y 0

theorem engage_iso : Isometry (r.engage i) :=
  Isometry.of_dist_eq fun _ _ => dist_tens_tens_right ..


abbrev score : DegreePair (r.World i) := (r.E i).obj (r.plan i)

end Render


namespace Arena
variable (A : Arena T)

abbrev Clips (a : T.R) := A.g.X a → ∀ i, T.W i a

abbrev rough (a : T.R) : A.Clips a := fun x i => A.rep i x

/-- Render clips into full-array states. -/
def play (r : Render a) (send : A.Clips a) (x : A.g.X a) (i) : r.World i :=
  r.engage i (send x i)

/-- Sketch and lifting, possibly different clips for lifting (but the
same across all edits). -/
structure Plays (r : Render a) (send : A.Clips a)
    (D : DegreePair (A.g.X a)) (ch cv : T.I → ℝ) : Prop
    extends SketchPair T.U (A.play r (A.rough a)) D r.score ch cv r.tax where
  hum {x} : x ∈ D.dom →
    Hums T.U D.h (fun i => (r.score i).h) ch x (A.play r send x) ∧
    Hums T.U D.v (fun i => (r.score i).v) cv x (A.play r send x)

structure Songs (send : A.Clips a) : Prop where
  sees x : A.Sees x (send x)
  play (o) {q : Edit T a} [IsEmpty q.Id] : q.Valid →
    ∀ N, ∃ ch cv, A.Plays (A.render o q N) send (A.edited o q) ch cv


structure Broadcast : Prop where
  tracks a : Tracks T.U (A.rough a)
  songs a : ∃ send : A.Clips a, A.Songs send
  quiet o (a : T.R) : A.edited o (0 : Edit T a) = (A.G o).d a
  zero o (a : T.R) : A.Guarantees o (0 : Edit T a) 0

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
