module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Maps

/-! Packing and walking on frames. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Wiring in packed coordinates. -/
@[oom_inline] abbrev PackedGraph := Frame f.D f.B t.Z

/-- Pack wiring by mixer. -/
def packGraph (g : f.Graph) (i : t.Index) : t.PackedGraph :=
  g.pack (t.mix i).get

/-- Reexpress graph after packing by tabulating map of shifts. -/
@[wire_rule] lemma packGraph_gates :
    Gates (fun p : f.Graph × t.Index => t.packGraph p.1 p.2)
      (toll c ⌜200000⌝) := by
  let conv (a : t.Index × f.X) := (t.mix a.1).get.symm a.2
  change Gates (fun p : f.Graph × t.Index =>
    let shift := tabulate c conv (fun bd : f.B × Port f.D =>
      (p.2, (p.1.dart bd.1 bd.2).2))
    (⟨fun b d => ((p.1.dart b d).1, shift (b, d))⟩ : t.PackedGraph)) _
  wire; oom

/-- Batch of walks with common path. -/
def walk (path : List (Port f.D)) (g : t.PackedGraph)
    (pts : f.B → f.B × t.Z) : f.B → f.B × t.Z :=
  fun b => g.walk path (pts b)

/-- Walk in parallel from many points: batch lookup darts at each step. -/
@[wire_rule] lemma walk_gates (path : List (Port f.D)) :
    Gates (fun p : t.PackedGraph × (f.B → f.B × t.Z) =>
      t.walk path p.1 p.2)
      (path.length * toll c ⌜200000⌝) := by
  induction path with
  | nil =>
    change Gates (@Prod.snd t.PackedGraph (f.B → f.B × t.Z)) _
    wire; oom
  | cons d path ih =>
    let step (p : t.PackedGraph × (f.B → f.B × t.Z)) :=
      let fetched := batch (fun b => p.1.dart b d) (fun b => (p.2 b).1)
      (p.1, fun b => ((fetched b).1, (fetched b).2 + (p.2 b).2))
    have hs : Gates step (toll c ⌜200000⌝) := by
      unfold step; wire; oom
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact Cost.map hs ih

/-- Stencil neighborhood locations per base. -/
def locations (g : t.PackedGraph) : f.B → t.stencil.H → f.B × t.Y :=
  t.stencil.loc g

@[wire_rule] lemma locations_gates : Gates t.locations (toll c ⌜210000⌝) := by
  change Gates (fun g : t.PackedGraph =>
    let w := fun h => t.walk (t.stencil.path h) g (fun b => (b, 0))
    fun b h => ((w h b).1, (w h b).2.1)) _
  wire; oom

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
