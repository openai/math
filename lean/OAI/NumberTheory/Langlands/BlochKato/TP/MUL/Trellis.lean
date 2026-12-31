module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Promulgate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# The redundant cut at a chart corner

Removing it leaves a forest slot; in particular the triple slot at
this corner is equivalent to a regular one.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Fabric

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]

/-- The cut set is equivalent to a forest, uniformly in wefts. -/
def Trellis (S : Set (HD I K)) : Prop :=
  ∃ L ⊆ S, Forest (hRoad I K) L ∧
    ∀ {R : Type} [Ring R] (F : Fabric R (HD I K)), F.HWeft → F.Covers S L

private theorem Trellis.of_guard {L} (ok : Forest (hRoad I K) L) {c}
    (h : ∀ {R : Type} [Ring R] (F : Fabric R (HD I K)), F.HWeft → F.Guard L c) :
    Trellis (insert c L) := by
  refine ⟨L,Set.subset_insert _ _,ok,fun F w => Covers.ofGuards ?_⟩
  rintro a (rfl | ha) hn
  · exact h F w
  · exact F.guard_mem ha hn

namespace Duo

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem trellis_forest (d : Duo I K) : Forest (hRoad I K) d.cuts :=
  ((Spindle.tag _ d.b.pole_nonneg).mark_at (by simpa using d.xy) d.a.pole_nonneg).forest

end

variable {d : Duo I K} {E : HS I K}

theorem Charts.trellis (h : d.Charts E) (nn : 0 ≤ E) (sh : E.Short) :
    Trellis (insert (seam d.x d.y E) d.cuts) := by
  have t : LoomTree (P := HP I K) (hRoad I K) _ _ :=
    LoomTree.edge d.xy nn sh sh.turn
  have a := d.a.pole_nonneg
  have b := d.b.pole_nonneg
  cases h with
  | forward h =>
      rw [cuts, Set.pair_comm, Set.insert_comm]
      exact Trellis.of_guard (by rw [Set.pair_comm]; exact t.forest_insert_mark _ a)
        (fun _ w => w.guard (.seam_mark d.xy nn a sh) h)
  | backward h =>
      rw [cuts, Set.insert_comm]
      exact Trellis.of_guard (by rw [Set.pair_comm]; exact t.forest_insert_mark _ b)
        (fun _ w => w.guard (.seam_mark d.xy nn b sh) h)
  | grip h =>
      exact Trellis.of_guard d.trellis_forest
        (fun _ w => w.grip d.xy nn sh a b h)
  | reverse h =>
      rw [← seam_turn, ← d.cuts_swap]
      exact Trellis.of_guard d.swap.trellis_forest
        (fun _ w => w.grip d.xy.symm (turn_nonneg.mpr nn) sh.turn b a h)

end Duo

variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {r : Rates K} {a : Dust F}

/-- Readiness given detection, forest regularity and weft. -/
theorem Entry.Valid.ready {p : Entry I K} (h : p.Valid r)
    (raw : ∀ u, F.Spots {p.wall} (p.tests u))
    (fog : ∀ u s, (a.fog s).Spots {p.wall} (p.tests u))
    (good : ∀ S, Forest (hRoad I K) S → a.Good S)
    (weft : F.HWeft) (xweft : a.X.HWeft) :
    p.Ready a where
  good := good _ (Spindle.edge h.1 h.2.nn h.2.short).forest
  raw := raw
  fog := fog
  corner d e t := by
    have k : Trellis (p.cut d) := by
      unfold Entry.cut Entry.wall
      rw [←e.1, ←e.2]
      exact t.trellis h.2.nn h.2.short
    obtain ⟨L,i,f,c⟩ := k
    exact ⟨L,i,good L f,c F weft,c _ xweft⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
