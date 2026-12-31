module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Wavefront suppression

Contract for angular suppression in a balanced exposure
(ADS janchor). Despite high oscillator levels and two-family
interactions, these terms cannot widen the angular rate at MID.

The result is organized to apply to **any** expression built
from the indicated operations, graded by an `Ink`, i.e. just
the multiset of the letters used. For the intended application,
work with *nominal* profiles; in particular retime hard solver
inputs and outputs (as in `ShelfLife.hard`).

* `GroceryTheory` gives closure and a narrow angular width at MID.
* This is exact in the effective ring; e.g., a low output width
  stays low even for large inputs in the admissible class. No
  constants depending on the word length or on the number of
  differentiations are needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section

variable [Zoom]

/-- Check a scalar condition entrywise. -/
abbrev comps (P : (K4 → KC) → Prop) (f : MF) :=
  ∀ i j, P (fun X => f X i j)

variable [Request] [Design] [Forecast]

/-- Closure up to a balanced exposure. `G` is unscaled;
the fields `f` etc. here are Penrose-scaled. -/
structure ShelfLife (s : Stage) (b : Book) (G : Rest) (w : ℝ)
    (e : Ink b.Wave) (Shelf : Ink b.Wave → (K4 → KC) → Prop) : Prop where
  -- Conclusions
  clear {m : Ink b.Wave} : m ≤ e → b.Clear m → m.word = 0
  mid {m f} : Shelf m f → m ≤ e →
    ∀ x u : K, Price 0 x → Hol (onSlice f) (disc w x ×ˢ disc w u)

  -- Calculus
  const (c : KC) : Shelf 0 (fun _ => c)
  zero (m) : Shelf m 0
  add {m f g} : Shelf m f → Shelf m g → Shelf m (f + g)
  smul {m f} (c : KC) : Shelf m f → Shelf m (c • f)
  mul {m n f g} : Shelf m f → Shelf n g → Shelf (m + n) (f * g)
  D {m f} (i : Fin 4) : Shelf m f → Shelf m (Cal.D i f)

  -- Pilot and reset
  gc : comps (Shelf 0) (s.keys G).G.gc
  gi : comps (Shelf 0) (fun X => ((s.keys G).G.gc X)⁻¹)
  mu : Shelf 0 (s.keys G).G.mu
  mui : Shelf 0 (fun X => ((s.keys G).G.mu X)⁻¹)
  awake {z : ℝ} {h : MF} : z ≤ s.bandN → Soft.Awake w z h →
    comps (Shelf 0) (penF s.α h)

  -- Soft solvers
  narrow {m : Ink b.Wave} {f} : m.word = 0 →
    Still f → UniformZ w f → (∀ X, f X ≠ 0 → Price 0 (X 2)) →
    Shelf m f
  drum {m : Ink b.Wave} {o : K} :
    (o = 1 ∨ o = -1) → m.word = 0 → Soft.Drum s o 0 w (Shelf m)

  -- Hard solver
  hard {m} {r : K} {l : Label} {Y f : MF} {a : KC}
    (sector : b.Sector s m)
    (price : Price (s.fy 0.1) r)
    (label : l = s.frame.lab (b.charge m.word + (r, 0)))
    (slot :
      (Y = 0 ∧ a = 0 ∧ s.Audible l ∧ s.Gap l (s.fy 0.1)) ∨
      ∃ j : Voice, j.Valid l ∧ s.Tuned (l.note j) ∧
        Y = (s.keys G).pin (l.note j) ∧
        ∃ i : b.Wave, |l.q| = (b.lab s i).q ∧
          Price 0 (l.pitch - b.pitch s i) ∧ j.level = (b.voice i).level)
    (source : s.hard l f) (sym : SymF f)
    (shelf : comps (Shelf m) (s.frame.modulate (-r) f)) :
    comps (Shelf m) (s.frame.modulate (-r) ((s.keys G).G.answer Y f a).1)

end

class GroceryTheory : Prop where
  market [Zoom] [Request] [Design] [Forecast]
    {s : Stage} (hs : s.Valid) {b : Book}
    (hb : b.Valid s) (wf : b.ReserveWF s)
    {e : Ink b.Wave} (ex : b.Exposure s e)
    {G : Rest} (hg : s.Timber G)
    {w : ℝ} (pos : 0 < w) (hi : w ≤ s.fy s.b')
    (plane : s.toPlane.Valid w) (width : UniformZ w G.g) :
    ∃ Shelf, ShelfLife s b G w e Shelf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
