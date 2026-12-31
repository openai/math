module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# The gallery archive

An optical plate will be stored at the checkpoints in the exterior
iteration. Besides the mixed phase, we want to **keep local patches**
(islands) of the energy graph in the reference frame; there, angular
momentum has been amended to a new exact first integral on the cone
(ADS roptic). It wouldn't suffice to store a smooth representative of
the Hamiltonian and the first integral on such an island: we wouldn't
be able to recover exact conservation in later stages, when the
scale changes. Thus we have the stamp system (cf. ADS dstations).
We can paste in the patches again, and only need to store (rough
representatives of) background fields and markers, and **recipes** for
the patches. The latter will keep working even in the late-stage regime
where ancient stamps need to work in the standard geometry.

Here are all definitions needed for the real checkpoint. The main
condition is `Licensed`. Besides pasting patches, the decoding algorithm
enforces support conditions and symmetries (in the zoomed calculation).
The stored fields have certain bounds, and we also ask for a check
on the lowest jets of the mixed phase, used for invertibility of
the mixed transformation, etc.

Everything here is in ordinary reals, besides certain formulas for
parallel use in the symbol field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Patchwork -/

/-- Interval for allocating a stamp. Kept open; the patch itself is
further in, on a closed subinterval (`Inside`). -/
def Slot {R : Type} [LT R] (f : Frame R) (x : R) : Prop := f.lo < x ∧ x < f.hi

/-- Empty patch. -/
def blank {R : Type} [Zero R] : Graft R := ⟨0, 0, 0⟩

/-- Patch values assembled from a choice of patch at each point. -/
def samples {R : Type} (g : Pt R → Graft R) : Graft R :=
  ⟨fun z => (g z).cover z, fun z => (g z).H z, fun z => (g z).Y z⟩

open Classical in
def lookup (S : Set Stamp) (σ x : ℝ) : Graft ℝ :=
  if h : ∃ r ∈ S, Slot r.frame x then h.choose.render σ else blank

def gather (a : Hall ℝ) (S : Set Stamp) (σ : ℝ) : Graft ℝ :=
  samples fun z => lookup S σ (a.level z.1)

section
variable [Request] [Design] [Forecast] [Block] [Rules]

def allowed (p : Stage.Site) (r : Stamp) : Prop :=
  Rules.vortex p r ∨ Rules.island p r

structure Roll (p : Stage.Site) (a : Hall ℝ) (y : Almanac ℝ) (S : Set Stamp) : Prop where
  stamps : ∀ r ∈ S, allowed p r ∧ Dated a y r.frame
  slots : ∀ x r, r ∈ S → Slot r.frame x → ∀ t, t ∈ S → Slot t.frame x → r = t

end

/-! ## Background

The stored fields for this part are already continuous and bounded
and have exact periods at the *real* level. After a regularizing
filter we restore homogeneity; this decoding suffices also for
markers (scaled with degree zero).
-/

def rotR (θ : ℝ) (z : Pt ℝ) : Pt ℝ :=
  (Ax.rot θ z.1, fun i => Ax.rot θ (Fin.cons 0 z.2) i.succ)

def TurnR (ν t : ℝ) : Prop :=
  ∃ n : ℤ, ν*t / (2*Real.pi) = n

structure Brick (q ν m : ℝ) (f : Fn ℝ) : Prop where
  cont : Continuous f
  bounded (z) : |f z| ≤ q
  time : ∀ t, TurnR ν t → ∀ z, f (shift t z) = f z
  spin : ∀ θ, TurnR m θ → ∀ z, f (rotR θ z) = f z

abbrev Index := Fin 4 ⊕ Fin 3
abbrev Row (R : Type) := Index → R

def fuse {R : Type} (z : Pt R) : Row R := Sum.elim z.1 z.2

def unroll {R : Type} (x : Row R) : Pt R := (x ∘ Sum.inl, x ∘ Sum.inr)

def polish (X σ : ℝ) (f : Fn ℝ) : Fn ℝ :=
  filterRaw X (fun _ => σ) (f ∘ unroll) ∘ fuse

def conify {R : Type} [Field R] [Hall.Scalar R] (n : ℕ) (f : Fn R) : Fn R :=
  fun z => let r := Hall.length z.2; r^n * f (zoom r⁻¹ z)

/-! ## Masks for rehydration

Both reference energy and mixed phase use masks to recover
exact symmetry/support conditions on prescribed regions.
Each uses a radial transition and an additional marker.
Think of e.g. the far marker being different from one on some
region where we require the mixed phase to vanish exactly, not
just vanishing to high price.
-/

class Step (R : Type) where
  rise : R → R

instance : Step ℝ := ⟨Real.smoothTransition⟩
instance [Zoom] : Step K := ⟨K.smoothTransition⟩

section
variable {R : Type} [Field R] [Hall.Scalar R] [Step R]
open Step

def flags (f : Fn R) : Fn R := fun z => rise (2 * f z - 1)

def rim (X : R) : Fn R :=
  fun z => rise ((radius X - Hall.radius z.1) * X)

def notch (a : Hall R) (X : R) : Fn R :=
  fun z => rise ((a.level z.1 / hem X)^2 - 200^2)

def lip (a : Hall R) (X : R) : Fn R :=
  fun z => rise ((a.R z.1 - line X) * X)

end

/-! ## Rendering the plate -/

/-- Supporting fields of the patchwork. -/
structure Grounds (R : Type) where
  far : Fn R
  sky : Fn R
  phase : Fn R
  graph : Fn R
  axis : Fn R
deriving Inhabited

section
variable {R : Type} [Field R] [Hall.Scalar R] [Step R]
  (a : Hall R) (X : R) (p : Grounds R)

def phaseMask : Fn R := flags p.far * (rim X * notch a X)

def highMask : Fn R := lip a X * flags p.sky

/-- Mixed phase. -/
def mix : Fn R := phaseMask a X p * p.phase

/-- Background part of the energy graph, blended with its axial version. -/
def base : Fn R := p.axis + highMask a X p * (p.graph - p.axis)

def overlay (g : Graft R) (B : Fn R) : Fn R := g.H + (1 - g.cover) * B

/-- Assembly of all parts. -/
def plate (g : Graft R) : Plate R :=
  ⟨mix a X p, overlay g (base a X p)⟩

end

/-! ## The checkpoint -/

/-- Payload: supporting fields (pre-filter) and stamps. -/
structure Cache where
  draft : Grounds ℝ
  roll : Set Stamp
deriving Inhabited

def span {R : Type} [Field R] [Hall.Scalar R] (ν : R) : R :=
  (4 * Hall.Scalar.real Real.pi) / ν

/-- The low-jet check. The rendered jets must meet a power cap;
it suffices to test on a compact box. -/
def CheckJets (σ L ε : ℝ) (f : Fn ℝ) : Prop :=
  ∀ z : Pt ℝ, 1/2 ≤ ‖z.2‖ → ‖z.2‖ ≤ 2 →
    |z.1 0| ≤ L → Hall.radius z.1 ≤ 8 →
      ∀ n ≤ 2, ∀ v, ‖v‖ ≤ 1 → |Render.iterZ σ n f z v| ≤ ε

variable [Request] [Design] [Forecast] [Block]

/-- Cap, with a little reserve for future increases. -/
def cap {R : Type} [Field R] (a : Hall R) (X : R) : R :=
  tight a - X⁻¹

def limit {R : Type} [Field R] (X : R) : R :=
  X ^ c 81

def mesh {R : Type} [Field R] (X : R) : R :=
  (X ^ c 82)⁻¹

def pin {R : Type} [Field R] (X : R) : R :=
  (X ^ c 96)⁻¹

def rinse (n : ℕ) (X : ℝ) (f : Fn ℝ) : Fn ℝ :=
  conify n (polish X (mesh X) f)

def fields (X : ℝ) (u : Grounds ℝ) : Grounds ℝ where
  far := rinse 0 X u.far
  sky := rinse 0 X u.sky
  phase := rinse 1 X u.phase
  graph := rinse 1 X u.graph
  axis := rinse 1 X u.axis

/-- Reading including both filtered fields and slot lookup. -/
def showPlate (a : Hall ℝ) (X : ℝ) (u : Cache) : Plate ℝ :=
  plate a X (fields X u.draft) (gather a u.roll (pin X))

def showTarget (a : Hall ℝ) (X : ℝ) (u : Cache) : Fn ℝ :=
  targetR (pin X) (showPlate a X u)

structure Bricks (q ν m : ℝ) (u : Grounds ℝ) : Prop where
  far : Brick q ν m u.far
  sky : Brick q ν m u.sky
  phase : Brick q ν m u.phase
  graph : Brick q ν m u.graph
  axis : Brick q ν 0 u.axis

/-- Resident predicate. No stored comparison-energy checks here:
other parts of the iteration can use the same reading accessors
for their checkpoints. -/
structure Licensed [Rules] (p : Stage.Site) (a : Hall ℝ) (y : Almanac ℝ) (u : Cache) : Prop where
  roll : Roll p a y u.roll
  bricks : Bricks (limit y.X) y.time.inherited a.mz u.draft
  jets : CheckJets (pin y.X) (span y.time.inherited) (cap a y.X) (showPlate a y.X u).S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
