module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Key

/-!
# Exterior transport algorithm

We implement both phase and wave solves, including the leading term. Compare
the through-ray construction in PRS III and exterior expansions in V.K.
We evolve in two chamber coordinates on a rear ray (through the rim), but
only one on an outgoing ray. The solution will agree exactly in Cartesian
variables on overlaps of chambers; age cutoffs only take effect off overlaps.

In this file everything is at an ordinary site: fix medium, operator
and data; no asymptotics. This is useful both for exact synchronization
and for linear dependence of the first wave on the inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Lane geometry -/

/-- A leg of the ray in one chamber. -/
structure Leg where
  c : Bool
  i : UnitID
  h : Half

def here (i : UnitID) (h : Half) : Leg := ⟨i.origin, i, h⟩

variable (s : Site)

def place (p : Leg) : Label → ℝ → V 4 :=
  s.way.place p.c p.i

def cart (p : Leg) (l : Label) (t : ℝ) := putAt p.c (place s p l t)

open Classical in
def wayHalf (c : Bool) (i : UnitID) (l : Label) (t : ℝ) : Half :=
  if s.way.Out c i l t then .out else .back

/-- Open working leg, with room for cutoffs. -/
structure Clear (p : Leg) (l : Label) (t : ℝ) : Prop extends s.way.Pass p.c p.i l t where
  ext : place s p l t ∈ s.way.exterior p.c
  leg : wayHalf s p.c p.i l t = p.h
  size : s.way.size p.i l < 12
  age : p.i.age t < 3 * s.H p.i

/-- Brim crossing, in this chamber's time. -/
def meet (u : Cue) (p : Leg) (l : Label) : ℝ :=
  s.way.reach p.c p.i l (if p.c = u.side then u.size else 0.125 ^ 2 / u.size)

/-! ## Transport -/

inductive Voice
  | phase
  | wave
deriving DecidableEq

/-- Temporal normalization. -/
def denom (c : Bool) (y : V 4) : ℝ :=
  s.mint.D c y * (s.mint.lc c y).tc (grad (s.carrier ∘ putAt c) y)

def matrix (c : Bool) (y : V 4) :=
  (s.mint.lc c y).phaseRate (jCov (s.carrier ∘ putAt c) y)

def unit (v : Voice) (c : Bool) (y : V 4) : Wire SymIx :=
  match v with
  | .wave => ⟨matrix s c y, s.mint.T c y, (denom s c y)⁻¹⟩
  | .phase => ⟨0, 1, -(denom s c y)⁻¹⟩

def line (v : Voice) (p : Leg) (l : Label) (t : ℝ) :=
  unit s v p.c (place s p l t)

/-! ## Cutoffs -/

def fade (v : Voice) (i : UnitID) (t : ℝ) : ℝ :=
  match v with
  | .wave => Replay.veil (i.slot + s.wait i) t
  | .phase => Real.smoothTransition (2 * s.H i + 4 - i.age t)

def taper (v : Voice) (p : Leg) (l : Label) (t : ℝ) : ℝ :=
  Real.smoothTransition (11 - s.way.size p.i l) * fade s v p.i t

/-! ## Configuration -/

structure Plan where
  voice : Voice
  cue : Cue
  /-- On rear rays launch at the rim (as opposed to the inner seam). -/
  rim : Bool

/-- Data in the packet's own chamber. -/
abbrev Start := UnitID → Half → Label → ℝ → Ten ℝ

variable (a : Plan) (g : WaveFn) (d : Start)

def born (p : Leg) (l : Label) : ℝ :=
  if p.c = p.i.origin ∧ (p.h = .out ∨ a.rim = false) then s.way.seam p.i p.h
  else meet s a.cue p l

def source (p : Leg) (l : Label) (θ t : ℝ) :=
  g (cart s p l t, θ)

/-- Starting datum on a leg. On the far side, read off the brims in the
packet's own chamber (at the same Cartesian location). -/
def initial (p : Leg) (l : Label) (θ : ℝ) : Ten ℝ :=
  if p.c = p.i.origin then d p.i p.h l θ
  else
    let q := here p.i .back
    send (line s a.voice q l) (source s g q l θ) (born s a q l)
      (d p.i .back l θ) (meet s a.cue q l)

/-- Untapered value. -/
def raw (p : Leg) (l : Label) (θ : ℝ) : ℝ → Ten ℝ :=
  send (line s a.voice p l) (source s g p l θ) (born s a p l) (initial s a g d p l θ)

/-! ## Rendering -/

structure Shot where
  p : Leg
  l : Label
  t : ℝ

open Classical in
def aim (x : V 4) : Option Shot :=
  if h : ∃ e : Shot, Clear s e.p e.l e.t ∧ cart s e.p e.l e.t = x then some h.choose else none

/-- Use the tapered value in a clear lane and extend by zero. -/
def paint : WaveFn := fun z =>
  match aim s z.1 with
  | none => 0
  | some ⟨p, l, t⟩ => taper s a.voice p l t • raw s a g d p l z.2 t

private lemma source_zero (p : Leg) (l : Label) (θ : ℝ) : source s 0 p l θ = 0 := rfl

private lemma raw_add (d' : Start) (p : Leg) (l : Label) (θ t : ℝ) :
    raw s a 0 (d + d') p l θ t = raw s a 0 d p l θ t + raw s a 0 d' p l θ t := by
  unfold raw initial
  split <;> simp only [source_zero, send_free, Pi.add_apply, Matrix.mulVec_add]

private lemma raw_smul (c : ℝ) (p : Leg) (l : Label) (θ t : ℝ) :
    raw s a 0 (c • d) p l θ t = c • raw s a 0 d p l θ t := by
  unfold raw initial
  split <;> simp only [source_zero, send_free, Pi.smul_apply, Matrix.mulVec_smul]

/-- The source-free algorithm, bundled to record its linearity. -/
def free : Start →ₗ[ℝ] WaveFn where
  toFun := paint s a 0
  map_add' d d' := by
    funext z
    simp only [paint, Pi.add_apply]
    split
    · exact (add_zero _).symm
    · rw [raw_add, smul_add]
  map_smul' c d := by
    funext z
    simp only [paint, Pi.smul_apply, RingHom.id_apply]
    split
    · exact (smul_zero c).symm
    · rw [raw_smul, smul_comm c]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
