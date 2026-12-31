module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Theory
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull

/-!
# Pointwise geometry criteria

Only single points are involved (except star stability between two).
A `Post` is the local geometry required of a marked point, and a
`Seat` is its specialization for horizontal stages. `Returns` is
a compatibility condition between two stages, about returning to
the earlier box from the later.

A `Probe` certifies a component of the transported normal. Here we
state it as a determinant test against an input meridian tangent:
an output displacement, taken back to input, should pair at full
strength with the tangent under the meridian area form. Crucially
we ask for such a displacement no bigger than even the short
unit (outside caps).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol
variable [Scale]

/-- Return from the second position to the first. We ask for global
regularity here, convenient because of the compact extensions in our
design. -/
structure Returns (x y : AsymptoticVector3) (b : AsymptoticVector3 → AsymptoticVector3) : Prop where
  center : b y = x
  reg : Regular b
  jet {v} : ‖v‖ < 1 → JetBound {v | ‖v‖ ≤ 1} (boxMap x y b) v 1

/-- Pair against a meridian tangent `(da, dz)` at `x`. -/
def ping (x : AsymptoticVector3) (da dz : 𝓡) (v : AsymptoticVector3) :=
  da * v 2 - dz * dArea x v

/-- This displacement is clearly heard: the pairing after pullback
has norm at least one. -/
def Loud (x : AsymptoticVector3) (da dz : 𝓡)
    (b : AsymptoticVector3 → AsymptoticVector3) (y v : AsymptoticVector3) :=
  1 ≤ ‖ping x da dz (dirDerivWithin univ v b y)‖

def arm (y : AsymptoticVector3) : AsymptoticVector3 := mk3 (hor y) 0

lemma norm_arm (y) : ‖arm y‖ = ‖L y‖ := by simp [arm, norm_asymptoticVector3, norm_L]

def LoudX (x : AsymptoticVector3) (da dz : 𝓡)
    (b : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) :=
  Loud x da dz b y (arm y)

def LoudZ (x : AsymptoticVector3) (da dz : 𝓡)
    (b : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) :=
  Loud x da dz b y (mk3 0 (K y))

def Probe (x : AsymptoticVector3) (da dz : 𝓡)
    (b : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) :=
  ∃ v, ‖v‖ ≤ shortLen y ∧ Loud x da dz b y v

lemma LoudX.probe {x da dz b y} (p : LoudX x da dz b y) (l : ‖L y‖ ≤ ‖K y‖) :
    Probe x da dz b y :=
  ⟨_, by rw [norm_arm]; exact le_min le_rfl l, p⟩

lemma LoudZ.probe {x da dz b y} (p : LoudZ x da dz b y) (l : ‖K y‖ ≤ ‖L y‖) :
    Probe x da dz b y := by
  refine ⟨_, ?_, p⟩
  simpa [norm_asymptoticVector3] using le_min l le_rfl

/-- Stars of the two points are consistent. -/
def Neighbors (x y : AsymptoticVector3) (cap cap' : Prop) : Prop :=
  ‖y - x‖ < longLen x →
    ‖L y‖ = ‖L x‖ ∧ ‖K y‖ = ‖K x‖ ∧ (cap' ↔ cap)

namespace Returns

variable {x y z : AsymptoticVector3} {b c : AsymptoticVector3 → AsymptoticVector3} (h : Returns x y b)
include h

lemma regular_box : Regular (boxMap x y b) := (regular_coord _).after (h.reg.after (regular_pos _))

lemma maps {v} (hv : ‖v‖ < 1) : ‖boxMap x y b v‖ < 1 := by
  have m := lip_origin_jet (h.regular_box.mono (subset_univ _)) (fun _ => h.jet) hv
  simpa [boxMap, h.center] using m.trans_lt hv

lemma cheap : Patch.Local (boxMap x y b) where
  reg := h.regular_box.mono (subset_univ _)
  maps := fun _ l => mem_small.mpr (h.maps (mem_small.mp l))
  jet _ := h.jet

lemma cell_map (hy : Spot y) {u} (l : u ∈ cell y) : b u ∈ cell x := by
  have m := h.maps l
  rwa [boxMap, hy.pos_coord] at m

omit h in
lemma box_comp (hy : Spot y) (v) :
    boxMap x z (b ∘ c) v = boxMap x y b (boxMap y z c v) := by
  simp [boxMap, hy.pos_coord]

lemma trans (hy : Spot y) (k : Returns y z c) : Returns x z (b ∘ c) where
  center := by rw [Function.comp_apply, k.center, h.center]
  reg := h.reg.after k.reg
  jet {v} hv := by
    rw [funext (box_comp hy)]
    exact (h.jet (k.maps hv)).comp (k.jet hv).map

omit h in
lemma self (hx : Spot x) : Returns x x id where
  center := rfl
  reg := .id
  jet {v} hv := by
    have e : boxMap x x id = id := funext fun v => hx.coord_pos v
    rw [e]
    exact JetBound.id_box hv.le

omit h in
lemma of_cell (hy : Spot y) (center : b y = x) (reg : Regular b)
    (e : ∀ ⦃z⦄, z ∈ cell y → b z = c z)
    (j : ∀ v, ‖v‖ < 1 → JetBound {v | ‖v‖ ≤ 1} (boxMap x y c) v 1) :
    Returns x y b where
  center := center
  reg := reg
  jet {v} hv := by
    refine (j v hv).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with w hw
    exact congrArg (coord x) (e (hy.pos_mem_cell.mpr hw))

end Returns

lemma coord_jet {x : AsymptoticVector3} {f : AsymptoticVector3 → AsymptoticVector3} {v}
    (jh : JetBound {v | ‖v‖ ≤ 1} (fun w => hor (f w)) v ‖L x‖)
    (jk : JetBound {v | ‖v‖ ≤ 1} (fun w => f w 2 - x 2) v ‖K x‖) :
    JetBound {v | ‖v‖ ≤ 1} (fun w => coord x (f w)) v 1 := by
  have j := (jh.sub (.const (hor x))).mono (max_le le_rfl (norm_L x).ge)
  have p := ((JetBound.const (L x)⁻¹).smul j).mono (by trop : ‖(L x)⁻¹‖ * ‖L x‖ ≤ 1)
  apply JetBound.pi zero_le_one
  intro i
  fin_cases i
  · exact p.apply 0
  · exact p.apply 1
  · exact ((JetBound.const (K x)⁻¹).mul jk).mono (by trop)

lemma jet_ax_pos (x : AsymptoticVector3) {v} (hv : ‖v‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun w => pos x w 2 - x 2) v ‖K x‖ := by
  simp only [pos_apply, len_2, add_sub_cancel_left]
  exact ((JetBound.const _).mul ((JetBound.id hv.le fun _ => id).apply 2)).mono (mul_one _).le

variable [Params]

structure Post (T : Turn) (m : 𝓡) (x : AsymptoticVector3) (cap : Prop) : Prop extends Spot x where
  bound : L x ≤ T.radius / 100
  L_ge : de (-60) ≤ ‖L x‖
  K_ge : de (-120) ≤ ‖K x‖
  reach : longLen x = max ‖K x‖ ‖m‖
  near : ‖K x‖ < 1 → L x ≤ T.radius * m / 100
  short : cap → ‖L x‖ < ‖K x‖ ∧ ‖L x‖ ≤ de (-40)

namespace Seat

variable {T : Turn} {x : AsymptoticVector3} (s : T.Seat x)
include s

lemma post [FarApart] (h : T.Good) : T.Post 1 x False where
  toSpot := s.toSpot
  bound := s.bound h
  L_ge := by rw [s.unit]; trop
  K_ge := s.K_ge
  reach := by rw [s.long, norm_one, max_eq_right s.vert_le]
  near _ := by rw [mul_one]; exact s.bound h
  short := False.elim

end Seat

/-!
## The pointwise itinerary criterion

This separates construction of nominal geometry from the tangent
plane regularity argument. `Visit` gives positions and returns, for
a single stretch node, relative to the **initial** point (before
both stretches). `Ready` requires, at each visited point, a post and
a probe (except possibly on caps). `Track` requires consistency also
with the range maps in a segment.

The itinerary does not depend on particular marks or plane fields.
We test the geometry on all single meridian inputs meeting the bend
hypothesis.
-/

@[ext] structure Visit where
  m : 𝓡
  posn : AsymptoticVector3 → AsymptoticVector3
  back : AsymptoticVector3 → AsymptoticVector3
  /-- Cap status on **input** point. -/
  cap : AsymptoticVector3 → Prop

def Visit.initial : Visit := ⟨1, id, id, fun _ => False⟩

abbrev Test (T : Turn) (x : AsymptoticVector3) (da dz : 𝓡) :=
  T.Bend (area x) (x 2) da dz

def admits (T : Turn) (x : AsymptoticVector3) := ∃ da dz, T.Test x da dz

/-- All required point tests at one node. -/
structure Ready (T : Turn) (v : Visit) : Prop where
  m_pos : 0 < v.m
  m_le : ‖v.m‖ ≤ 1
  m_ge : de (-60) ≤ ‖v.m‖
  left (x) : v.back (v.posn x) = x
  right (y) : v.posn (v.back y) = y
  reg : Regular v.back
  equiv (g : O2) (x) : v.back (g.act x) = g.act (v.back x)
  cap_equiv (g : O2) (x) : v.cap (g.act x) ↔ v.cap x
  post : ∀ ⦃x⦄, T.admits x → T.Post v.m (v.posn x) (v.cap x)
  ret : ∀ ⦃x⦄, T.admits x → Returns x (v.posn x) v.back
  star : ∀ ⦃x y⦄, T.admits x → T.admits y → Neighbors (v.posn x) (v.posn y) (v.cap x) (v.cap y)
  probe : ∀ ⦃x da dz⦄, T.Test x da dz → ¬v.cap x → Probe x da dz v.back (v.posn x)

/-- Compatibility of two visits with one return map. -/
structure Follows (T : Turn) (u v : Visit) (back : AsymptoticVector3 → AsymptoticVector3) : Prop where
  ret : ∀ ⦃x⦄, T.admits x → Returns (u.posn x) (v.posn x) back
  cap : ∀ ⦃x⦄, T.admits x → u.cap x → v.cap x

structure Track (T : Turn) (g : Seg) (v : Hyper ℕ → Visit) : Prop where
  radius : g.radius = T.radius
  m (i) : (v i).m = g.m i
  ready (i) : T.Ready (v i)
  follows {i j} : i ≤ j → T.Follows (v i) (v j) (g.back i j)

/-- Extra tests at terminal. -/
structure Arrival (T : Turn) (v : Visit) (ell : 𝓡 → 𝓡) : Prop where
  fits : ∀ ⦃x⦄, T.admits x →
    ell (v.posn x 2) ≤ T.radius * L (v.posn x) ∧
      L (v.posn x) ≤ T.radius * ell (v.posn x 2)
  gap : ∀ ⦃x⦄, T.admits x → ‖K (v.posn x)‖ = 1
  bulk : ∀ ⦃x da dz⦄, T.Test x da dz → |v.posn x 2| ≤ 0.95 →
    ¬v.cap x ∧ LoudX x da dz v.back (v.posn x)

/-- Sufficient criterion for a geometry program to work. -/
structure Itinerary (T : Turn) (g : Geometry) (u v : Hyper ℕ → Visit) : Prop where
  horizontal : g.h.Horizontal
  vertical : g.v.Vertical
  width : Width g.ell
  h : T.Track g.h u
  vtrack : T.Track g.v v
  entry : u 0 = Visit.initial
  junction : u g.h.n = v 0
  terminal : T.Arrival (v g.v.n) g.ell

end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
