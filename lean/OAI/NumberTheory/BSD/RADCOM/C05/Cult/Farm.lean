module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Shear
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# The orchard shift

`Farm` bundles grove data with choice of radius for positivity of the
lane weights. `Farm.shift` gives rank, weight, slope under shifts.
Also stability along trees of rank and lane mass.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
open Energy

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}

/-- The stage with a shift applied to it. -/
def weather (i : G.Tree W) (X : Form v) : Stage :=
  i.flow G.coords.axes (G.coords.lift X)

theorem weather_border (i : G.Tree W) (X : Form v) :
    (weather i X).border = i.border.flow G.coords.axes (G.coords.lift X) :=
  rfl

theorem weather_axes (i : G.Tree W) (X : Form v) :
    (weather i X).axes = i.axes :=
  rfl

variable [C.Tensor] [C.Length]

structure Farm (W : World T C) (G : Grove C v) where
  ok : G.OK W
  radius : ℝ
  radius_pos : 0 < radius
  weight_pos (X : Form v) (hx : 0 ≤ X) (hx' : X.dot 1 ≤ radius) (a : G.carrier.idx) :
    0 < (weather (G.first W) X).border.mass G.root.axes ((G.carrier.lane a).full W)

variable {X : Form v}

theorem stageValid (h : G.OK W) (i : G.Tree W) :
    i.Valid W.k G.work G.coords.axes :=
  i.reach.valid h.root

theorem lifted (h : G.OK W) (hx : 0 ≤ X) : Push W.k G.coords.axes (G.coords.lift X) :=
  ⟨h.coords.valid X, G.coords.lift_nonneg.mpr hx⟩

section
variable [HMat.RegionTheory]

theorem weatherZero (h : G.OK W) (i : G.Tree W) : weather i 0 = i.toStage := by
  rw [weather, map_zero, (stageValid h i).flow_zero]

theorem weatherValid (h : G.OK W) (i : G.Tree W) (hx : 0 ≤ X) :
    (weather i X).Valid W.k G.work G.coords.axes :=
  (stageValid h i).flow (lifted h hx)

variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Variation]

theorem weatherMassCont (h : G.OK W) (i : G.Tree W) {c : Carrier C} {u}
    (hu : Term W i.axes c u) :
    ContinuousOn (fun X => (weather i X).border.mass i.axes u) (Set.Ici 0) := by
  have ha : ContinuousOn (fun X => (weather i X).border.A) (Set.Ici 0) := by
    intro X hx
    exact (ContinuousAt.comp
      ((stageValid h i).flowable.continuousAt_A (lifted h hx).input)
      G.coords.lift.continuous.continuousAt).continuousWithinAt
  exact ((i.border.continuous_μ _).comp G.coords.lift.continuous).continuousOn.mul
    (hu.continuous_len.comp ha fun _ hx => (weatherValid h i hx).border.A)

open Filter Topology in
theorem Farm.nonempty (h : G.OK W) : Nonempty (Farm W G) := by
  have hp : ∀ᶠ X in 𝓝[≥] (0 : Form v), ∀ a,
      0 < (weather (G.first W) X).border.mass G.root.axes ((G.carrier.lane a).full W) := by
    refine eventually_all.mpr fun a => ?_
    have cont := weatherMassCont h (G.first W) (h.carrier.lane a).term 0 Set.self_mem_Ici
    rw [ContinuousWithinAt, weatherZero h] at cont
    exact cont (Ioi_mem_nhds (h.pos a))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨h, r/2, half_pos hr, fun X hx hx' => hball ⟨?_, hx⟩⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((Form.norm_le_dot_one hx).trans hx') (half_lt_self hr)
end

namespace Farm

variable (F : Farm W G)
include F

def shift : (G.orchard W).Shift where
  radius := F.radius
  r X i U := (weather i X).border.mass i.axes U.val
  w X a := (weather (G.first W) X).border.mass G.root.axes ((G.carrier.lane a).full W)
  g X a := (weather (G.first W) X).border.slopeForm G.coords G.root.axes (G.carrier.lane a)

theorem zero_dom : 0 ∈ F.shift.dom := by
  refine ⟨le_rfl, ?_⟩
  rw [map_zero]
  exact F.radius_pos.le

theorem r_eq (X) (i : G.Tree W) (U : G.Terms W) :
    F.shift.r X i U = (weather i X).border.mass i.axes U.val :=
  rfl

theorem g_eq (X a) :
    F.shift.g X a = (weather (G.first W) X).border.slopeForm G.coords G.root.axes
      (G.carrier.lane a) :=
  rfl

theorem w_root (X a) :
    F.shift.w X a = (weather (G.first W) X).border.mass G.root.axes
      ((G.carrier.lane a).full W) :=
  rfl

theorem w_pos (hx : X ∈ F.shift.dom) (a) : 0 < F.shift.w X a :=
  F.weight_pos X hx.1 hx.2 a

theorem stage (i : G.Tree W) : i.Valid W.k G.work G.coords.axes :=
  stageValid F.ok i

theorem push (hx : 0 ≤ X) : Push W.k G.coords.axes (G.coords.lift X) :=
  lifted F.ok hx

theorem has (i : G.Tree W) : W.Has i.axes :=
  (F.stage i).sub.trans F.ok.sub

theorem above {i j : G.Tree W} (le : i ≤ j) : W.Above i.axes j.axes :=
  ⟨F.has j, (Grove.le_iff.mp le).axes⟩

theorem carrier (i : G.Tree W) : G.carrier.Valid W i.axes :=
  F.ok.carrier.mono (F.above (G.first_le W i))

theorem lane (i : G.Tree W) (a) : (G.carrier.lane a).Valid W i.axes :=
  (F.carrier i).lane a

variable [HMat.RegionTheory]

theorem weather_zero (i : G.Tree W) : weather i 0 = i.toStage :=
  weatherZero F.ok i

theorem weather_valid (i : G.Tree W) (hx : 0 ≤ X) :
    (weather i X).Valid W.k G.work G.coords.axes :=
  weatherValid F.ok i hx

theorem r_zero : F.shift.r 0 = (G.orchard W).r := by
  funext i U
  rewrite [r_eq, F.weather_zero]
  rfl

theorem w_zero : F.shift.w 0 = (G.orchard W).w := by
  funext a
  rewrite [w_root, F.weather_zero]
  rfl

theorem g_zero : F.shift.g 0 = (G.orchard W).g := by
  funext a
  rewrite [g_eq, F.weather_zero]
  rfl

variable [C.Linear KB] [W.Good]
variable [T.Laws] [C.Ranked] [C.Ab]
  [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Compatible KB]
variable [Appending]

theorem mass_stable (hx : 0 ≤ X) {i j : G.Tree W} (le : i ≤ j)
    {c : Carrier C} {u} (hu : Term W i.axes c u) :
    (weather j X).border.mass j.axes u = (weather i X).border.mass i.axes u :=
  hu.mass_stable F.ok.sub (F.weather_valid i hx)
    ((Grove.le_iff.mp le).flow (F.stage i) (F.push hx))

theorem w_eq (i : G.Tree W) (hx : 0 ≤ X) (a) :
    F.shift.w X a = (weather i X).border.mass i.axes ((G.carrier.lane a).full W) :=
  (F.mass_stable hx (G.first_le W i) (F.lane _ a).term).symm

end Farm
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
