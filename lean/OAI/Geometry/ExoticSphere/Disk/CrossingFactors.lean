import OAI.Geometry.ExoticSphere.Disk.PlanarComposition
import OAI.Geometry.Skein.Projection.Braid
import OAI.Geometry.Skein.WritheShift

/-!
We specify the two crossing factors and the stacking identities for a turned strand.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel

open Set Function Diagram

namespace Barrel
open Skein.Projection.Braid

/-- Point on a strand in solid coordinates. -/
abbrev axisPoint (x : ℝ) (v : ℝ × ℝ) : Solid := ((x, v.1), v.2)

structure Strands (w : BarrelFrame) {I : Type} (pos : I → ℝ → ℝ × ℝ)
    (cs : List Crossing) : Prop extends Skein.Projection.Braid.Diagram pos cs where
  track : ∀ x ∈ Icc (-1) 1, ∀ v,
    axisPoint x v ∈ barrel ∩ Skein.TangleCategory.support w ↔ ∃ i, pos i x = v
  continuousOn (i) : ContinuousOn (pos i) (Icc (-1) 1)
  separate : ∀ x ∈ Icc (-1) 1, Injective (fun i => pos i x)

def CrossingData (w : BarrelFrame) (cs : List (ℕ × Bool)) : Prop :=
  ∃ (I : Type) (pos : I → ℝ → ℝ × ℝ) (xs : List Crossing),
    Strands w pos xs ∧ xs.map Crossing.code = cs

lemma Strands.crossingData {w : BarrelFrame} {I : Type} {pos : I → ℝ → ℝ × ℝ} {cs}
    (h : Strands w pos cs) : CrossingData w (cs.map Crossing.code) :=
  ⟨_, _, _, h, rfl⟩

/-- Frame rotates with common profile across all strands. Used when all strands positively
oriented. Each turn contributes positively to self-writhe. -/
def WindingTurn (w : BarrelFrame) (k : ℤ) : Prop :=
  ∃ b : ℝ → ℝ, ContinuousOn b (Icc (-1) 1) ∧
    b (-1) = 0 ∧ b 1 = -(k : ℝ) ∧
    ∀ x ∈ barrel ∩ Skein.TangleCategory.support w,
      Skein.SeparatingCut.Phases.unitDirection (w x vertical) = Skein.FramedCurve.spin
        (b (axisCoord x))

end Barrel

namespace Matching
open AnnularWords (writheShift)

def sign (e : Bool) : ℤ := if e then 1 else -1

def crossingOrder (v e : Bool) : List (ℕ × Bool) :=
  if v then [(0, e), (1, e)] else [(1, e), (0, e)]

/-- Shift of smoothing i when p is oriented crossing sign. -/
def shift (p i : Bool) : Degree :=
  writheShift ((if i then 1 else 0) - (if p then 1 else 0))

/-- Disk realizations, with crossing rules. -/
structure CrossingLaws (F : Skein.TangleOperad)
    (P : F.OperadLaws) extends PlanarRealization F P where
  blue_turn {q : Ends} {w n} (k : Barrel.Tangle q w) :
    q.l.signs = [true] → CrossingData w [] → WindingTurn w n →
    toGradedRealization.Pure q (.through 1) (k.value F) (0, -n)
  single {q : Ends} {w} (k : Barrel.Tangle q w) {a b e : Bool} :
    q.l.signs = [a, b] → CrossingData w [(0, e)] → PositiveVertical w →
    ∃ x : Bool → F.disk q,
      (∀ i, toGradedRealization.Pure q (.smoothing e i) (x i) (shift (if a = b then e else !e) i)) ∧
      (F.disk q).FormsTriangle (x true) (k.value F) (x false)
  red_blue {l m r : Barrel.Boundary} {w} (k : Barrel.Tangle ⟨m, r⟩ w) {s u v e : Bool} :
    m.signs = capCupThroughRow true s v → CrossingData w (crossingOrder v e) → PositiveVertical w →
    ∀ {x d}, Realizes ⟨l, m⟩ (.capCupThrough u v) x d →
    ∀ g, Realizes ⟨l, r⟩ (.capCupThrough u (!v))
      (((P.composeDisks l m r g).left (k.value F)).dotted x) (d + writheShift (-Matching.sign (if s then e else !e)))
  red_turn {l m r : Barrel.Boundary} {w} (k : Barrel.Tangle ⟨m, r⟩ w) {e : Bool} :
    m.signs = [true, true] → CrossingData w [(0, e), (0, e)] → WindingTurn w (Matching.sign e) →
    ∀ {x d}, Realizes ⟨l, m⟩ .capCup x d →
    ∀ g, Realizes ⟨l, r⟩ .capCup
      (((P.composeDisks l m r g).left (k.value F)).dotted x) (d + writheShift (-2*Matching.sign e))

namespace CrossingLaws

variable {F : Skein.TangleOperad} {P : F.OperadLaws} (Q : CrossingLaws F P)
variable {q : Ends} {w : BarrelFrame} {a b e : Bool}

lemma tri (k : Barrel.Tangle q w) (h : q.l.signs = [a, b]) (rate : CrossingData w [(0, e)])
    (s : PositiveVertical w)
    {d} {x y z : F.disk q}
    (l : Q.Pure q (.smoothing e true) x (d + shift (if a = b then e else !e) true))
    (m : (F.disk q).ShiftedIso (k.value F) y d)
    (r : Q.Pure q (.smoothing e false) z (d + shift (if a = b then e else !e) false)) :
    (F.disk q).FormsTriangle x y z := by
  obtain ⟨_, f, t⟩ := Q.single k h rate s
  exact t.shift (((f true).compare l).cast (add_sub_cancel_right ..)).shiftedIso m
    (((f false).compare r).cast (add_sub_cancel_right ..)).shiftedIso

lemma tri_zero (k : Barrel.Tangle q w) (h : q.l.signs = [a, b]) (rate : CrossingData w [(0, e)])
    (s : PositiveVertical w)
    {x z : F.disk q}
    (l : Q.Pure q (.smoothing e true) x (shift (if a = b then e else !e) true))
    (r : Q.Pure q (.smoothing e false) z (shift (if a = b then e else !e) false)) :
    (F.disk q).FormsTriangle x (k.value F) z :=
  Q.tri k h rate s (l.cast (zero_add _).symm) (.refl ..) (r.cast (zero_add _).symm)

end CrossingLaws
end Matching

namespace Barrel

lemma CrossingData.one {w : BarrelFrame} {v : ℝ × ℝ}
    (h : ∀ x ∈ Icc (-1) 1, ∀ u, axisPoint x u ∈ barrel ∩ Skein.TangleCategory.support w ↔ u = v) :
    CrossingData w [] := by
  refine ⟨Unit, fun _ _ => v, [], ?_, rfl⟩
  exact {
    differentiable := fun _ _ _ => differentiableAt_const _
    injective := fun _ _ _ _ _ => Subsingleton.elim ..
    sorted := .nil
    crossings := by simp
    complete := by intro _ _ i j t; exact False.elim (t.ne (Subsingleton.elim ..))
    track := fun _ hx _ => (h _ hx _).trans
      ⟨fun e => ⟨(), e.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
    continuousOn := fun _ => continuousOn_const
    separate := fun _ _ _ _ _ => Subsingleton.elim ..
  }

lemma CrossingData.axis {w : BarrelFrame}
    (h : ∀ x ∈ barrel, x ∈ Skein.TangleCategory.support w ↔ x = axisPoint (axisCoord x) (0, 0)) :
    CrossingData w [] := by
  apply one (v := (0, 0))
  intro x hx u
  constructor
  · rintro ⟨k, m⟩
    exact congrArg (fun y : Solid => (y.1.2, y.2)) ((h _ k).mp m)
  · rintro rfl
    have k : axisPoint x (0, 0) ∈ barrel :=
      ⟨abs_le.mpr hx, by simp [normalCoords, Skein.FramedFamily.zip2_zero]⟩
    exact ⟨k, (h _ k).mpr rfl⟩

end Barrel
end Disk

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Matching
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel

open Skein.CylinderReparam
open AnnularWords (writheShift)

variable {F : Skein.TangleOperad}

/-- Associativity of X stacking, including dots of first slot. Any spacing on either side. -/
def AssociativeStack (P : F.OperadLaws) : Prop :=
  ∀ l m n r g h i j {I : Type} (x : (F.disk ⟨l, m⟩).Dotted I) y z,
    (((P.composeDisks l n r g).left z).dotted
      (((P.composeDisks l m n h).left y).dotted x)).DotIsomorphic
    (((P.composeDisks l m r i).left (F.composeDiskObjects m n r j y z)).dotted x)

namespace PlanarRealization

variable {P : F.OperadLaws} (Q : PlanarRealization F P)

def Keeps (m r : Barrel.Boundary) (z : F.disk ⟨m, r⟩) : Prop :=
  ∀ {l b x d}, Q.Pure ⟨l, m⟩ b x d → b.InjectiveBoundary →
    ∀ g : OrderedPair, Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (S := F.disk ⟨l, r⟩)
      (F.composeDiskObjects l m r g x z)

/-- Criterion for an elementary crossing. -/
structure CrossingFactor (m r : Barrel.Boundary) (e : Bool) (b : Coloring Empty)
    (z : F.disk ⟨m, r⟩) :
    Prop where
  keeps : Q.Keeps m r z
  pair : ∃ i j, Q.Pure ⟨m, r⟩ (.through m.n) i 0 ∧
    Q.Pure ⟨m, r⟩ b j (writheShift (-Matching.sign e)) ∧
    (if e then (F.disk ⟨m, r⟩).FormsTriangle i z j else (F.disk ⟨m, r⟩).FormsTriangle j z i)

structure CrossingFactors (m r : Barrel.Boundary) (e : Bool) (a b : Coloring Empty)
    (z : F.disk ⟨m, r⟩) (d : Degree) :
    Prop where
  factors :
    ∃ n A B, Q.CrossingFactor m n e a A ∧ Q.CrossingFactor n r e b B ∧
      Q.Keeps m r (F.composeDiskObjects m n r .half A B) ∧
      Nonempty ((F.disk ⟨m, r⟩).ShiftedIso (F.composeDiskObjects m n r .half A B) z d)

structure DoubleCrossingLaws : Prop where
  pure {q : Ends} {b x d} :
    Q.Pure q b x d → b.InjectiveBoundary → Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (S := F.disk q) x
  concentrated {q : Ends} {a b x y} :
    Q.Pure q a x 0 → Q.Pure q b y 0 →
    ∀ {g} {f : (F.disk q).cohomology x y}, Morita.Homogeneous g f → f ≠ 0 → g.1 = 0
  stable : AssociativeStack P
  blue_turn {q : Ends} {w n} (k : Barrel.Tangle q w) :
    q.l.signs = [true] → CrossingData w [] → WindingTurn w n →
    Q.Pure q (.through 1) (k.value F) (0, -n)
  single {q : Ends} {w} (k : Barrel.Tangle q w) {a b e : Bool} :
    q.l.signs = [a, b] → CrossingData w [(0, e)] → PositiveVertical w →
    ∃ x : Bool → F.disk q,
      (∀ i, Q.Pure q (.smoothing e i) (x i) (shift (if a = b then e else !e) i)) ∧
      (F.disk q).FormsTriangle (x true) (k.value F) (x false)
  crossingOrder_read {m r : Barrel.Boundary} {w} (k : Barrel.Tangle ⟨m, r⟩ w) {s v e : Bool} :
    m.signs = capCupThroughRow true s v → CrossingData w (crossingOrder v e) → PositiveVertical w →
    Q.CrossingFactors m r e (Coloring.capCupThrough (!v) (!v)).erase (Coloring.capCupThrough v v).erase
      (k.value F) (writheShift (Matching.sign e - Matching.sign (if s then e else !e)))
  turn_read {m r : Barrel.Boundary} {w} (k : Barrel.Tangle ⟨m, r⟩ w) {e : Bool} :
    m.signs = [true, true] → CrossingData w [(0, e), (0, e)] → WindingTurn w (Matching.sign e) →
    Q.CrossingFactors m r e Coloring.capCup.erase Coloring.capCup.erase
      (k.value F) (0, -2*Matching.sign e)

end PlanarRealization

end Disk.Matching

end

end OAI.Geometry.ExoticSphere
