module

public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.Ring

/-!
# Interpolation through lattice maps of BT spaces

With binary sup + shift preservation, a map is interpolation convex.
With inf + shift preservation it's interpolation concave. With both it's affine.

A binary operation with both in each variable is **jointly affine**.
The cone lattice formulas suffice; no continuity, metric bounds,
or relation between the valuations required.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BT

variable {X Y Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

section
variable [Charted X] [Charted Y]

theorem map_apt_le_of_sup (f : X → Y)
    (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (ht : ∀ a t, f (shift a t) = shift (f a) t)
    (x y : X) (r : Ramp) :
    f (apt x y r) ≤ apt (f x) (f y) r := by
  have mon : Monotone f := fun _ _ h =>
    sup_eq_right.mp ((hs ..).symm.trans (congrArg f (sup_eq_right.mpr h)))
  apply (isGLB_apt ..).2
  rintro _ ⟨t,rfl⟩
  dsimp only
  rw [← ht,← ht,← hs]
  exact mon ((isGLB_apt ..).1 (Set.mem_range_self t))

theorem map_apt_ge_of_inf (f : X → Y)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (ht : ∀ a t, f (shift a t) = shift (f a) t)
    (x y : X) (r : Ramp) :
    apt (f x) (f y) r ≤ f (apt x y r) := by
  have mon : Monotone f := fun _ _ h =>
    inf_eq_left.mp ((hi ..).symm.trans (congrArg f (inf_eq_left.mpr h)))
  apply (isLUB_apt ..).2
  rintro _ ⟨t,rfl⟩
  dsimp only
  rw [← ht,← ht,← hi]
  exact mon ((isLUB_apt ..).1 (Set.mem_range_self t))
end

structure MapsLatShift (f : X → Y) : Prop where
  sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b
  inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  move : ∀ a t, f (shift a t) = shift (f a) t

theorem MapsLatShift.monotone {f : X → Y} (h : MapsLatShift f) : Monotone f :=
  fun _ _ e => sup_eq_right.mp ((h.sup ..).symm.trans (congrArg f (sup_eq_right.mpr e)))

theorem MapsLatShift.map_apt [Charted X] [Charted Y]
    {f : X → Y} (h : MapsLatShift f)
    (x y : X) (r : Ramp) : f (apt x y r) = apt (f x) (f y) r :=
  (map_apt_le_of_sup _ h.sup h.move ..).antisymm (map_apt_ge_of_inf _ h.inf h.move ..)

variable [Flat X] [Flat Y] [Flat Z]
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [BTMetric X] [BTMetric Y] [BTMetric Z]

theorem MapsLatShift.map_interp {f : X → Y} (h : MapsLatShift f)
    (x y : X) (t : ℝ) : f (interp x y t) = interp (f x) (f y) t := by
  rw [interp_eq_apt,interp_eq_apt,h.map_apt]

theorem interp_bi_lat (f : X → Y → Z)
    (l : ∀ y, MapsLatShift (fun x => f x y))
    (r : ∀ x, MapsLatShift (f x))
    (a b : X) (u v : Y) (t : ℝ) :
    f (interp a b t) (interp u v t) = interp (f a u) (f b v) t := by
  wlog h : 0 ≤ t ∧ t ≤ 1 generalizing t
  · rw [← interp_clamp a,← interp_clamp u,← interp_clamp (f a u)]
    exact this _ ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  let w := interp u v t
  have e (s : ℝ) :
      interp (f (shift a (t*s)) u) (f (shift b (t*s-s)) v) t =
      interp (f a u) (f b v) t := by
    rw [(l u).move,(l v).move,interp_shift_shift _ _ h.1 h.2,
      show (1-t)*(t*s)+t*(t*s-s)=0 by ring,shift_zero]
  rw [(l w).map_interp]
  apply le_antisymm
  · apply (isLUB_interp _ _ h.1 h.2).2
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← (l w).move, ← (l w).move, ← (l w).inf]
    unfold w
    rw [(r _).map_interp,← e s]
    exact interp_mono ((l _).monotone inf_le_left) ((l _).monotone inf_le_right) _
  · apply (isGLB_interp _ _ h.1 h.2).2
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← (l w).move, ← (l w).move, ← (l w).sup]
    unfold w
    rw [(r _).map_interp,← e s]
    exact interp_mono ((l _).monotone le_sup_left) ((l _).monotone le_sup_right) _

end OAI.NumberTheory.Langlands.BT
