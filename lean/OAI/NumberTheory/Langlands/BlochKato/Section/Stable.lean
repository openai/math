module

public import OAI.NumberTheory.Langlands.BlochKato.Section.FreshSpan

/-!
# Coherence of tensors on ray spans
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {X : Type*} [MetricSpace X] [Zero X] [MulAction Sym X]

/-- Tensor on independent supports. We don't assume the target lies
inside the hull. -/
structure Tiles (S : Set X) (T : X → X → X) : Prop where
  right {x} : x ∈ S → T x 0 = x
  left {y} : y ∈ S → T 0 y = y
  dist_sq {s t} (hs : Local s) (ht : Local t) (d : Disjoint s t)
    {x x' y y'} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ S) (hy' : y' ∈ S)
    (i : Supports s x) (i' : Supports s x') (j : Supports t y) (j' : Supports t y') :
    dist (T x y) (T x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2

structure Stable (S : Set X) (T : X → X → X) : Prop extends Tiles S T, Portable S, RaySpan S

variable {S : Set X} {T U : X → X → X} {x x' y y' : X} {s t : Set Wire}

theorem Tiles.dist_eq (h : Tiles S T) (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ S) (hy' : y' ∈ S)
    (d : Apart (x,x') (y,y')) :
    dist (T x y) (T x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨s,t,hs,ht,a,b,d⟩ := d
  rw [supports_prod] at a b
  exact h.dist_sq hs ht d hx hx' hy hy' a.1 a.2 b.1 b.2

namespace Stable

variable (h : Stable S T)
include h

theorem flip : Stable S (fun x y => T y x) :=
  ⟨⟨h.left, h.right, fun {_ _} hs ht d {_ _ _ _} hx hx' hy hy' i i' j j' =>
    (h.dist_sq ht hs d.symm hy hy' hx hx' j j' i i').trans (add_comm ..)⟩,
    h.toPortable,h.toRaySpan⟩

theorem dist_right (hx : x ∈ S) (hy : y ∈ S) (hy' : y' ∈ S) (d : Apart x y) (d' : Apart x y') :
    dist (T x y) (T x y') = dist y y' := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_eq hx hx hy hy' (by simp [d,d'])]
  simp

theorem step (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) :
    dist (T x y) y = dist x 0 := by
  simpa only [h.left hy] using h.flip.dist_right hy hx h.zero d.symm
    ((h.localizes hy).apart fun g _ => h.zero_sym g)

theorem iso (hs : Local s) (hx : x ∈ S) (i : Supports s x) :
    IsoPart (away S s) (T x) :=
  fun _ hy _ hy' => h.dist_right hx hy.1 hy'.1 (hy.2.of_support hs i).symm (hy'.2.of_support hs i).symm

variable [CAT0 X]

theorem eq (hs : Local s) (hx : x ∈ S) (i : Supports s x)
    {f : X → X} (hf : IsoPart (away S s) f) (he : f 0 = x)
    (b : ℝ) (k : ∀ y ∈ away S s, dist (f y) y ≤ b) :
    Set.EqOn (T x) f (away S s) := by
  refine (h.toPortable.ray_away h.toRaySpan hs).unique (h.iso hs hx i) hf
    ((h.right hx).trans he.symm) (dist x 0 + b) ?_
  intro y hy
  refine (dist_triangle_right _ _ y).trans (add_le_add ?_ (k y hy))
  exact (h.step hx hy.1 (hy.2.of_support hs i).symm).le

theorem unique (k : Tiles S U) (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) : T x y = U x y := by
  obtain ⟨s,t,hs,ht,i,j,d⟩ := d
  have k : Stable S U := ⟨k,h.toPortable,h.toRaySpan⟩
  exact h.eq hs hx i (k.iso hs hx i) (k.right hx) (dist x 0)
    (fun _ hz => (k.step hx hz.1 (hz.2.of_support hs i).symm).le)
    ⟨hy,hs.apart_set.mpr ⟨t,ht,j,d.symm⟩⟩

theorem comm (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) : T x y = T y x :=
  h.unique h.flip.toTiles hx hy d

/-- Naturality wrt embedding into a larger product system. -/
theorem natural {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0 Y] [MulAction Sym Y]
    {R : Set Y} {V : Y → Y → Y} (k : Stable R V)
    {f : X → Y} (hf : Isometry f) (he : f 0 = 0)
    (hm : Set.MapsTo f S R)
    (ha : ∀ x ∈ S, ∀ y ∈ S, Apart x y → Apart (f x) (f y))
    (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) :
    f (T x y) = V (f x) (f y) := by
  obtain ⟨s,t,hs,ht,i,j,d⟩ := d
  have fresh (z) (hz : z ∈ away S s) := ha x hx z hz.1 (hz.2.of_support hs i).symm
  suffices Set.EqOn (fun z => f (T x z)) (fun z => V (f x) (f z)) (away S s) from
    this ⟨hy,hs.apart_set.mpr ⟨t,ht,j,d.symm⟩⟩
  refine (h.toPortable.ray_away h.toRaySpan hs).unique ?_ ?_ ?_ (dist x 0 + dist (f x) 0) ?_
  · intro a ha b hb
    rw [hf.dist_eq, h.iso hs hx i ha hb]
  · intro a ha b hb
    rw [k.dist_right (hm hx) (hm ha.1) (hm hb.1) (fresh a ha) (fresh b hb), hf.dist_eq]
  · rw [h.right hx, he, k.right (hm hx)]
  · intro z hz
    refine (dist_triangle_right _ _ (f z)).trans ?_
    rw [hf.dist_eq, h.step hx hz.1 (hz.2.of_support hs i).symm, k.step (hm hx) (hm hz.1) (fresh z hz)]

theorem smul (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) (g : Sym) :
    g • T x y = T (g • x) (g • y) :=
  h.natural h (h.toPortable.isometry g) (h.zero_sym g) (fun _ => h.mem_sym g)
    (fun _ _ _ _ d => d.smul g) hx hy d

theorem supports (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y)
    (i : Supports s x) (j : Supports t y) : Supports (s ∪ t) (T x y) := by
  intro g hg
  rw [h.smul hx hy d, i g (fun w k => hg w (.inl k)), j g (fun w k => hg w (.inr k))]

theorem apart (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y) {z : X}
    (i : Apart z x) (j : Apart z y) : Apart z (T x y) :=
  (i.prod j).map (fun b => T b.1 b.2) (fun g => (h.smul hx hy d g).symm)

theorem assoc (m : ∀ x ∈ S, ∀ y ∈ S, Apart x y → T x y ∈ S)
    {z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (d : Apart x y) (d' : Apart x z) (d'' : Apart y z) :
    T (T x y) z = T x (T y z) := by
  obtain ⟨s,t,hs,ht,a,j,dd⟩ := (d'.symm.prod d''.symm).symm
  obtain ⟨i,i'⟩ := supports_prod.mp a
  have b : Supports s (T x y) := by simpa using h.supports hx hy d i i'
  have f (r) (hr : r ∈ away S s) : T y r ∈ S ∧ Apart x (T y r) := by
    have v := (hr.2.of_support hs i').symm
    exact ⟨m y hy _ hr.1 v, h.apart hy hr.1 v d (hr.2.of_support hs i).symm⟩
  refine h.eq hs (m x hx y hy d) b (f := fun r => T x (T y r)) ?_ (by rw [h.right hy])
    (dist x 0 + dist y 0) ?_ ⟨hz,hs.apart_set.mpr ⟨t,ht,j,dd.symm⟩⟩
  · intro r hr q hq
    rw [h.dist_right hx (f r hr).1 (f q hq).1 (f r hr).2 (f q hq).2, h.iso hs hy i' hr hq]
  · intro r hr
    refine (dist_triangle _ (T y r) r).trans ?_
    rw [h.step hx (f r hr).1 (f r hr).2, h.step hy hr.1 (hr.2.of_support hs i').symm]

/-- Naturality for a local isometry moving only states touching s. -/
theorem gate (hs : Local s) (hy : y ∈ away S s) (hx : x ∈ S) (i : Supports s x)
    {f : X → X} (hf : Isometry f) (hm : f x ∈ S) (j : Supports s (f x))
    (he : ∀ z ∈ away S s, f z = z) :
    f (T x y) = T (f x) y := by
  symm
  refine h.eq hs hm j (f := fun z => f (T x z))
    (fun _ a _ b => (hf.dist_eq ..).trans (h.iso hs hx i a b))
    (by rw [h.right hx]) (dist x 0) ?_ hy
  intro z hz
  conv_lhs => arg 2; rw [← he z hz]
  rw [hf.dist_eq]
  exact (h.step hx hz.1 (hz.2.of_support hs i).symm).le

end Stable

end OAI.NumberTheory.Langlands.BlochKato.Section
