module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twin

/-!
# Wider coordinates about a given spin

Once we have determined a pairing at a paired spark, we need access
to the *same pairing* after enlarging either palette. We'll compare
via one-slot enlargements. We also use fresh stars in each slot to
control arbitrary direction prices.

Here is just the palette geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}

structure Coord (g : Config F) where
  lhs : Face
  rhs : Face
  color : Col → g.clock.Color

namespace Coord

variable (w : Coord g)

abbrev x : Swatch g := ⟨w.lhs,w.color⟩
abbrev y : Swatch g := ⟨w.rhs,w.color⟩
abbrev xy : Swatch g := ⟨w.lhs ∪ w.rhs,w.color⟩

instance : Preorder (Coord g) where
  le u v := u.x ≤ v.x ∧ u.y ≤ v.y
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩

abbrev home (b : Spark g) : Coord g :=
  ⟨b.face,b.twin.face,b.colors⟩

/-- Acceptability on a window. -/
structure In (b : Spark g) (area : g.clock.Color → Prop) : Prop where
  extensions : home b ≤ w
  xslot : w.lhs.slots = {b.slot}
  yslot : w.rhs.slots = {b.twin.slot}
  all : w.xy.All area

lemma left : w.x ≤ w.xy :=
  ⟨Finset.subset_union_left, fun _ _ => rfl⟩

lemma right : w.y ≤ w.xy :=
  ⟨Finset.subset_union_right, fun _ _ => rfl⟩

variable {w} {b : Spark g} {area : g.clock.Color → Prop}

lemma xy_mono {z : Coord g} (h : w ≤ z) : w.xy ≤ z.xy :=
  ⟨Finset.union_subset_union h.1.1 h.2.1, fun i hi =>
    (Finset.mem_union.mp hi).elim (h.1.2 i) (h.2.2 i)⟩

lemma home_in (h : b.All area) : (home b).In b area :=
  ⟨le_rfl,b.slots,b.twin.slots,fun i _ => h i⟩

lemma In.bridge {z : Coord g} (h : w.In b area) (k : z.In b area) (l : w ≤ z) :
    ∃ u : Coord g, u.In b area ∧ w ≤ u ∧ u ≤ z ∧ u.lhs = w.lhs ∧ u.rhs = z.rhs := by
  let u := { z with lhs := w.lhs }
  have a : w ≤ u := ⟨⟨le_rfl,l.1.2⟩,l.2⟩
  have m : u ≤ z := ⟨⟨l.1.1,fun _ _ => rfl⟩,le_rfl⟩
  exact ⟨u,⟨h.extensions.trans a,h.xslot,k.yslot,k.all.mono (xy_mono m)⟩,
    a,m,rfl,rfl⟩

lemma slots_union (A B : Face) : Face.slots (A ∪ B) = A.slots ∪ B.slots :=
  Finset.image_union A B

lemma slot_eq {A : Face} {n} (h : A.slots = {n}) {i} (hi : i ∈ A) : i.1 = n := by
  have : i.1 ∈ A.slots := Finset.mem_image_of_mem Prod.fst hi
  rwa [h,Finset.mem_singleton] at this

lemma separated {A B : Face} {n m} (ne : n ≠ m) (ha : A.slots = {n}) (hb : B.slots = {m}) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun _ i j => ne ((slot_eq ha i).symm.trans (slot_eq hb j))

lemma In.sep (h : w.In b area) : Disjoint w.lhs w.rhs :=
  separated (Nat.ne_of_lt (Nat.lt_succ_self _)) h.xslot h.yslot

lemma of_swatches {u v : Swatch g}
    (lx : b.swatch ≤ u) (ly : b.twin.swatch ≤ v)
    (ux : u.shape.slots = {b.slot}) (vy : v.shape.slots = {b.twin.slot})
    (hu : u.All area) (hv : v.All area) :
    ∃ z : Coord g, z.In b area ∧ u ≤ z.x ∧ v ≤ z.y ∧ z.lhs = u.shape ∧ z.rhs = v.shape := by
  let z : Coord g := ⟨u.shape,v.shape,(u.patch v).color⟩
  have d := separated (Nat.ne_of_lt (Nat.lt_succ_self _)) ux vy
  have h : u ≤ z.x := ⟨le_rfl,(Swatch.left u v).2⟩
  have k : v ≤ z.y := ⟨le_rfl,(Swatch.right d).2⟩
  exact ⟨z,⟨⟨lx.trans h,ly.trans k⟩,ux,vy,hu.patch hv⟩,h,k,rfl,rfl⟩

lemma In.enlarge {u v : Spark g} (h : w.In b area)
    (ux : u.slot = b.slot) (vy : v.slot = b.twin.slot)
    (hu : u.All area) (hv : v.All area)
    (dx : Disjoint u.face w.lhs) (dy : Disjoint v.face w.rhs) :
    ∃ z : Coord g, z.In b area ∧ w ≤ z ∧ u.swatch ≤ z.x ∧ v.swatch ≤ z.y := by
  obtain ⟨z,hz,a,c,-⟩ := of_swatches
    (h.extensions.1.trans (w.x.left u.swatch))
    (h.extensions.2.trans (w.y.left v.swatch))
    (by
      change Face.slots (w.lhs ∪ u.face) = _
      rw [slots_union,h.xslot,u.slots,ux,Finset.union_idempotent])
    (by
      change Face.slots (w.rhs ∪ v.face) = _
      rw [slots_union,h.yslot,v.slots,vy,Finset.union_idempotent])
    ((h.all.mono w.left).patch (fun i _ => hu i))
    ((h.all.mono w.right).patch (fun i _ => hv i))
  exact ⟨z,hz,⟨(Swatch.left ..).trans a,(Swatch.left ..).trans c⟩,
    (Swatch.right dx.symm).trans a,(Swatch.right dy.symm).trans c⟩

lemma In.lefts (h : w.In b area) : b.hub ∈ w.lhs := h.extensions.1.1 b.hub_mem
lemma In.rights (h : w.In b area) : b.twin.hub ∈ w.rhs := h.extensions.2.1 b.twin.hub_mem

lemma In.center_left (h : w.In b area) : w.color b.hub = b.center :=
  (h.extensions.1.2 _ b.hub_mem).symm.trans b.colors_hub

lemma In.center_right (h : w.In b area) : w.color b.twin.hub = b.center :=
  (h.extensions.2.2 _ b.twin.hub_mem).symm.trans b.twin.colors_hub

lemma In.synced (h : w.In b area) (rat : w.xy.Rational) :
    ∃ a : Swatch.Beam b w.x, ∃ c : Swatch.Beam b.twin w.y,
      w.x.Length a.vector = w.y.Length c.vector := by
  obtain ⟨a⟩ := Swatch.exists_beam h.extensions.1 (rat.mono w.left)
  obtain ⟨c⟩ := Swatch.exists_beam h.extensions.2 (rat.mono w.right)
  refine ⟨a,c,?_⟩
  rw [a.length, c.length, Swatch.total, Swatch.total]
  rfl

end Coord
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
