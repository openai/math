module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Coord

/-!
# Copying a mixer

For exchange, we'll compare at a mixer with matching swatches:
copy colors and also rays, hence panel lengths. This does not mean
the appointments/decks/etc. are literally copies; it's just for
geometric criteria.

(The two auxiliary tests in the safe-form condition don't use
exchange directly. Their names need not allow this copying when
performed simultaneously.)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Coord

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}

structure Collimation (w : Coord g) where
  pair : w.lhs ≃ w.rhs
  names (i) : i.val.2 = (pair i).val.2
  colors (i : w.lhs) : w.color i = w.color (pair i)

namespace Collimation

variable {w : Coord g} (c : w.Collimation)

lemma lengths (x : w.lhs → ℚ) (y : w.rhs → ℚ)
    (h : ∀ i, x i = y (c.pair i)) :
    w.x.Length x = w.y.Length y := by
  funext j
  apply Fintype.sum_equiv c.pair
  intro i
  dsimp only [Coord.x,Coord.y]
  rw [h i, c.colors]

def beam {u : Spark g} (r : Swatch.Beam u w.x) : Swatch.Beam u.twin w.y where
  vector j := r.vector (c.pair.symm j)
  pos _ := r.pos _
  length := by
    rw [← c.lengths r.vector _ (by simp),r.length,Swatch.total,Swatch.total]
    rfl

lemma match_beam {u : Spark g} (r : Swatch.Beam u w.x) (i) :
    r.vector i = (c.beam r).vector (c.pair i) := by simp [beam]

end Collimation

variable {area : g.clock.Color → Prop} {b : Spark g}

lemma copied (x : Swatch g)
    (lx : b.swatch ≤ x) (sx : x.shape.slots = {b.slot}) (hx : x.All area) :
    ∃ w : Coord g, w.In b area ∧ Nonempty w.Collimation ∧ x ≤ w.x := by
  let toL (i : Col) := (b.slot,i.2)
  let toR (i : Col) := (b.twin.slot,i.2)
  let w : Coord g :=
    ⟨x.shape, x.shape.image toR, fun i => x.color (toL i)⟩
  have same i (hi : i ∈ x.shape) : toL i = i := Prod.ext (slot_eq sx hi).symm rfl
  have land i (hi : i ∈ w.rhs) : toL i ∈ x.shape := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    change toL j ∈ _
    rwa [same j hj]
  have right_slot i (hi : i ∈ w.rhs) : i.1 = b.twin.slot := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    rfl
  have le : x ≤ w.x := ⟨le_rfl,fun i hi => congrArg x.color (same i hi).symm⟩
  have ry : b.twin.swatch ≤ w.y := by
    have t i (hi : i ∈ b.twin.face) : toL i ∈ b.face :=
      b.star.mem_face.mpr ⟨rfl,(b.twin.star.mem_face.mp hi).2⟩
    refine ⟨fun i hi => Finset.mem_image.mpr ⟨_,lx.1 (t i hi),
      Prod.ext (b.twin.star.mem_face.mp hi).1.symm rfl⟩,
      fun i hi => lx.2 _ (t i hi)⟩
  refine ⟨w,⟨⟨lx.trans le,ry⟩,sx,?_,?_⟩, ?_,le⟩
  · ext j
    rw [Face.slots, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact right_slot i hi
    · rintro rfl
      exact ⟨_,ry.1 b.twin.hub_mem,rfl⟩
  · intro i hi
    apply hx
    rcases Finset.mem_union.mp hi with h | h
    · rwa [same _ h]
    · exact land i h
  · let E : w.lhs ≃ w.rhs :=
      { toFun := fun i => ⟨toR i,Finset.mem_image_of_mem _ i.property⟩
        invFun := fun i => ⟨toL i,land i i.property⟩
        left_inv := fun i => Subtype.ext (same i i.property)
        right_inv := fun i => Subtype.ext (Prod.ext (right_slot i i.property).symm rfl) }
    exact ⟨⟨E,fun _ => rfl,fun _ => rfl⟩⟩

lemma Collimation.includes {w : Coord g} (c : w.Collimation) (h : w.In b area)
    {u : Spark g} (s : u.slot = b.slot) (ux : u.swatch ≤ w.x) :
    u.twin.swatch ≤ w.y := by
  let i (j : u.twin.face) : Col := (u.slot,j.val.2)
  have ui j : i j ∈ u.face := u.star.mem_face.mpr
    ⟨rfl,(u.twin.star.mem_face.mp j.property).2⟩
  let k j : w.lhs := ⟨i j,ux.1 (ui j)⟩
  have pair j : (c.pair (k j)).val = j.val :=
    Prod.ext
      ((slot_eq h.yslot (c.pair (k j)).property).trans
        (((u.twin.star.mem_face.mp j.property).1.trans (congrArg Nat.succ s)).symm))
      (c.names _).symm
  have sub (j : u.twin.face) : j.val ∈ w.rhs := pair j ▸ (c.pair (k j)).property
  have col (j : u.twin.face) : u.twin.colors j = w.color j :=
    (ux.2 _ (ui j)).trans ((c.colors (k j)).trans (congrArg _ (pair j)))
  exact ⟨fun j hj => sub ⟨j,hj⟩,fun j hj => col ⟨j,hj⟩⟩

/-- Insert an auxiliary pair with identical colors. -/
lemma insert_pair (hb : b.All area) {u : Spark g} (hu : u.All area)
    (s : u.slot = b.slot) (d : Disjoint b.face u.face) :
    ∃ w : Coord g, w.In b area ∧ Nonempty w.Collimation ∧ home u ≤ w := by
  obtain ⟨w,h,⟨c⟩,l⟩ := copied (area := area) (b := b) _ (b.swatch.left u.swatch)
    (by
      change Face.slots (b.face ∪ u.face) = _
      rw [slots_union, b.slots, u.slots, s, Finset.union_idempotent])
    (Swatch.All.patch (x := b.swatch) (y := u.swatch) (P := area) (fun i _ => hb i) (fun i _ => hu i))
  have uk := (Swatch.right (x := b.swatch) (y := u.swatch) d).trans l
  exact ⟨w,h,⟨c⟩,uk,c.includes (u := u) h s uk⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Coord
