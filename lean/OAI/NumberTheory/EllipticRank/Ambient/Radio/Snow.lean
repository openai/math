module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Params
variable [PrismAPI] {z : Params} {p : HPrime} {c : z.Cell p} {I J : NSA.Obj.{0}}

/-- Agreement modulo land. -/
@[internal] def Same (X : z.Land p I) (x y : z.vec c I) : Prop :=
  x - y ∈ₗ X

namespace Same
variable {X Y : z.Land p I} {x y x' y' : z.vec c I}

lemma diff (h : Same X x y) : x - y ∈ₗ X := h

lemma refl : Same X x x := by simp [Same]

lemma symm (h : Same X x y) : Same X y x := by
  simpa [Same] using Land.holds_zero.sub h.diff

lemma trans (h : Same X x y) (k : Same X y y') : Same X x y' := by
  simpa [Same] using h.diff.add k.diff

lemma mono (h : Same X x y) (l : X ≤ Y) : Same Y x y := h.diff.mono l

lemma sub (h : Same X x y) (k : Same X x' y') : Same X (x-x') (y-y') := by
  rw [Same,sub_sub_sub_comm]
  exact h.diff.sub k.diff

lemma hit {r : z.Rod p I J} {V : z.Land p J}
    (h : Same X x y) (l : r.Sends X V) : Same V (r.hit x) (r.hit y) := by
  rw [Same,← Rod.hit_sub]
  exact l h.diff

lemma holds (h : Same X x y) : x ∈ₗ X ↔ y ∈ₗ X :=
  ⟨fun m => by simpa using h.symm.diff.add m,
   fun m => by simpa using h.diff.add m⟩

lemma zip {x y u v : z.yarn c} (h : Same z.sea x y) (k : Same z.sea u v) :
    Same z.sea (z.zip x u) (z.zip y v) := by
  standardize with h k
  rw [Atlas.landHas,Atlas.sea,WPrism.mem_lanes]
  rintro (i|i)
  · exact WPrism.mem_lanes.mp h i
  · exact WPrism.mem_lanes.mp k i

end Same

end OAI.NumberTheory.EllipticRank.Casting
