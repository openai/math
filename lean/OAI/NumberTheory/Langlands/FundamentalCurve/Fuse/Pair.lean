module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-!
# Band bisection
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Set

variable {L : ℝ} {X Y Z : Box L}

/-- Complementary subboxes. -/
structure Pair (X Y Z : Box L) : Prop where
  lo : Y.band.lo = X.band.lo
  seam : Y.band.hi = Z.band.lo
  hi : Z.band.hi = X.band.hi
  left_age : Y.age = X.age
  right_age : Z.age = X.age

namespace Pair

variable (h : Pair X Y Z)
include h

lemma sep : Y.band.hi ≤ Z.band.lo := h.seam.le

lemma left : Y ≤ X :=
  ⟨⟨h.lo.ge, h.sep.trans (Z.band.lt.le.trans h.hi.le)⟩, h.left_age.le⟩

lemma right : Z ≤ X :=
  ⟨⟨h.lo.ge.trans (Y.band.lt.le.trans h.sep), h.hi.le⟩, h.right_age.le⟩

lemma disjoint : Disjoint Y.band.region Z.band.region :=
  (Y.band.disjoint_region_iff Z.band).mpr (.inl h.sep)

lemma region : Y.band.region ∪ Z.band.region = X.band.region := by
  rw [FBand.region, FBand.region, FBand.region, h.seam,
    Ioc_union_Ioc_eq_Ioc (Y.band.lt.le.trans h.sep) Z.band.lt.le, h.lo, h.hi]

lemma mass : X.mass = Y.mass + Z.mass := by
  unfold Box.mass FBand.len
  rw [h.left_age, h.right_age, h.lo, h.seam, h.hi]
  ring

end Pair

lemma midpoint (X : Box L) :
    ∃ Y Z, Pair X Y Z ∧ Y.band.len = X.band.len/2 ∧ Z.band.len = X.band.len/2 := by
  let r := (X.band.lo + X.band.hi)/2
  have l : X.band.lo < r := by unfold r; linarith [X.band.lt]
  have h : r < X.band.hi := by unfold r; linarith [X.band.lt]
  refine ⟨X.withBand ⟨_,_,l,(sub_le_sub h.le le_rfl).trans X.band.short⟩,
    X.withBand ⟨_,_,h,(sub_le_sub le_rfl l.le).trans X.band.short⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  all_goals dsimp [Box.withBand,FBand.len,r]; ring

lemma bisect {p : Box L → Prop} {d : ℝ} (hd : 0 < d)
    (small : ∀ X, X.band.len < d → p X)
    (add : ∀ {X Y Z}, Pair X Y Z → p Y → p Z → p X) (X : Box L) : p X := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X.band.len / d) (by norm_num : (1:ℝ) < 2)

  rw [div_lt_iff₀ hd] at hn
  induction n generalizing X with
  | zero => exact small X (by simpa using hn)
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨Y,Z,h,hy,hz⟩ := midpoint X
    exact add h (ih Y (by linarith)) (ih Z (by linarith))

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
