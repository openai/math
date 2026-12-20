module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.List

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {m n : ℤˢ} (mx : FitsZ G m)

/-- Merge x (through j levels) with y. -/
def weave (x y : ℤˢ → V.Sector) (j k : ℤˢ) : V.Sector :=
  letI := (mx.mono v.fine).seg
  Sector.join fun i : ZSeg 0 m =>
    x (min (ZSeg.val i) j) ⊓ y (k - min (ZSeg.val i) j)

abbrev merge (x y : ℤˢ → V.Sector) := v.weave mx x y m

@[legal] theorem legal_weave : Legal (@weave G H D κ C κ₂ E V O v) := by unfold weave; legal
@[legal] theorem legal_merge : Legal (@merge G H D κ C κ₂ E V O v) := by unfold merge; legal

variable {v} {x y : ℤˢ → V.Sector}
variable (hx : v.Ready m x) (hy : v.Ready n y)
variable {j : ℤˢ} (j0 : 0 ≤ j) (jm : j ≤ m)
include hx hy j0 jm

theorem weave_le {k} {w} :
    v.weave mx x y j k ≤ w ↔ ∀ i, 0 ≤ i → i ≤ j → x i ⊓ y (k-i) ≤ w := by
  have lx : Legal x := hx.leg; have ly := hy.leg
  have := (mx.mono v.fine).seg
  unfold weave; rw [Sector.join_le_iff]
  constructor
  · intro h i lo hi
    simpa [min_eq_left hi] using h (ZSeg.mk i lo (hi.trans jm))
  · intro h i
    exact h _ (le_min (ZSeg.lo i) j0) (min_le_right ..)

theorem le_weave (k i) (l : 0 ≤ i) (h : i ≤ j) : x i ⊓ y (k-i) ≤ v.weave mx x y j k :=
  (weave_le mx hx hy j0 jm).mp le_rfl _ l h

theorem weave_lower (k) : y k ≤ v.weave mx x y j k := by
  simpa [hx.below le_rfl,inf_eq_right.mpr (hy.upper k)]
    using le_weave mx hx hy j0 jm k 0 le_rfl j0

theorem weave_upper (k) : v.weave mx x y j k ≤ y (k-j) :=
  (weave_le mx hx hy j0 jm).mpr fun _ _ h => inf_le_right.trans (hy.anti (by linarith))

theorem ready_weave : v.Ready (j+n) (v.weave mx x y j) where
  leg := by have lx : Legal x := hx.leg; have ly : Legal y := hy.leg; legal
  anti k l e := (weave_le mx hx hy j0 jm).mpr fun i a b =>
    (inf_le_inf le_rfl (hy.anti (sub_le_sub_right e i))).trans
      (le_weave mx hx hy j0 jm k i a b)
  below h := le_antisymm ((weave_upper mx hx hy j0 jm _).trans (hy.upper _))
    ((hy.below h).symm.trans_le (weave_lower mx hx hy j0 jm _))
  above h := le_antisymm
    ((weave_upper mx hx hy j0 jm _).trans_eq (hy.above (by linarith)))
    ((hy.lower _).trans (weave_lower mx hx hy j0 jm _))

omit j0 jm in
theorem ready_merge : v.Ready (m+n) (v.merge mx x y) :=
  ready_weave mx hx hy mx.nn le_rfl

omit j0 jm in
theorem weave_zero : v.weave mx x y 0 = y := by
  funext k
  exact le_antisymm (by simpa using weave_upper mx hx hy le_rfl mx.nn k)
    (weave_lower mx hx hy le_rfl mx.nn k)

omit jm in
theorem weave_step (s : j+1 ≤ m) (k) :
    let w := v.weave mx x y
    let c := fun t => x (j+1) ⊓ y (t-(j+1))
    w j k ⊔ c k = w (j+1) k ∧ w j k ⊓ c k = c (k+1) := by
  dsimp
  have b : j ≤ j+1 := by linarith
  have t := j0.trans b
  have a := b.trans s
  constructor
  · apply le_antisymm
    · exact sup_le ((weave_le mx hx hy j0 a).mpr fun i l h =>
        le_weave mx hx hy t s k i l (h.trans b))
        (le_weave mx hx hy t s k _ t le_rfl)
    · refine (weave_le mx hx hy t s).mpr fun i l h => ?_
      rcases lt_or_eq_of_le h with g|rfl
      · exact (le_weave mx hx hy j0 a k i l (by standardize with g; omega)).trans le_sup_left
      · exact le_sup_right
  · rw [show k+1-(j+1) = k-j by ring]
    exact le_antisymm (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (weave_upper mx hx hy j0 a k)))
      (le_inf ((inf_le_inf (hx.anti b) le_rfl).trans
        (le_weave mx hx hy j0 a k j j0 le_rfl))
        (inf_le_inf le_rfl (hy.anti (by linarith))))

end OAI.NumberTheory.RankCircuits.XTR.Vertical
