module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FanWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectanglePt

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SingleAccess

/-!
# Wire images through rectangular comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat Log P3 AxBlock Twist
attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World]
variable {I : Type} [Finite I] {x : ℝ} {B : AxBlock ℝ I} {i : I}

/-- Stamp the wire in a matching rectangle. A match means exactly that
the global boxes are equal. -/
def stamp (hi : B.k i = x) {p : Pole} {a : I → Pole}
    (e : Box.single x p = Box.window R.ref B.k a) (v : Vec ((R.sWire x).obj p)) :
    Vec ((R.rectDeck B).obj a) :=
  (v.push (RawOver.enlarge (R.palette.mono (single_sub hi).subset))).ap
    (R.supported.move (((R.singleSlice x).onBox p).trans (single_sub hi).subset)
      ((Box.window_live ..).trans B.range_subset) e.le)

theorem stamp_raw (hi : B.k i = x) {p : Pole} {a : I → Pole}
    (e : Box.single x p = Box.window R.ref B.k a) (v : Vec ((R.sWire x).obj p)) :
    (R.stamp hi e v).hom.raw = v.hom.raw ≫ R.rectW.go e.le := rfl

/-- Canonical tuple matching a wire. -/
abbrev spotlight (i : I) (p : Pole) : I → Pole :=
  (spotMap (S := Seam) R.ref i p).pole

omit [R.World] in
theorem spotlight_box (hi : B.k i = x) (p : Pole) :
    Box.single x p = Box.window R.ref B.k (R.spotlight i p) := by
  ext1 y
  by_cases hy : y ∈ Set.range B.k
  · obtain ⟨j,rfl⟩ := hy
    rw [Box.window_hit]
    by_cases ne : j = i
    · simp [ne,hi,spotlight]
    · have : B.k j ≠ x := hi ▸ B.k.injective.ne ne
      simp [ne,this,spotlight]
  · have : y ≠ x := by rintro rfl; exact hy ⟨i,hi⟩
    rw [Box.window_miss _ _ hy]
    simp [this]

variable [LinearOrder I]

theorem grow_singleTxn (hi : B.k i = x) {p : Pole} {a : I → Pole}
    (e : Box.single x p = Box.window R.ref B.k a) (v : Vec ((R.sWire x).obj p)) :
    (R.frame.grow (spot i) (single_sub hi)).pt ((R.singleTxn x).pt p v) =
      R.rectPt B a (R.stamp hi e v) := by
  let b := v.ap (R.soloIso x p).hom
  have hb : (R.singleTxn x).pt p v = R.rectPt (.single x) (solo p) b := by
    rw [singleTxn_eq]
    change (⟨_, (Vec.push (reps _) v).ap ((reps _).map (R.soloIso x p).hom ≫ _)⟩ :
      Pt (R.frame.mat (.single x))) = _
    erw [Vec.ap_comp, Vec.push_ap]
    rfl
  have g : R.rectBox (.single x) (solo p) = R.rectBox B a :=
    (solo_win ..).trans e
  rw [hb, R.grow_rectPt _ g]
  congr 1
  apply Vec.ext
  apply Proj.Hom.raw_ext
  change (v.hom.raw ≫ R.rectW.go (solo_win ..).ge) ≫ R.rectW.go g.le =
    v.hom.raw ≫ R.rectW.go e.le
  rw [Category.assoc, Functor.go_go]

theorem wireTxn_rect (m : ℕ) [NeZero m] (hi : B.k i = x) {p : Pole} {a : I → Pole}
    (e : Box.single x p = Box.window R.ref B.k a) (v : Vec ((R.sWire x).obj p)) :
    (R.wireTxn m B i hi).pt p v =
      R.rectPtm m B a ((R.stamp hi e v).push (R.reduceOver m B.s)) := by
  rw [wireTxn_pt, singleTxnMod_pt, ← reduce_rectPt, ← grow_singleTxn]
  exact ((R.reduceBase m).grow _ _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
