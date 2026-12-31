module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT

/-!
# Restricting limits to sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  [∀ i, Grouping (R i)] [Grouping S] [GoodModelAPI]
  {p : Passage U R S} {u v : ∀ i, (R i).Place} {u' v' : S.Place}
  {cu : PlaceBridge p u u'} (cv : PlaceBridge p v v')
  (hs : ∀ i, (v i).SectorOf (u i)) (ht : v'.SectorOf u')
  {A : ∀ i, (R i).Bundle} {B : S.Bundle} {q : Bridge p A B}

include hs ht
private theorem tail_win (d : ℝ) (X : ∀ i, Sb ((u i).reduce (-d) 0 (A i).obj)) :
    cv.win q (-d) 0 (fun i => ((u i).tailOut (v i) d _).push (X i)) =
      (u'.tailOut v' d _).push (cu.win q (-d) 0 X) := by
  have e :
      (cu.reduceFrame p.model q (-d) 0).mor (cv.reduceFrame p.model q (-d) 0)
        (fun i => (u i).tailOut (v i) d _) = u'.tailOut v' d _ := by
    apply (u'.cutTail_epic d B.obj).cancel.mp
    rw [ht.cut_tailOut, ← cu.cutTail_mor q p.model, ← GoodBridge.mor_seq]
    simp only [(hs _).cut_tailOut, cv.cutTail_mor]
  rw [cv.win_eq p.model, cu.win_eq p.model, ← e]
  exact (cu.reduce_tor ..).sub_push (cv.reduce_tor ..) _ _

private theorem tail_pair {d : ℝ} {x : ∀ i, (u i).Lat (A i)} {x' : u'.Lat B}
    (hx : cu.LatPair q x x') (hb : ∀ i, (x i).Between (-d) 0) :
    cv.LatPair q (fun i => (u i).resLat (v i) (x i)) (u'.resLat v' x') := by
  let Y i := (x i).peek (-d) 0
  have ey : (fun i => (u i).grow (-d) 0 (A i) (Y i)) = x :=
    funext fun i => (hb i).grow_peek
  rw [← ey] at hx ⊢
  rw [hx.unique (cu.grow q (-d) 0 Y), ht.resLat_grow]
  erw [← tail_win cv hs ht]
  simp only [(hs _).resLat_grow]
  exact cv.grow q (-d) 0 _

omit hs ht [GoodModelAPI] in
private theorem backward {R : Arith} {u : R.Place} {A} (x : u.Lat A) (b : ℝ) :
    (x.move (-b)).move b = x := by
  change shift (shift x _) _ = _
  rw [shift_shift, neg_add_cancel, shift_zero]

theorem LatPair.resLat {x : ∀ i, (u i).Lat (A i)} {x' : u'.Lat B}
    (hx : cu.LatPair q x x') {a b} (hb : ∀ i, (x i).Between a b) :
    cv.LatPair q (fun i => (u i).resLat (v i) (x i)) (u'.resLat v' x') := by
  have h i : ((x i).move (-b)).Between (-(b - a)) 0 := by
    obtain ⟨hle, lo, hi⟩ := hb i
    rw [Place.Lat.scalarLat_eq] at lo hi
    constructor
    · linarith
    · have h := shift_mono lo (le_refl (-b))
      rw [shift_shift] at h
      rwa [Place.Lat.scalarLat_eq, show -(b-a) = a + -b by ring]
    · have h := shift_mono hi (le_refl (-b))
      rw [shift_shift, add_neg_cancel] at h
      exact h
  have r := (tail_pair cv hs ht (hx.move (-b)) h).move b
  simpa only [(hs _).resLat_move, ht.resLat_move, backward] using r

theorem win_push_partOut (cu : PlaceBridge p u u') (q : Bridge p A B)
    {a b} (h : a ≤ b) (X : ∀ i, Sb ((u i).reduce a b (A i).obj)) :
    cv.win q a b (fun i => ((u i).partOut (v i) a b _).push (X i)) =
      (u'.partOut v' a b _).push (cu.win q a b X) := by
  have h := (cu.grow q a b X).resLat cv hs ht (fun _ => Place.Lat.between_grow h _)
  simp only [(hs _).resLat_grow, ht.resLat_grow] at h
  have e := (cv.grow q a b _).unique h
  have f := congrArg (fun x => Place.Lat.peek x a b) e
  simpa only [Place.Lat.peek_grow] using f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
