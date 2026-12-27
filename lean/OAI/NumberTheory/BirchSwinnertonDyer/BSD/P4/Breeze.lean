module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PrismPressure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass

/-! # Arithmetic estimates on ribbon operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Depth Shore Wide P3.Stars

variable {I : Type} {u v : I → ℝ}
variable {q r : I → ℝ} {w : I → Place ℚ}

lemma Shore.ARuns.smooth
    {R : P2.Realization} {X Y : I → Shore R} {a b : I → ℝ}
    (s : Span v a b) (p : Poly u v)
    (hx : Tame u X) (hy : Tame u Y) (mq : Poly u q) (mr : Poly u r)
    (mw : Moderate u (fun i => (w i).sizeR))
    {m : ∀ i, (X i).X (q i) ⟶ (Y i).X (r i)} {hm : ∀ i, Wet (m i)}
    (t : MapTame R.W.tameA Place.sizeR u m)
    {e} (he : ExpLin v e)
    (z : ∀ i x, ((m i).localMap (w i)).Allows x (bow (a i) (b i) x - e i)) :
    ARuns u v a b (fun i => (Shore.smooth (m i) (hm i)).localMap (w i)) := by
  obtain ⟨c,_,hc⟩ := (s.left.neg.exp.mul (he.abs.add (.const _ 1))).bound
  have g := Cruise.envelope_regular (s.left.poly.mono p)
    (s.right.poly.mono p) p s.le c
  refine ⟨s,_,.envelope_cruise v s.le c,
    (t.localMap mw).sector_rwt ((hx.frame mq).band mw).coords
      ((hy.frame mr).band mw).coords g (he.moderate.mono p) z
      (.const _ 1) ?_⟩
  intro i
  rw [mul_one]
  exact le_of_abs_le (hc i)

namespace Ribbon.Speed
variable {C : Context} {X Y : I → Ribbon}

variable (hx : Speed C u v X) (hy : Speed C u v Y)
include hx

lemma forPrim (A : Primary) (hq : Lin v q) :
    Speed C u v (fun i => (X i).prim A (q i)) :=
  ⟨hx.toGeo.prim _ hq,hx.poly,fun i => (hx.valid i).asPrim ..,hx.card,hx.card_v⟩

lemma tame_shore (A : Primary) :
    Shore.Tame u (fun i => (hx.valid i).shore A) :=
  let ⟨_,t,g⟩ := hx.exists_ctrl
  (g.shore_tame A).mono t

lemma width_shore (A : Primary) :
    Shore.Width v (fun i => (hx.valid i).shore A) := by
  refine hx.toGeo.tide_width hx.valid (hx.face_card_v.of_le fun i => ?_) _
  simp only [Nat.abs_cast, Nat.cast_le]
  exact Finset.card_le_card (Finset.erase_subset ..)

section Ferry
variable (h : ∀ i, (X i).Via (Y i))
include hy h

omit hx in
lemma span_via :
    Span v (fun i => ((X i).star.connector (Y i).star).lo)
      (fun i => ((X i).star.connector (Y i).star).hi) := by
  have d := hy.toGeo.connector (fun i => (h i).star)
  exact ⟨d.lo,d.hi,fun i => (d.valid i).lo_le_hi⟩

variable {A : Primary} (s : ∀ i, (X i).Sail (Y i) A (q i) (r i))
include s

lemma bow_passage (mw : ExpLin v (fun i => (w i).sizeR)) :
    ∃ e, ExpLin v e ∧ ∀ i x,
      (((hx.valid i).passage (hy.valid i) A (q i) (r i)).localMap (w i)).Allows x
        (bow ((X i).star.connector (Y i).star).lo
          ((X i).star.connector (Y i).star).hi x - e i) := by
  have d := hy.toGeo.connector (fun i => (h i).star)
  let l i : Label := ⟨_,_,_,(d.valid i).lo_le_hi,one_pos⟩
  refine ⟨_, (d.overhead mw).add ((d.cost A).eval w), fun i =>
    Band.Hom.Fits.sector (l := l i) ((hx.valid i).fits_passage (hy.valid i) (h i) (s i) _)
      (Spoke.primaryFee_le _ _ _)⟩

lemma tame_passage (mq : Poly u q) (mr : Poly u r) :
    MapTame C.tame Place.sizeR u
      (fun i => (hx.valid i).passage (hy.valid i) A (q i) (r i)) := by
  obtain ⟨_,t,b,d,m,n⟩ := ((boost_poly u).and (hx.ctrl_boost.and
    (hy.ctrl_boost.and (mq.boost.and mr.boost)))).exists
  exact (b.tame_passage d h m n s).mono t

lemma runs_cross (mq : Poly u q) (mr : Poly u r)
    (mw : ExpLin v (fun i => (w i).sizeR)) :
    ARuns u v (fun i => ((X i).star.connector (Y i).star).lo)
      (fun i => ((X i).star.connector (Y i).star).hi)
      (fun i => ((hx.valid i).cross (hy.valid i) (h i) (s i)).localMap (w i)) :=
  let ⟨_,m,z⟩ := hx.bow_passage hy h s mw
  .smooth (hy.span_via h) hx.poly (hx.tame_shore _) (hy.tame_shore _) mq mr
    (mw.moderate.mono hx.poly) (hx.tame_passage hy h s mq mr) m z

lemma ew_ferry (mq : Poly u q) (mr : Poly u r)
    (mw : ExpLin v (fun i => (w i).sizeR)) :
    EW u v w q r (fun i => ((X i).star.connector (Y i).star).lo)
      (fun i => ((X i).star.connector (Y i).star).hi)
      (fun i => (hx.valid i).ferry (hy.valid i) (h i) A) := by
  have k i := (hx.valid i).rep_ferry (hy.valid i) (h i) (s i)
  obtain ⟨_,m,z⟩ := hx.bow_passage hy h s mw
  refine .of_rep k ?_ (hx.runs_cross hy h s mq mr mw) m (fun i p hp x =>
    (k i).allows.mpr (by
      have e := z i x
      rw [hp] at e
      exact e))
  exact hx.runs_cross hy h (A := Primary.template A.obj) (w := fun _ => Shore.arch)
    (fun _ => .inr A.obj.kTrivial_template) (.const _ 0) (.const _ 0) (.const ..)

end Ferry

section Clip
variable {s : I → Set (ℝ → ℝ)}
    (g : ∀ i, (X i).Clip (Y i) (s i))
    (hs : ∀ i, RectSector (X i).star.face (s i))
    (A : Primary)
include hs

lemma runs_undo (mq : Lin v q) (mw : Moderate u (fun i => (w i).sizeR)) :
    ARuns u v 0 0
      (fun i => ((hx.valid i).undo (hy.valid i) A (g i) (q i)).localMap (w i)) := by
  simp only [Valid.undo_unclip]
  obtain ⟨_,m,_,z⟩ := (hx.forPrim A mq).unclip_rwt (hy.forPrim A mq)
    (fun i => (g i).retag _) hs mw
  exact ⟨.zero _,_,m,z⟩

lemma fee_unclip :
    ∃ e, ExpLin v e ∧ ∀ i p x,
      ((hx.valid i).unclipShip (hy.valid i) A (g i)).Allows p x (x - e i) := by
  obtain ⟨_,m,_,z⟩ := (hx.forPrim A (.const _ 0)).unclip_fee (hy.forPrim A (.const _ 0))
    (fun i => (g i).retag _) hs
  exact ⟨_,m,fun i p x =>
    ((hx.valid i).rep_unclipShip (hy.valid i) A (g i) 0).allows.mpr (z i p x)⟩


lemma ew_unclip (mq : Lin v q) (mw : Moderate u (fun i => (w i).sizeR)) :
    EW u v w q q 0 0 (fun i => (hx.valid i).unclipShip (hy.valid i) A (g i)) := by
  obtain ⟨_,m,z⟩ := hx.fee_unclip hy g hs A
  refine .of_rep (fun i => (hx.valid i).rep_unclip (hy.valid i) A (g i) (q i))
    ?_ (hx.runs_undo hy g hs A mq mw) m
    (fun i p _ x => by simpa using z i p x)
  exact hx.runs_undo hy g hs (.template A.obj) (w := fun _ => Shore.arch)
    (.const _ 0) (.const ..)

lemma ew_cut (mq : Lin v q) (mw : Moderate u (fun i => (w i).sizeR)) :
    EW u v w q q 0 0 (fun i => (hx.valid i).cut A (s i)) := by
  have k i := Clip.refl (X i) (hs i).isSector
  exact (hx.ew_unclip hx k hs A mq mw).congr fun i => by
    simpa using (hx.valid i).ferry_unclip (hx.valid i) A (k i)

end Clip
end Ribbon.Speed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
