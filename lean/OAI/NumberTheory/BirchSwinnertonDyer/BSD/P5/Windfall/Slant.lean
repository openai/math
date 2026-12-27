module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.PrePost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge

/-!
# Sharper prices along slot restrictions

We may descend to any regular quotient admitting a restriction in the ordinary computation.
Conversely, having the sharper price after descending up a finite cover (here: a pair) gives
the sharper price on the whole slot.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Filter

namespace Ward

lemma pair_test {W : Store} {a b c d : Obj W.O} {u : Ward W a} {v : Ward W b}
    {x : Ward W c} {y : Ward W d} {f : a ⟶ b} {g : b ⟶ c} {h : b ⟶ d} {g' h'}
    (mg : v.Match x g g') (mh : v.Match y h h')
    (sm : IsSplitMono (biprod.lift g' h'))
    (pg : u.Paid x (f ≫ g)) (ph : u.Paid y (f ≫ h)) :
    u.Paid v f := by
  rw [paid_lift]
  apply P4.Rig.lift_of_pair x.rig y.rig g' h' sm
  · rw [mg, ← Functor.map_comp]
    exact pg
  · rw [mh, ← Functor.map_comp]
    exact ph

end Ward

namespace Dress

variable {I : Type} [Finite I] [LinearOrder I]
  {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  {r : RayData I A T} {W : Store} {X Y : Sh I T (Obj W.O)}
  {u : Dress W X} {v : Dress W Y}
  {ps qs : List (Cut T)} {e : T} {f : Sat (QSlot X ps) (QSlot Y ps) e}

open scoped Cut in
lemma restrict_killed (m : IsPMat r u.Y) {p} (h : Killed X p) : Killed u.Y p := by
  apply m.toIsSheaf.killed_of_high
  filter_upwards [m.repr_high, (r.high_shift (-p.val)).eventually m.repr_high]
    with d hd hd'
  refine (u.match_rise _).unique ?_ (by rw [sub_eq_add_neg]; exact hd') hd
  change (u.ward _).Match _ (inc (Γ X) p d) _
  have : inc (Γ X) p d = 0 := by
    change (sections I _).map (inc X p d) = _
    rw [h d]; exact Functor.map_zero ..
  rw [this]
  exact Ward.match_zero ..

lemma restrict_sharp (m : IsPMat r (u.slot qs).Y) (h : Restr X ps qs) :
    Restr u.Y ps qs :=
  fun p hp => restrict_killed m (h p hp)

omit [Finite I] [LinearOrder I] in
private lemma descend_eq (f : Sat (QSlot X ps) (QSlot Y ps) e) (a : Restr X ps qs)
    (b : Restr Y ps qs) :
    f.append (res _ _ _ b) = (f.descend a b).prepend (res _ _ _ a) :=
  (Sat.ext (f.res_descend a b)).symm

lemma Paid.down {a : Restr X ps qs} {b : Restr Y ps qs} (h : (u.slot qs).Paid (v.slot qs) (f.descend (qs := qs) a b))
    (a' : Restr u.Y ps qs) :
    (u.slot ps).Paid (v.slot qs) (f.append (res _ _ _ b)) := by
  rw [descend_eq f a b]
  exact h.prepend (u.matchHom_res ps qs a a').paid

lemma Paid.descend (hx : IsPMat r (u.slot qs).Y) (hy : IsPMat r (v.slot qs).Y)
    (h : (u.slot ps).Paid (v.slot ps) f) (a : Restr X ps qs) (b : Restr Y ps qs) :
    (u.slot qs).Paid (v.slot qs) (f.descend a b) := by
  have a' := restrict_sharp hx a
  have b' := restrict_sharp hy b
  obtain ⟨g,h⟩ := h
  have hm := h.append (v.matchHom_res ps qs b b')
  rw [descend_eq f a b, ← show (g.descend a' b').prepend _ = g.append (res _ _ _ b')
    from Sat.ext (g.res_descend a' b')] at hm
  have hm := hm.prepend (u.matchHom_pi ps)
  rw [Sat.prepend_prepend,Sat.prepend_prepend,π_res,π_res] at hm
  exact (match_of_pi hm).paid

private lemma split {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
    {A B C D : Obj P} {u : A ⟶ B} {v : A ⟶ C} {g : B ⟶ D} {h : C ⟶ D}
    (a : (reps P).essImage A) (b : (reps P).essImage B) (c : (reps P).essImage C)
    (pb : IsPullback u v g h) :
    IsSplitMono (biprod.lift u v) := by
  have : Mono (biprod.lift u v) :=
    ⟨fun _ _ e => pb.hom_ext (by simpa using e =≫ biprod.fst) (by simpa using e =≫ biprod.snd)⟩
  exact Obj.splitMono a (Obj.repr_biprod b c) _

lemma paid_of_pair
    (hx : ∀ p, IsPMat r (u.slot [p]).Y) (hy : ∀ p, IsPMat r (v.slot [p]).Y)
    {p q : Cut T} (eqn : ps = [p+q]) (reg : Regular v.Y [q,p])
    {a : Restr X ps [p]} {b : Restr Y ps [p]} {k : Restr X ps [q]} {l : Restr Y ps [q]}
    (hp : (u.slot [p]).Paid (v.slot [p]) (f.descend a b))
    (hq : (u.slot [q]).Paid (v.slot [q]) (f.descend k l)) :
    (u.slot ps).Paid (v.slot ps) f := by
  subst ps
  apply paid_high (hx _) (hy _)
  filter_upwards [(r.high_shift e).eventually ((hy (p+q)).repr_high.and
    ((hy p).repr_high.and (hy q).repr_high))] with d hd
  apply Ward.pair_test ((v.matchHom_res _ _ b (restrict_sharp (hy _) b)).app _)
    ((v.matchHom_res _ _ l (restrict_sharp (hy _) l)).app _)
  · exact split hd.1 hd.2.1 hd.2.2 ((isPullback_shrink _ reg.head).map
      ((evaluation T _).obj _ ⋙ sections I _))
  · simpa only [Sat.Γ_append,Sat.append_app] using (hp.down (restrict_sharp (hx _) a)).app d _ le_rfl
  · simpa only [Sat.Γ_append,Sat.append_app] using (hq.down (restrict_sharp (hx _) k)).app d _ le_rfl

end Dress
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
