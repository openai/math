module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Objects
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Steady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.FrameRepVec

/-!
# Compatibility of the ordinary comparisons with reindexing

Needed on represented wires. Test commutation at spanning vectors
(products for stacking). After sensing, this is the very same growth
or stacking map.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {w : α → Wrd I}


section
variable {W X Y Z : Type 1} [Category.{0} W] [Category.{0} X] [Category.{0} Y]
    [Category.{0} Z] [Preadditive W] [Preadditive X] [Preadditive Y] [Preadditive Z]

private lemma through {F G : W ⥤ Z} [F.Additive] [G.Additive]
    (e : F = G) (a : Obj W) :
    (Obj.change F).obj a = (Obj.change G).obj a := by
  cases e; rfl

private lemma carry {F G : W ⥤ Z} [F.Additive] [G.Additive] (e : F = G)
    {a : Obj W} {w} (r : RepBy a w) :
    (r.change F).Rel (r.change G) (eqToHom (through e a)) (eqToHom (Functor.congr_obj e w)) := by
  cases e; exact .id _

variable {p : W ⥤ X} {g : X ⥤ Z} {f : W ⥤ Y} {q : Y ⥤ Z}
variable [p.Additive] [g.Additive] [f.Additive] [q.Additive]

lemma pivot (e : p ⋙ g = f ⋙ q) (a : Obj W) :
    (Obj.change g).obj ((Obj.change p).obj a) = (Obj.change q).obj ((Obj.change f).obj a) :=
  through e a

private lemma carry_pair (e : p ⋙ g = f ⋙ q) {a : Obj W} {w} (r : RepBy a w) :
    ((r.change p).change g).Rel ((r.change f).change q)
      (eqToHom (pivot e a)) (eqToHom (Functor.congr_obj e w)) :=
  carry e r
end

namespace Stretch
variable (s : Stretch C A D e a b) (hw : C.model.Valid a A w)
variable (q : β → α) (m : (a.comp q).LinLe a') (n : (b.comp q).LinLe b') (le : a'.LinLe b')

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma τ_sq (d) :
    (s.reindex q le).τ (d.reindex q m.lin) = (s.τ d).reindex q n.lin := by
  change _ = Twist.reindex (Twist.inflate _ _ _) _ _
  rw [Twist.reindex_inflate]
  rfl

private lemma square_pt (x) :
    ((s.reindex q le).txn (hw.reindex q m)).pt ((C.model.reindex hw q m).pt x) =
      (C.model.reindex (s.valid hw) q n).pt ((s.txn hw).pt x) := by
  refine (C.model.scan ((s.valid hw).reindex q n)).ext_pt (s.τ_sq q m n le x.deg) ?_
  intro j
  refine Eq.trans ?_ (C.model.reindex_test (s.valid hw) q n j ((s.txn hw).pt x)).symm
  let s' := s.reindex q le
  refine (C.model.grow_test (hw.reindex q m) id le e s'.sub s'.ok j
    ((C.model.reindex hw q m).pt x)).trans (Eq.trans ?_
    (C.model.grow_test hw id s.rate e s.sub s.ok (j.atIndex (q j.i)) x).symm)
  exact congrArg _ (C.model.reindex_test hw q m (j.atIndex j.i) x)

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma strict : s.F ⋙ House.pull D q n.le = House.pull A q m.le ⋙ (s.reindex q le).F := rfl

set_option backward.isDefEq.respectTransparency false in
theorem square (d) (hc : Concentrated (C.model.X a A w) d) :
    eqToHom (pivot (s.strict q m n le) ((Γ (C.model.X a A w)).obj d)) ≫
    (Obj.change (s.reindex q le).F).map ((C.model.reindex hw q m).app d).hom ≫
      (((s.reindex q le).txn (hw.reindex q m)).app _).hom ≫
      (Γ _).map (homOfLE (s.τ_sq q m n le d).le) =
    (Obj.change (House.pull D q n.le)).map ((s.txn hw).app d).hom ≫
      ((C.model.reindex (s.valid hw) q n).app (s.τ d)).hom := by
  have hx := (C.model.isPMat hw).repr hc
  have hz := (C.model.isPMat ((s.valid hw).reindex q n)).repr ((C.model.reindex (s.valid hw) q n).conc
    ((s.txn hw).conc hc))
  let R := House.pull (R := C.R) A q m.le
  let F := (s.reindex q le).F
  let T := House.pull (R := C.R) D q n.le
  refine ((((Obj.spanned_iff _).mpr hx).push (Obj.change s.F)).push (Obj.change T)).ext
    ((Obj.spanned_iff _).mpr hz) ?_
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  have swap : (Vec.push (Obj.change T) (Vec.push (Obj.change s.F) x)).ap
      (eqToHom (pivot (s.strict q m n le) _)) =
      Vec.push (Obj.change F) (Vec.push (Obj.change R) x) := by
    obtain ⟨z,⟨i⟩⟩ := hx
    have p := RepBy.rel_sendVec ⟨i.symm⟩ x
    exact (((p.push s.F).push T).ap (carry_pair (s.strict q m n le) _)).eq
      ((p.push R).push F) (Vec.ap_id _)
  rewrite [Vec.ap_comp,swap,Vec.ap_comp,Vec.push_ap,Vec.ap_comp,Vec.ap_comp,Vec.push_ap]
  exact Pt.val_ap_of_le (s.square_pt hw q m n le ⟨d,x⟩).le

end Stretch

namespace Hitch
variable (t : Hitch C A B D e f) (g : Guest C a B) (hw : C.model.Valid a A w)
variable (q : β → α) (m : (a.comp q).LinLe a')

private abbrev pair_pt (x : Pt (C.model.X a A w)) (y : Pt (GuestRoom C a B)) :=
  ((t.stack g hw).pt x y).ap (t.weave hw).hom

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in
private lemma tw_sq (d s) :
    joinTw C.R a' e f (d.reindex q m.lin) (s.reindex q m.lin) =
      (joinTw C.R a e f d s).reindex q m.lin := by
  change _ = Twist.reindex (Twist.boxplus _ (d.inflate _ _) (s.inflate _ _)) _ _
  rw [Twist.reindex_boxplus, Twist.reindex_inflate, Twist.reindex_inflate]
  rfl

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma τ_sq (d) :
    (t.pull q).τ (g.reindex q m) (d.reindex q m.lin) = (t.τ g d).reindex q m.lin :=
  tw_sq q m d g.d

private lemma stack_pt (x y) :
    ((t.pull q).stack (g.reindex q m) (hw.reindex q m)).pt
        ((C.model.reindex hw q m).pt x) ((C.model.reindex g.valid q m).pt y) =
      (C.model.reindex (t.pair_valid hw) q m).pt ((t.stack g hw).pt x y) := by
  refine (C.model.scan ((t.pair_valid hw).reindex q m)).ext_pt (tw_sq q m x.deg y.deg) ?_
  intro j
  refine Eq.trans ?_ (C.model.reindex_test (t.pair_valid hw) q m j ((t.stack g hw).pt x y)).symm
  let s := t.pull q
  refine (C.model.stack_test (hw.reindex q m) (g.reindex q m).valid e f s.h s.k s.sep s.ok j
    ((C.model.reindex hw q m).pt x) ((C.model.reindex g.valid q m).pt y)).trans (Eq.trans ?_
    (C.model.stack_test hw g.valid e f t.h t.k t.sep t.ok (j.atIndex (q j.i)) x y).symm)
  exact congrArg₂ _ (C.model.reindex_test hw q m (j.atIndex j.i) x)
    (C.model.reindex_test g.valid q m (j.atIndex j.i) y)

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
private lemma weave_pt :
    (C.model.reindex (t.pair_valid hw) q m).NatRel (C.model.reindex (t.valid hw) q m)
      (t.weave hw).hom ((t.pull q).weave (hw.reindex q m)).hom :=
  let s := t.pull q
  let hu := hw.reindex q m
  (C.model.reindex_evalX q m
    (C.model.weave (t.pair_valid hw) (t.valid hw) (fun _ => .rUnit _))
    (C.model.weave (s.pair_valid hu) (s.valid hu) (fun _ => .rUnit _)) rfl).nat

private lemma square_pt (x y) :
    (t.pull q).pair_pt (g.reindex q m) (hw.reindex q m)
        ((C.model.reindex hw q m).pt x) ((C.model.reindex g.valid q m).pt y) =
      (C.model.reindex (t.valid hw) q m).pt (t.pair_pt g hw x y) :=
  (congrArg (Pt.ap _) (t.stack_pt g hw q m x y)).trans ((t.weave_pt hw q m).pt _)

/-- Product vector in the frozen product. -/
private abbrev pureVec {d} (x : Vec ((Γ (C.model.X a A w)).obj d))
    (y : Vec ((Γ (GuestRoom C a B)).obj g.d)) :
    Vec ((Obj.change (t.F g)).obj ((Γ (C.model.X a A w)).obj d)) :=
  (Vec.prod t.μ.day x y).ap ((g.read.freezeRight t.μ).hom.app _)

set_option backward.isDefEq.respectTransparency false in
private lemma pure_txn {d} (x : Vec ((Γ (C.model.X a A w)).obj d)) (y) :
    (t.pureVec g x y).ap ((t.txn g hw).app d).hom = (t.pair_pt g hw ⟨d,x⟩ ⟨g.d,y⟩).val := by
  let φ := (g.read.freezeRight t.μ).app ((Γ (C.model.X a A w)).obj d)
  change ((Vec.prod t.μ.day x y).ap φ.hom).ap
    ((φ.inv ≫ ((t.stack g hw).app d g.d).hom) ≫ (Γmap (t.weave hw).hom).app _) = _
  rw [← Vec.ap_comp, Category.assoc, Iso.hom_inv_id_assoc, Vec.ap_comp]
  rfl

omit [Finite K] [LinearOrder K] in
private lemma pure_rel {d z} (r : RepAt (C.model.X a A w) d z)
    {x y u v} (hx : r.RelVec x u) (hy : g.read.RelVec y v) :
    (r.change (t.F g)).RelVec (t.pureVec g x y) (Vec.prod t.μ u v) := by
  have h := (hx.prod t.μ hy).ap (r.rel_freezeRight g.read t.μ)
  erw [Vec.ap_id] at h
  exact h

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma strict : t.F g ⋙ House.pull D q m.le =
    House.pull A q m.le ⋙ (t.pull q).F (g.reindex q m) := rfl

omit [Finite K] [LinearOrder K] in
private lemma pure_pull {d z} (r : RepAt (C.model.X a A w) d z) (x y) :
    ((Vec.push (Obj.change (House.pull D q m.le)) (t.pureVec g (w := w) (d := d) x y)).ap
      (eqToHom (pivot (t.strict g q m) ((Γ (C.model.X a A w)).obj d)))).ap
      ((Obj.change ((t.pull q).F (g.reindex q m))).map ((C.model.reindex hw q m).app d).hom) =
    (t.pull q).pureVec (g.reindex q m)
      ((C.model.reindex hw q m).pt ⟨d,x⟩).val ((C.model.reindex g.valid q m).pt ⟨g.d,y⟩).val := by
  have hx := r.rel_sendVec x
  have hy := g.read.rel_sendVec y
  let R := C.model.reindex hw q m
  let S := C.model.reindex g.valid q m
  let F := (t.pull q).F (g.reindex q m)
  have ix := (hx.push _).ap (r.rel_viaTxn R)
  have iy := (hy.push _).ap (g.read.rel_viaTxn S)
  erw [Vec.ap_id] at ix iy
  have h := (t.pure_rel g r hx hy).push (House.pull D q m.le)
  refine ((h.ap (carry_pair (t.strict g q m) r)).ap ((r.rel_viaTxn R).change F)).eq
    ((t.pull q).pure_rel (g.reindex q m) (r.viaTxn R) ix iy) ?_
  erw [F.map_id,Vec.ap_id]
  exact Vec.ap_id _

set_option backward.isDefEq.respectTransparency false in
theorem square (d) (hc : Concentrated (C.model.X a A w) d) :
    eqToHom (pivot (t.strict g q m) ((Γ (C.model.X a A w)).obj d)) ≫
    (Obj.change ((t.pull q).F (g.reindex q m))).map ((C.model.reindex hw q m).app d).hom ≫
      (((t.pull q).txn (g.reindex q m) (hw.reindex q m)).app _).hom ≫
      (Γ _).map (homOfLE (t.τ_sq g q m d).le) =
    (Obj.change (House.pull D q m.le)).map ((t.txn g hw).app d).hom ≫
      ((C.model.reindex (t.valid hw) q m).app (t.τ g d)).hom := by
  have hx := (C.model.isPMat hw).repr hc
  have hy := (C.model.isPMat g.valid).repr g.conc
  have hz := (C.model.isPMat ((t.valid hw).reindex q m)).repr
    ((C.model.reindex (t.valid hw) q m).conc ((t.txn g hw).conc hc))
  let T := Obj.change (House.pull (R := C.R) D q m.le)
  have v := (((Obj.spanned_iff _).mpr hx).prod ((Obj.spanned_iff _).mpr hy) t.μ.day).iso
    ((g.read.freezeRight t.μ).app _)
  obtain ⟨z,⟨i⟩⟩ := hx
  refine (v.push T).ext ((Obj.spanned_iff _).mpr hz) ?_
  rintro _ ⟨_,⟨_,⟨x,_,y,_,rfl⟩,rfl⟩,rfl⟩
  change (Vec.push T (t.pureVec g x y)).ap _ = (Vec.push T (t.pureVec g x y)).ap _
  rewrite [Vec.ap_comp,Vec.ap_comp, t.pure_pull g hw q m ⟨i.symm⟩,
    Vec.ap_comp, pure_txn, Vec.ap_comp, Vec.push_ap, pure_txn]
  exact Pt.val_ap_of_le (t.square_pt g hw q m ⟨d,x⟩ ⟨g.d,y⟩).le

end Hitch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
