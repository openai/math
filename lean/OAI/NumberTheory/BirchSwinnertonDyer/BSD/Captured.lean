module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransRep

/-!
# Strict captured boxes in Ink

An integral strict Capture gives a representative after Arch realization.
Its coefficients are literal realized matrices; the canonical comparison
on any pull sends this presentation to itself.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P2

section
universe h
variable {I₀ : Type*} [Finite I₀] [LinearOrder I₀]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J₀ : Type*} [Finite J₀] [LinearOrder J₀]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P Q R S : Type*} [Category.{h} P] [Preadditive P] [Category.{h} Q] [Preadditive Q]
  [Category.{h} R] [Preadditive R] [Category.{h} S] [Preadditive S]

lemma RepBy.send_post_sq {A B : Obj P} {a a' b b' : P}
    (r : RepBy A a) (s : RepBy B b) (u : a ≅ a') (v : b ≅ b') (f : A ⟶ B) :
    u.hom ≫ (r.post u).send (s.post v) f = r.send s f ≫ v.hom := by
  have h := (r.rel_post u).comp ((r.post u).rel_send (s.post v) f)
  rw [Category.id_comp, ← Category.comp_id f] at h
  exact h.unique ((r.rel_send s f).comp (s.rel_post v))


namespace Txn

variable {X : Sh I₀ T (Obj P)} {Y : Sh J₀ U (Obj Q)}
variable {X' : Sh I₀ T (Obj R)} {Y' : Sh J₀ U (Obj S)}
variable {i : P ⥤ Q} {j : R ⥤ S} {k : P ⥤ R} {l : Q ⥤ S}
variable [i.Additive] [j.Additive] [k.Additive] [l.Additive]
variable {α : TMap T U} {z : Txn (Obj.change i) α X Y}
variable {v : Txn (Obj.change j) α X' Y'}
variable {u : Txn (Obj.change k) (TMap.id _) X X'}
variable {w : Txn (Obj.change l) (TMap.id _) Y Y'}
variable {d : T} {t : U} {a a' : P} {b b' : Q} {sq : k ⋙ j ≅ i ⋙ l}

lemma repMap_post (z : Txn (Obj.change i) α X Y)
    (r : RepAt X d a) (s : RepAt Y t b) (p : a ≅ a') (q : b ≅ b') (h : α d ≤ t) :
    i.map p.hom ≫ z.repMap (r.post p) (s.post q) h =
      z.repMap r s h ≫ q.hom := by
  have g := ((r.rel_post p).change i).comp (z.rel_repMap (r.post p) (s.post q) h)
  rw [(Obj.change i).map_id, Category.id_comp] at g
  have k := (z.rel_repMap r s h).comp (s.rel_post q)
  rw [Category.comp_id] at k
  exact g.unique k


lemma Square.app_into_compat
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    {i : A ⥤ B} {j : C ⥤ D} {k : A ⥤ C} {l : B ⥤ D}
    {X : Sh I₀ T A} {Y : Sh J₀ U B} {X' : Sh I₀ T C} {Y' : Sh J₀ U D}
    {z : Txn i α X Y} {v : Txn j α X' Y'}
    {u : Txn k (TMap.id _) X X'} {w : Txn l (TMap.id _) Y Y'}
    {a : k ⋙ j ≅ i ⋙ l}
    (h : z.Square v u w a) (p : α d ≤ t) :
    j.map (u.app d).hom ≫ v.into p =
      a.hom.app _ ≫ l.map (z.into p) ≫ (w.app t).hom := by
  rw [into, into, l.map_comp]
  erw [h.comm_assoc, Category.assoc (l.map _), w.naturality p]

set_option backward.isDefEq.respectTransparency false in
lemma Square.repMap_via (h : z.Square v u w (Obj.changeSq sq))
    (r : RepAt X d a) (s : RepAt Y t b) (p : α d ≤ t) :
    v.repMap (r.viaTxn u) (s.viaTxn w) p = sq.hom.app a ≫ l.map (z.repMap r s p) := by
  have e := h.app_into_compat p
  have g := ((r.rel_viaTxn u).change j).comp (v.rel_repMap (r.viaTxn u) (s.viaTxn w) p)
  erw [e, j.map_id, Category.id_comp] at g
  have f := (r.rel_changeSq sq).comp (((z.rel_repMap r s p).change l).comp (s.rel_viaTxn w))
  erw [Category.comp_id] at f
  exact g.unique f

end Txn
end
end P2

namespace P4.WX
variable {C : Context} {W V : WX C}

abbrev album (W : WX C) : W.vp ⥤ W.arch.Virtual :=
  (Glass.real _).pushVP W


variable {X Y : W.vp} {Z : V.vp}

lemma album_concrete (h : X.IsConcrete) : (W.album.obj X).IsConcrete :=
  (Glass.real _).map.isConcrete _ h

/-- Realized projective of a concrete virtual family. -/
abbrev imageVP (h : X.IsConcrete) : W.arch.Cat :=
  W.arch.bare (album_concrete h)


def imageMap (h : X.IsConcrete) (k : Y.IsConcrete) (f : X ⟶ Y) :
    imageVP h ⟶ imageVP k :=
  (W.arch.concrete (album_concrete h)).send (W.arch.concrete (album_concrete k)) (W.album.map f)

def imageIso (h : X.IsConcrete) : W.ink.f.obj X ≅ imageVP h :=
  (W.arch.snap (W.album.obj X)).cmp (W.arch.concrete (album_concrete h))

lemma imageMap_square (h : X.IsConcrete) (k : Y.IsConcrete) (f : X ⟶ Y) :
    W.ink.f.map f ≫ (imageIso k).hom = (imageIso h).hom ≫ imageMap h k f := by
  change W.arch.realize.map (W.album.map f) ≫ _ = _
  erw [← Arch.Snap.snap_send]
  exact Arch.Snap.cmp_naturality ..

lemma imageMap_eval (h : X.IsConcrete) (k : Y.IsConcrete) (f : X ⟶ Y) (i) :
    (Proj.eval W.arch.ctrl i).map (imageMap h k f) = (Glass.real _).push.map (f.raw i) :=
  Proj.Hom.ext (MF.ext fun _ => congrArg (· i) (W.arch.concrete_send_mat (album_concrete h)
    (album_concrete k) (W.album.map f)))


private lemma Paint.glossAlong_app {P Q : Type*} [Category.{0} P] [Preadditive P]
    [Category.{0} Q] [Preadditive Q] (g : Glass C.R) (s : W.Step V)
    {i : W.vpG g ⥤ P} {j : V.vpG g ⥤ Q} {F : P ⥤ Q}
    [i.Additive] [j.Additive]
    (a : i ⋙ F ≅ s.pullG g ⋙ j) (X : W.vp) :
    ((Paint.glossAlong g s).extend a).iso.hom.app X =
      a.hom.app ((Paint.gloss g W).f.obj X) := by
  erw [← Iso.app_hom, Paint.Along.extend_app, Iso.trans_hom]
  exact (congrArg (fun f => a.hom.app ((Paint.gloss g W).f.obj X) ≫ f)
    (j.map_id _)).trans (Category.comp_id _)

lemma Step.inkAlong_app (s : W.Step V) (X : W.vp) :
    s.inkAlong.iso.hom.app X = s.archPass.realizeIso.hom.app (W.album.obj X) :=
  Paint.glossAlong_app (.rat _) s s.toArchIso X


lemma Step.image_concrete (s : W.Step V) (h : X.IsConcrete) :
    ((s.pullG (.clear _)).obj X).IsConcrete :=
  X.license_pull h s.r s.linLe.le

lemma Step.imageIso (s : W.Step V) (h : X.IsConcrete) :
    s.inkAlong.iso.hom.app X ≫ (imageIso (s.image_concrete h)).hom =
      s.archPass.p.map (imageIso h).hom := by
  rw [s.inkAlong_app]
  set x := W.arch.snap (W.album.obj X)
  set y := W.arch.concrete (album_concrete h)
  have e := x.pull_send s.archPass y (𝟙 _)
  rw [s.archPass.v.map_id] at e
  refine Eq.trans ?_ e.symm
  erw [Arch.Pass.realizeIso_hom]
  exact ((x.pull s.archPass).send_comp (V.arch.snap _) (y.pull s.archPass) (𝟙 _) (𝟙 _)).symm.trans
    (congrArg _ (Category.comp_id _))


variable {x y : W.Box} {z : V.Box}

/-- A concrete representative becomes an Ink representative by the
literal base-changed projective. -/
def color (r : RepAt x.slot x.d X) (h : X.IsConcrete) :
    RepAt (W.ink.slot x.w x.ps) x.d (imageVP h) :=
  (W.ink.rep r).post (imageIso h)

lemma color_send (r : RepAt x.slot x.d X) (t : RepAt y.slot y.d Y)
    (h : X.IsConcrete) (k : Y.IsConcrete)
    {d} (f : Sat x.slot y.slot d) (p : x.d + d ≤ y.d) :
    (color (x := x) r h).send (color (x := y) t k) ((W.ink.push f).Γ.app _ _ p) =
      imageMap h k (r.send t (f.Γ.app _ _ p)) := by
  unfold color
  rw [← cancel_epi (imageIso h).hom, RepBy.send_post_sq, W.ink.send_push]
  exact imageMap_square h k _

lemma color_pull (s : W.Step V) (hx : x.Blank) (hz : z.Blank)
    (e : s.MatchTray x.toTray z.toTray) (p : s.tm x.d ≤ z.d)
    (r : RepAt x.slot x.d X) (t : RepAt z.slot z.d Z)
    (h : X.IsConcrete) (k : Z.IsConcrete) :
    (s.inkAlong.txn hx hz e).repMap (color (x := x) r h) (color (x := z) t k) p =
      imageMap (s.image_concrete h) k ((s.slotTxnG hx hz e).repMap r t p) := by
  unfold color
  rw [← cancel_epi (s.archPass.p.map (imageIso h).hom), Txn.repMap_post]
  erw [(s.inkAlong.square hx hz e).repMap_via r t p]

  erw [Category.assoc, imageMap_square, ← Category.assoc]
  exact congrArg (· ≫ _) (s.imageIso h)

namespace Box.CapturesG

variable {D E : W.α → Dress C} (h : x.Captures D) (k : y.Captures E)

/-- Literal realized matrix projective of a strict integral capture. -/
abbrev pigment (p : h.Strict) : W.arch.Cat := imageVP p

/-- Representative based on literal Arch realization. -/
def badge (p : h.Strict) : RepAt (W.ink.slot x.w x.ps) x.d (h.pigment p) :=
  color (x := x) h.rep p

lemma badge_send (p : h.Strict) (q : k.Strict)
    {d} (f : Sat x.slot y.slot d) (l : x.d + d ≤ y.d)
    {a : ∀ i, (D i).raw ⟶ (E i).raw} (e : h.Lifts k (f.Γ.app _ _ l) a) (i) :
    (Proj.eval W.arch.ctrl i).map
      ((h.badge p).send (k.badge q) ((W.ink.push f).Γ.app _ _ l)) =
      (Glass.real _).push.map (a i) := by
  rw [badge, badge]
  erw [color_send, imageMap_eval, e.eq]

lemma repMap_step (s : W.Step V) (e : s.MatchBox x z) (hz : z.Blank) :
    (s.slotTxnG h.sound.blank hz e.toMatchTray).repMap h.rep (h.step e hz).rep e.d.le =
      (h.stepIso s e hz).hom :=
  ((s.slotTxnG ..).rel_repMap ..).unique (h.step_rel s e hz)


/-- Compatibility of realized representatives on any step. -/
lemma badge_step (p : h.Strict) (s : W.Step V) (e : s.MatchBox x z)
    (c : z.Captures (D ∘ s.r)) (q : c.Strict) :
    (s.inkAlong.txn h.sound.blank c.sound.blank e.toMatchTray).repMap
      (h.badge p) (c.badge q) e.d.le = 𝟙 _ := by
  rw [badge, badge]
  erw [color_pull, h.repMap_step s e]
  apply Proj.Hom.ext
  refine MF.ext fun j => ?_
  suffices (Proj.eval V.arch.ctrl j).map (imageMap (s.image_concrete p) q
      (h.stepIso s e c.sound.blank).hom) = 𝟙 _ by
    exact congrArg Proj.Hom.matrix this
  erw [imageMap_eval, h.step_raw]
  exact (Glass.real _).push.map_id _


lemma badge_inc {z : W.Tray} {d d' : W.T}
    (h : (z.box d).Captures D) (k : (z.box d').Captures E)
    (p : h.Strict) (q : k.Strict)
    (l : d ≤ d')
    {a : ∀ i, (D i).raw ⟶ (E i).raw}
    (e : h.Lifts k ((Γ z.slot).map (homOfLE l)) a) (i) :
    (Proj.eval W.arch.ctrl i).map ((h.badge p).send (k.badge q)
      ((Γ (W.ink.slot z.w z.ps)).map (homOfLE l))) =
      (Glass.real _).push.map (a i) := by
  have v := h.badge_send k p q (Sat.id z.slot) ((add_zero d).le.trans l) (a := a)
  erw [Paint.push_id, Sat.Γ_id, Sat.Γ_id, Sat.id_app, Sat.id_app] at v
  exact v e i

end Box.CapturesG

namespace Paint

variable {P Q : Type*} [Category.{0} P] [Preadditive P] [Category.{0} Q] [Preadditive Q]

lemma send_extend (p : W.Paint P) (i : P ⥤ Q) [i.Additive]
    {w y ps qs d e c a b}
    (t : RepAt (p.slot w ps) d a) (u : RepAt (p.slot y qs) e b)
    (f : Sat (origin W w ps) (origin W y qs) c) (l : d + c ≤ e) :
    (t.viaTxn (p.nextTxn i w ps)).send (u.viaTxn (p.nextTxn i y qs))
      (((p.extend i).push f).Γ.app d e l) =
      i.map (t.send u ((p.push f).Γ.app d e l)) :=
  Txn.viaTxn_send _ _ _ _ (((p.further_extend i).rel_push f).comm d e l)

end Paint
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
