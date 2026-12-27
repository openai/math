module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Captured
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay

/-!
# Using strict Ink on TreeWire-recorded high sections

Corner comparison, cap increase, static formula, and across pulls.
No Epoch or positivity-specific assumptions.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P4.WX.WireBox

variable {C : Context} {W V : WX C}

namespace Records.Strict
variable {x y : W.WireBox} {X Y : W.α → TreeWire C}
variable {h : x.Records X} {k : y.Records Y}
variable (p : h.Strict) (q : k.Strict)
variable {a b : W.Cap}

abbrev inkSlot (x : W.WireBox) := W.ink.slot x.base.w x.base.ps


abbrev hardE (p : h.Strict) (ha : x.High a) : W.arch.Cat :=
  (h.capturesE a ha).pigment (p.strictE a ha)

lemma eval_hardE (ha : x.High a) (i) :
    (Proj.eval W.arch.ctrl i).obj (p.hardE ha) = (Glass.real _).push.obj ((X i).wide.E (a i)) := rfl

def badge (ha : x.High a) : RepAt (inkSlot x) (x.boxE a).d (p.hardE ha) :=
  (h.capturesE a ha).badge (p.strictE a ha)

lemma badge_send (ha : x.High a) (hb : y.High b)
    {d} (f : Sat x.base.slot y.base.slot d)
    (l : (x.boxE a).d + d ≤ (y.boxE b).d)
    {g : ∀ i, (X i).wide.E (a i) ⟶ (Y i).wide.E (b i)}
    (e : (h.capturesE a ha).Lifts (k.capturesE b hb) (f.Γ.app _ _ l) g) (i) :
    (Proj.eval W.arch.ctrl i).map
      ((p.badge ha).send (q.badge hb) ((W.ink.push f).Γ.app _ _ l)) =
      (Glass.real _).push.map (g i) :=
  (h.capturesE a ha).badge_send (k.capturesE b hb) (p.strictE a ha) (q.strictE b hb) f l e i

lemma badge_step (ha : x.High a) {y : V.WireBox} (s : W.Step V) (e : s.MatchWire x y)
    {k : y.Records (X ∘ s.r)} (q : k.Strict) :
    (s.inkAlong.txn h.valid.blank k.valid.blank e.base.toMatchTray).repMap
      (p.badge ha) (q.badge (e.high ha)) (e.boxE a).d.le = 𝟙 _ :=
  (h.capturesE a ha).badge_step (p.strictE a ha) s (e.boxE a)
    (k.capturesE _ (e.high ha)) (q.strictE _ (e.high ha))

lemma badge_inc (ha : x.High a) (hb : x.High b) (ab : a ≤ b) (i) :
    (Proj.eval W.arch.ctrl i).map ((p.badge ha).send (p.badge hb)
      ((Γ (inkSlot x)).map (homOfLE ((x.boxE_le _ _).mpr ab)))) =
      (Glass.real _).push.map ((X i).wide.inc ((h.high a).mp ha i) (ab i)) := by
  have e := h.lifts_inc ha ab
  erw [Box.Refines.hom_map (t := x.base.toTray) (a := (x.boxE a).d) (b := (x.boxE b).d)
    (x.refinesE ab)] at e
  exact Box.CapturesG.badge_inc (z := x.base.toTray)
    (d := (x.boxE a).d) (d' := (x.boxE b).d)
    (h.capturesE a ha) (h.capturesE b hb) (p.strictE a ha) (p.strictE b hb)
    ((x.boxE_le _ _).mpr ab) e i

end Records.Strict
end P4.WX.WireBox


namespace P6.Rail

variable {C : Context} {s : Finset ℝ} {u : I → ℝ} {v : J → ℝ}
variable {hs : C.Zone s} {P : Rail u} {Q : Rail v} {r : J → I}

variable {w y : (hs.wx u).α → Wrd (hs.wx u).I} {ps qs : List (Cut (hs.wx u).T)}
variable {d e : (hs.wx u).T} {a b : C.exactCat s u}

/-- Vertical projection of a representative in the Ink slot of a zone. -/
abbrev lighten (P : Rail u) (hs : C.Zone s) {w ps d a}
    (t : RepAt ((hs.ink u).slot w ps) d a) :
    RepAt ((P.paint hs).slot w ps) d ((P.soft C s).obj a) :=
  t.viaTxn (P.softTxn hs w ps)

lemma lighten_send (P : Rail u)
    (t : RepAt ((hs.ink u).slot w ps) d a)
    (t' : RepAt ((hs.ink u).slot y qs) e b)
    {c} (f : Sat (WX.Paint.origin (hs.wx u) w ps) (WX.Paint.origin (hs.wx u) y qs) c)
    (p : d + c ≤ e) :
    (P.lighten hs t).send (P.lighten hs t') (((P.paint hs).push f).Γ.app _ _ p) =
      (P.soft C s).map (t.send t' (((hs.ink u).push f).Γ.app _ _ p)) :=
  (hs.ink u).send_extend (P.soft C s) t t' f p

lemma lighten_inc (P : Rail u)
    (t : RepAt ((hs.ink u).slot w ps) d a)
    (t' : RepAt ((hs.ink u).slot w ps) e b)
    (p : d ≤ e) :
    (P.lighten hs t).send (P.lighten hs t') ((Γ _).map (homOfLE p)) =
      (P.soft C s).map (t.send t' ((Γ _).map (homOfLE p))) :=
  Txn.viaTxn_send _ _ _ _ ((P.softTxn hs w ps).naturality p)

lemma Pass.lighten_pull (h : P.Pass Q r)
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray} (hx : x.Blank) (hy : y.Blank)
    (m : (hs.step r h.param).MatchTray x y)
    {e b}
    (t : RepAt ((hs.ink u).slot x.w x.ps) d a)
    (t' : RepAt ((hs.ink v).slot y.w y.ps) e b)
    (p : (hs.step r h.param).tm d ≤ e) :
    ((h.along hs).txn hx hy m).repMap (P.lighten hs t) (Q.lighten hs t') p =
      (Q.soft C s).map (((hs.inkAlong h.param).txn hx hy m).repMap t t' p) :=
  ((h.softSquare hs hx hy m).repMap_via t t' p).trans (Category.id_comp _)

end P6.Rail

namespace P2.Txn

universe h
variable {L : Type*} [Finite L] [LinearOrder L]
    {M : Type*} [Finite M] [LinearOrder M]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]
variable {X X' : Sh L T (Obj P)} {Y Y' : Sh M U (Obj Q)}
variable {i : P ⥤ Q} [i.Additive] {τ σ : TMap T U}
variable (p : Txn (Obj.change i) τ X Y) (q : Txn (Obj.change i) σ X' Y')
variable {x x' : T} {y y' : U} {a b : P} {c d : Q}

@[reassoc] lemma repMap_inc
    (t : RepAt X x a) (s : RepAt Y y c) (s' : RepAt Y y' d)
    (h : τ x ≤ y) (k : y ≤ y') :
    p.repMap t s h ≫ s.send s' ((Γ Y).map (homOfLE k)) =
      p.repMap t s' (h.trans k) := by
  have e := (p.rel_repMap t s h).comp (s.rel_send s' ((Γ Y).map (homOfLE k)))
  rw [into_post] at e
  exact e.unique (p.rel_repMap ..)


@[reassoc] lemma repMap_square
    (t : RepAt X x a) (t' : RepAt X' x' b)
    (s : RepAt Y y c) (s' : RepAt Y' y' d)
    (h : τ x ≤ y) (k : σ x' ≤ y')
    {f : (Γ X).obj x ⟶ (Γ X').obj x'}
    {g : (Γ Y).obj y ⟶ (Γ Y').obj y'}
    (e : (Obj.change i).map f ≫ q.into k = p.into h ≫ g) :
    i.map (t.send t' f) ≫ q.repMap t' s' k =
      p.repMap t s h ≫ s.send s' g := by
  have l := ((t.rel_send t' f).change i).comp (q.rel_repMap t' s' k)
  rw [e] at l
  exact l.unique ((p.rel_repMap t s h).comp (s.rel_send s' g))


@[reassoc] lemma Rel.into_square
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {F : C ⥤ D}
    {X X' : Sh L T C} {Y Y' : Sh M U D}
    {p : Txn F τ X Y} {q : Txn F σ X' Y'} {v w} {f : Sat X X' v} {g : Sat Y Y' w}
    (e : p.Rel q f g)
    (l : x + v ≤ x') (r : y + w ≤ y') (h : τ x ≤ y) (k : σ x' ≤ y') :
    F.map (f.Γ.app _ _ l) ≫ q.into k = p.into h ≫ g.Γ.app _ _ r := by
  rw [into,into,e.comm_assoc, Sat.post, Category.assoc, Sat.pre]

variable {p q}

@[reassoc] lemma Rel.repMap_square
    {v w} {f : Sat X X' v} {g : Sat Y Y' w}
    (e : p.Rel q f g)
    (t : RepAt X x a) (t' : RepAt X' x' b)
    (s : RepAt Y y c) (s' : RepAt Y' y' d)
    (l : x + v ≤ x') (r : y + w ≤ y') (h : τ x ≤ y) (k : σ x' ≤ y') :
    i.map (t.send t' (f.Γ.app _ _ l)) ≫ q.repMap t' s' k =
      p.repMap t s h ≫ s.send s' (g.Γ.app _ _ r) :=
  p.repMap_square q t t' s s' h k (e.into_square l r h k)

end P2.Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
