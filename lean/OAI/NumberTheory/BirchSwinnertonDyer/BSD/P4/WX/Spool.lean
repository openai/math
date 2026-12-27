module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.CastTray

/-!
# Horizontal gauge calculus

A spool keeps a tray gauge at a specific degree, and records the arrows
given by taking sections, here called 'ink'. Besides unary transport along
steps of windows and change of coefficients, we will use pairing of spools
on disjoint limbs. See also `SpoolPair`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {C : Context} {W U : WX C} {g : Glass C.R}

/-- A regular tray and a gauge for its sections. -/
@[ext] structure Spool (g : Glass C.R) (x : W.Tray) (d : W.T) (X : W.vpG g) where
  blank : x.BlankG g
  rep : RepAt (x.slotG g) d X

namespace Spool

variable {x y z : W.Tray} {d : W.T} {X Y Z : W.vpG g}
variable (p : Spool g x d X) (q : Spool g y d Y) (r : Spool g z d Z)

/-- Arrow at this gauge. -/
def ink (f : x.slotG g ⟶ y.slotG g) : X ⟶ Y :=
  p.rep.send q.rep ((Γmap f).app d)

lemma rel_ink (f : x.slotG g ⟶ y.slotG g) :
    p.rep.Rel q.rep ((Γmap f).app d) (p.ink q f) :=
  p.rep.rel_send ..

lemma ink_id : p.ink p (𝟙 _) = 𝟙 _ := by
  rw [ink, Γmap_id, NatTrans.id_app, RepBy.send_id]

lemma ink_comp (f : x.slotG g ⟶ y.slotG g) (k : y.slotG g ⟶ z.slotG g) :
    p.ink r (f ≫ k) = p.ink q f ≫ q.ink r k := by
  unfold ink
  rw [Γmap_comp, NatTrans.comp_app, ← RepBy.send_comp]

lemma iso_ink (f : x.slotG g ⟶ y.slotG g) [IsIso f] : IsIso (p.ink q f) :=
  ⟨q.ink p (inv f), by rw [← ink_comp, IsIso.hom_inv_id, ink_id],
    by rw [← ink_comp, IsIso.inv_hom_id, ink_id]⟩

/-- Matrix of a VP arrow. -/
def page {I K : Type} [Ring K] {b : Budget I} {L : Plot K} {S : I → Subring K}
    {X Y : VP L b S} (i : I) (a : X ⟶ Y) := (a.raw i).matrix

section
variable {I K : Type} [Ring K] {b : Budget I} {L : Plot K} {S : I → Subring K}
    {X Y Z : VP L b S}

lemma page_comp (i : I) (a : X ⟶ Y) (b : Y ⟶ Z) :
    page i (a ≫ b) = page i b * page i a := by rfl

lemma page_id (i : I) : page i (𝟙 X) = (X.raw i).proj := by rfl

end

lemma page_push (k : g.Over) (i : W.α) (a : X ⟶ Y) :
    page i ((k.pushVP W).map a) = (page i a).map k.f := by rfl

lemma page_pull (s : W.Step U) (i : U.α) (a : X ⟶ Y) :
    page i ((s.pullG g).map a) = page (s.r i) a := by rfl

section
variable (k : g.Over)

/-- Change coefficients. -/
def more : Spool (g.trans k) x d ((k.pushVP W).obj X) :=
  ⟨p.blank.more k, (x.box d).moreRep k p.rep⟩

lemma along_more :
    p.rep.Along (k.pushVP W) (p.more k).rep ((x.moreSlot g k).skip (x := d) rfl) := by
  have h := (x.box d).along_more k p.rep
  rw [Box.skip_def] at h
  exact h

lemma ink_more {f : x.slotG g ⟶ y.slotG g} {f' : x.slotG (g.trans k) ⟶ y.slotG (g.trans k)}
    (h : (x.moreSlot g k).NatRel (y.moreSlot g k) f f') :
    (p.more k).ink (q.more k) f' = (k.pushVP W).map (p.ink q f) :=
  ((p.along_more k).rel (q.along_more k) (p.rel_ink q f) (h.square_skip rfl)).send

lemma ink_cast (f : x.slotG g ⟶ y.slotG g) :
    (p.more k).ink (q.more k) (x.castHom y g k f) = (k.pushVP W).map (p.ink q f) :=
  p.ink_more q k (x.rel_castHom y g k f)
end

variable {x' y' : U.Tray} {e : U.T} (s : W.Step U)

/-- Transport to new window. -/
def carry (b : x'.BlankG g) (t : s.MatchTray x x') (u : s.tm d = e) :
    Spool g x' e ((s.pullG g).obj X) :=
  ⟨b, s.stepRep p.blank b (t.box u) p.rep⟩

/-- Compatibility across a Step. -/
structure Match (p : Spool g x d X) (p' : Spool g x' e ((s.pullG g).obj X)) : Prop where
  geometry : s.MatchTray x x'
  degree : s.tm d = e
  eq : p.carry s p'.blank geometry degree = p'

lemma match_carry (b : x'.BlankG g) (t : s.MatchTray x x') (u : s.tm d = e) :
    Match s p (p.carry s b t u) := ⟨t, u, rfl⟩

namespace Match
variable {s p q} {p' : Spool g x' e ((s.pullG g).obj X)} {q' : Spool g y' e ((s.pullG g).obj Y)}
variable (a : Match s p p') (b : Match s q q')

abbrev txn := s.slotTxnG p.blank p'.blank a.geometry

lemma along : p.rep.Along (s.pullG g) p'.rep (a.txn.skip a.degree) :=
  Eq.mp (congrArg (fun o => p.rep.Along (s.pullG g) o.rep (a.txn.skip a.degree)) a.eq)
    (s.along_step p.blank p'.blank (a.geometry.box a.degree) p.rep)

lemma ink {f : x.slotG g ⟶ y.slotG g} {f' : x'.slotG g ⟶ y'.slotG g}
    (h : a.txn.NatRel b.txn f f') :
    p'.ink q' f' = (s.pullG g).map (p.ink q f) :=
  (a.along.rel b.along (p.rel_ink q f) (h.square_skip a.degree)).send

include a in
lemma more (k : g.Over) : Match s (p.more k) (p'.more k) :=
  ⟨a.geometry, a.degree, Spool.ext <|
    (s.stepRep_more p.blank p'.blank (a.geometry.box a.degree) p.rep k).symm.trans
      (congrArg (fun o => (o.more k).rep) a.eq)⟩

end Match

end Spool
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
