module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted

/-!
# From a diagram of wires to represented-box diagrams

High sections; bands; reading as a cellular prism, taking the mark
as one more cut (more precisely the marked box is represented via
transport to the standard band box).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P4.WX

variable {C : Context} {W : WX C}

namespace WireBox

variable {x y : W.WireBox}
variable {a : W.Cap} (v : W.Plc) {k : W.Depth} (l : W.Depth)

private lemma toBand_res (hx : x.Valid) (hy : y.Valid) (r : x.Refines y)
    (e : v.get a = -k) :
    (hx.toBand v a k l e).hom ≫ (r.boxB v k l).hom =
      (r.boxR v a (l-k)).hom ≫ (hy.toBand v a k l e).hom := by
  have := hy.iso_readB v (a := a) (k := k) l (by rw [e, neg_neg])
  rw [← cancel_mono (y.refines_readB v k l a).hom, Category.assoc, Category.assoc,
    hy.toBand_sup, Box.Refines.hom_comp, Box.Refines.hom_comp]
  exact hx.toBand_hom v l e (r.boxR ..)

end WireBox

namespace WireBox.Records

variable {x y : W.WireBox} {X Y : W.α → TreeWire C}
variable (hx : x.Records X) (hy : y.Records Y)
variable {a : W.Cap} {k : W.Depth}

abbrev tileE (ha : x.High a) : W.PitTile where
  box := x.boxE a
  sound := hx.valid.soundE ha
  vp := hx.E a ha
  rep := (hx.capturesE a ha).rep

abbrev tileB (v : W.Plc) (k l : W.Depth) : W.PitTile where
  box := x.boxB v k l
  sound := hx.valid.band ..
  vp := hx.B v k l
  rep := (hx.capturesB v k l).rep

abbrev tileR (v : W.Plc) (l : W.Depth) (e : v.get a = -k) : W.PitTile where
  box := x.boxR v a (l-k)
  sound := hx.valid.soundR ..
  vp := hx.B v k l
  rep := (hx.capturesB v k l).rep.pre (hx.valid.toBand v a k l e)

private lemma transferE (r : x.Refines y) (ha : x.High a) (hb : y.High a) :
    PitTile.transfer (a := hx.tileE ha) (b := hy.tileE hb) (r.boxE a) =
      hx.resE hy r ha hb le_rfl :=
  (hx.lifts_onE hy r ha hb le_rfl).rel.send

private lemma transferB (r : x.Refines y) (v k l) :
    PitTile.transfer (a := hx.tileB v k l) (b := hy.tileB v k l) (r.boxB v k l) =
      hx.resB hy r v k l :=
  (hx.lifts_app hy r v k l).rel.send

section
variable {P : Type*} [Category* P] [Preadditive P]
variable {A B A' B' : Obj P} {U V : P} {h : RepBy A U} {k : RepBy B V}
variable {f : A ⟶ B} {g : U ⟶ V}

private lemma pre_tgt (j : B' ≅ B) (r : h.Rel k f g) (f' : A ⟶ B')
    (w : f = f' ≫ j.hom) : h.send (k.pre j) f' = g := by
  have t : k.Rel (k.pre j) j.inv (𝟙 _) :=
    (k.rel_pre j).symm (i := Iso.refl _)
  simpa [w] using (r.comp t).send

private lemma pre_both (i : A' ≅ A) (j : B' ≅ B) (r : h.Rel k f g) (f' : A' ⟶ B')
    (w : i.hom ≫ f = f' ≫ j.hom) : (h.pre i).send (k.pre j) f' = g := by
  rw [pre_tgt j ((h.rel_pre i).comp r) f' w, Category.id_comp]

end

variable (v : W.Plc) (l : W.Depth) (e : v.get a = -k)

private lemma transferR (r : x.Refines y) :
    PitTile.transfer (a := hx.tileR v l e) (b := hy.tileR v l e) (r.boxR ..) =
      hx.resB hy r v k l :=
  pre_both (hx.valid.toBand v a k l e) (hy.valid.toBand v a k l e)
    (hx.lifts_app hy r v k l).rel (r.boxR v a (l-k)).hom
    (toBand_res v l hx.valid hy.valid r e)

private lemma transferRead (ha : x.High a) (hk : k ≤ -v.get a) :
    PitTile.transfer (a := hx.tileE ha) (b := hx.tileR v l e)
      (x.refinesER v (l-k) le_rfl) = hx.read v l ha hk :=
  pre_tgt (hx.valid.toBand v a k l e) (hx.lifts_read v l ha hk).rel _
    (hx.valid.read_eq v l hk le_rfl e)

end WireBox.Records

structure Deal (W : WX C) (I : Type*) [Preorder I] where
  x : I → W.WireBox
  X : I → W.α → TreeWire C
  records : ∀ s, (x s).Records (X s)
  refines : ∀ ⦃s t⦄, s ≤ t → (x s).Refines (x t)

namespace Deal
variable {I : Type*} [Preorder I] (d : W.Deal I)
variable {a : W.Cap} {k : W.Depth}

abbrev High (a : W.Cap) := ∀ s, (d.x s).High a

def E (ha : d.High a) : W.PitDeck I where
  tile s := (d.records s).tileE (ha s)
  refines _ _ h := (d.refines h).boxE a

def B (v : W.Plc) (k l : W.Depth) : W.PitDeck I where
  tile s := (d.records s).tileB v k l
  refines _ _ h := (d.refines h).boxB v k l

lemma E_map (ha : d.High a) {s t} (f : s ⟶ t) :
    (d.E ha).vp.map f =
      (d.records s).resE (d.records t) (d.refines f.le) (ha s) (ha t) le_rfl :=
  (d.records s).transferE (d.records t) (d.refines f.le) (ha s) (ha t)

lemma B_map (v k l) {s t} (f : s ⟶ t) :
    (d.B v k l).vp.map f =
      (d.records s).resB (d.records t) (d.refines f.le) v k l :=
  (d.records s).transferB (d.records t) (d.refines f.le) v k l

variable (ha : d.High a) (v : W.Plc) (l : W.Depth) (e : v.get a = -k)

def prism : W.PitDeck (CellProd Bool I) where
  tile
    | ⟨false,s⟩ => (d.records s).tileE (ha s)
    | ⟨true,s⟩ => (d.records s).tileR v l e
  refines
    | ⟨false,s⟩, ⟨false,t⟩, h => (d.refines h.2).boxE a
    | ⟨false,s⟩, ⟨true,t⟩, h =>
      ((d.refines h.2).boxE a).trans ((d.x t).refinesER v (l-k) le_rfl)
    | ⟨true,s⟩, ⟨true,t⟩, h => (d.refines h.2).boxR v a (l-k)
    | ⟨true,_⟩, ⟨false,_⟩, h => (show ¬ true ≤ false by decide).elim h.1

abbrev ray (c : Cell I) : (Cell.arrow.prod c).Direction c :=
  ⟨Cell.Change.refl _⟩

variable (c : Cell I)

lemma prism_bottom {s t} (f : s ⟶ t) :
    ((ray c).lo (d.prism ha v l e).vp).map f =
      (d.records s).resE (d.records t) (d.refines f.le) (ha s) (ha t) le_rfl :=
  d.E_map ha f

lemma prism_top {s t} (f : s ⟶ t) :
    ((ray c).hi (d.prism ha v l e).vp).map f =
      (d.records s).resB (d.records t) (d.refines f.le) v k l :=
  (d.records s).transferR (d.records t) v l e (d.refines f.le)

lemma prism_read (s) (hk : k ≤ -v.get a) :
    ((ray c).transition (d.prism ha v l e).vp).app s =
      (d.records s).read v l (ha s) hk :=
  (d.records s).transferRead v l e (ha s) hk

end Deal
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
