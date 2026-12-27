module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
# Window formulas for Wide moves

At a pair of full caps, `OnE` encodes a local section formula
for a family of Wide morphisms (at these endpoints). They allow
this payment; for each index with high caps the map on E agrees
with the formula. Thus if everywhere high, get a Lift
(across the captured presentations, simultaneously).

`OnB` is for band morphisms.

Tip: `Lifts` and `Sees.send` use `Dress.rawG (.clear _)` as the
codomain projectives instead of `Dress.raw` (= `TreeWire.wide.E` etc.).
Defeq, but not at `instances` transparency; to use with `rw` etc., try
`attribute [local implicit_reducible] Matrix.map Matrix.of Equiv.refl id`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox

open _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}

namespace Records

variable {x y z : W.WireBox}
variable {X Y Z : W.α → TreeWire C}
variable (hx : x.Records X) (hy : y.Records Y)

abbrev Motions (X Y : W.α → TreeWire C) :=
  ∀ i, (X i).wide ⟶ (Y i).wide

abbrev Actions (X Y : W.α → TreeWire C) (v : W.Plc) :=
  ∀ i, (X i).wide.band (v i) ⟶ (Y i).wide.band (v i)

structure OnE (a b : W.Cap)
    (m : Motions X Y) (f : (x.boxE a).sec ⟶ (y.boxE b).sec) : Prop where
  allows : ∀ i, (m i).Allows (a i) (b i)
  sees : ∀ i ha hb, (hx.seesE a i ha).send (hy.seesE b i hb) f =
    (m i).onE ha hb (allows i)

structure OnB (v : W.Plc) (k l k' l' : W.Depth)
    (m : Actions X Y v) (f : (x.boxB v k l).sec ⟶ (y.boxB v k' l').sec) : Prop where
  start : ∀ i, (m i).Allows (k i) (k' i)
  stop : ∀ i, (m i).Allows (l i) (l' i)
  lifts : (hx.capturesB v k l).Lifts (hy.capturesB v k' l') f
    (fun i => (m i).app (start i) (stop i))

attribute [local instance_reducible] Matrix.map Matrix.of Equiv.refl

namespace OnE

open Wide.Hom

lemma id (a) : hx.OnE hx a a (fun _ => 𝟙 _) (𝟙 _) where
  allows _ := Allows.id _ le_rfl
  sees i ha _ := ((hx.seesE _ _ ha).send_id).trans (onE_id_self (X i).wide ha).symm

variable {hx hy}
variable {a b c : W.Cap} {m : Motions X Y} {f f' : (x.boxE a).sec ⟶ (y.boxE b).sec}
variable (h : hx.OnE hy a b m f)
include h

lemma lifts (ha : x.High a) (hb : y.High b) :
    (hx.capturesE a ha).Lifts (hy.capturesE b hb) f (fun i =>
      (m i).onE ((hx.high _).mp ha i) ((hy.high _).mp hb i) (h.allows i)) :=
  fun _ => h.sees ..

lemma congr {n} (e : ∀ i, m i = n i) (fEq : f = f') : hx.OnE hy a b n f' :=
  funext e ▸ fEq ▸ h

lemma unique (ha : x.High a) (hb : y.High b) (k : hx.OnE hy a b m f') : f = f' :=
  (h.lifts ha hb).inject (k.lifts ha hb)

lemma comp {hz : z.Records Z} {n g} (k : hy.OnE hz b c n g) (hb : y.High b) :
    hx.OnE hz a c (fun i => m i ≫ n i) (f ≫ g) where
  allows i := (h.allows i).comp (k.allows i)
  sees i ha hc := by
    have := (hy.high _).mp hb i
    rw [Box.SeesG.send_comp _ (hy.seesE _ _ this), h.sees _ ha this,k.sees _ this hc,onE_onE]

end OnE

namespace OnB

open Wide.Band.Hom

lemma id (v k l) : hx.OnB hx v k l k l (fun _ => 𝟙 _) (𝟙 _) where
  start _ := Allows.id _ le_rfl
  stop _ := Allows.id _ le_rfl
  lifts i := ((hx.capturesB _ _ _).lifts_id i).trans
    (app_id_self ((X i).wide.band (v i)) (k i) (l i)).symm

variable {hx hy}
variable {v : W.Plc} {k l k' l' k'' l'' : W.Depth}
variable {m : Actions X Y v} {f f' : (x.boxB v k l).sec ⟶ (y.boxB v k' l').sec}
variable (h : hx.OnB hy v k l k' l' m f)
include h

lemma congr {n} (e : ∀ i, m i = n i) (fEq : f = f') :
    hx.OnB hy v k l k' l' n f' :=
  funext e ▸ fEq ▸ h

lemma unique (h' : hx.OnB hy v k l k' l' m f') : f = f' :=
  h.lifts.inject h'.lifts

lemma comp {hz : z.Records Z} {n g} (h' : hy.OnB hz v k' l' k'' l'' n g) :
    hx.OnB hz v k l k'' l'' (fun i => m i ≫ n i) (f ≫ g) where
  start i := (h.start i).comp (h'.start i)
  stop i := (h.stop i).comp (h'.stop i)
  lifts i := (h.lifts.comp h'.lifts i).trans (app_app ..)

end OnB
end Records
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox
