module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# Studios

We organize transfers for the positive short stars of P6.
All we assume for this file is Fast12. We work on variable
axes but with a fixed **pitch** (horizon and bandwidth).

A *seat* for a complex is a driven gear framing it; a
*spur* a move of studios (like an axis enlargement).
We package the scene quantifications to make actual
applications painless.

* `Tuned` anchor criterion, `Sends` transfer criterion:
  existence; uniqueness comparisons; stability along spurs.
* `Scroll` forward restriction; post-composing any
  transfer gives a transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

structure Pitch where
  ℓ : ℝ
  bw : ℝ → ℝ
  pos : 0 < ℓ

variable {C : Type*} [Category C] [Preadditive C]
  [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C}
  {I I' : Type}

structure Studio (m : Pitch) (b : PBase W I) where
  d : Base ℝ Unit
  X : Subtype (d.Short m.ℓ) ⥤ PCat b
  fast : Fast12 X m.ℓ m.bw

variable {m : Pitch} {b : PBase W I} {b' : PBase W I'} (S : Studio m b) (T : Studio m b')

abbrev Studio.short := S.d.Short m.ℓ
abbrev Studio.World := Scene S.d S.X

lemma Studio.stage : Stage S.d m.ℓ S.short := .short _ m.pos
lemma Studio.live : ∃ s : S.World, s.Productive m.ℓ m.bw := productive S.stage S.fast

structure Spur (F : PCat b ⥤ PCat b') where
  enlarge : Scene.Enlarge S.d T.d
  move : Move (enlarge.short m.ℓ) F S.X T.X
  flows : move.Flows

structure Seat (K : CochainComplex (PCat b) ℤ) where
  A : Sample S.short
  a : Gear S.X A K
  drv : Driven a

variable {S T} {F : PCat b ⥤ PCat b'}
  {K L M : CochainComplex (PCat b) ℤ}
  {K' L' : CochainComplex (PCat b') ℤ}
  (x : Seat S K) (y : Seat S L) {z : Seat S M} {k : ℤ}

lemma Seat.go (x : Seat S K) : Going K := x.drv.going

abbrev Seat.Ready (k : ℤ) := Firm m.ℓ m.bw k x.A
abbrev Seat.Fixed := FixedLegs x.a

def Spur.push [F.Additive] [PreservesForward F]
    (w : Spur S T F) (x : Seat S K) : Seat T (CImage F K) where
  A := x.A.relax (w.enlarge.short m.ℓ)
  a := w.move.push x.a
  drv := w.flows.push x.drv

structure Tuned (p : PMor k K K) : Prop where
  ready : x.Ready k
  cert (s : S.World) : s.Anchor x.a p

structure Sends (p : PMor k K K) (f : PMor k K L) : Prop where
  ready : x.Ready k
  cert (s : S.World) : s.Transfer x.a y.a p f

variable {x y} {p : PMor k K K} {f f' : PMor k K L}

lemma Tuned.of_anchor (h : x.Ready k) {s : S.World} (hp : s.Anchor x.a p) :
    Tuned x p :=
  ⟨h,fun t => hp.carry t (.refl _) (Move.takes_refl _)⟩

lemma Sends.of_transfer (h : x.Ready k) {s : S.World} (hf : s.Transfer x.a y.a p f) :
    Sends x y p f :=
  ⟨h,fun t => hf.carry t (.refl _) (Move.takes_refl _) (Move.takes_refl _)⟩

lemma Seat.tune (x : Seat S K) (h : x.Ready k) : ∃ p : PMor k K K, Tuned x p := by
  obtain ⟨s,hs⟩ := S.live
  obtain ⟨p,hp⟩ := hs.anchor x.a h
  exact ⟨p,.of_anchor h hp⟩

lemma Tuned.send (hp : Tuned x p) (y : Seat S L) : ∃ f, Sends x y p f := by
  obtain ⟨s,hs⟩ := S.live
  obtain ⟨f,hf⟩ := hs.transfer y.a hp.ready (hp.cert s)
  exact ⟨f,.of_transfer hp.ready hf⟩

lemma Tuned.self (hp : Tuned x p) : Sends x x p p :=
  ⟨hp.ready,fun s => (hp.cert s).self⟩

lemma Sends.delayed (hf : Sends x y p f) : f.Delayed 10 :=
  (hf.cert S.live.choose).delayed

lemma Tuned.delayed (hp : Tuned x p) : p.Delayed 10 := hp.self.delayed

lemma Sends.tuned (hf : Sends x y p f) : Tuned x p :=
  ⟨hf.ready,fun s => (hf.cert s).anchor⟩

lemma Sends.comp (hf : Sends x y p f) {q : PMor k L L} {g : PMor k L M}
    (hg : Sends y z q g) :
    Sends x z p (f.comp g) :=
  ⟨hf.ready,fun s => (hf.cert s).comp (hg.cert s)⟩

lemma Sends.unique (hf : Sends x y p f) (hf' : Sends x y p f') :
    PMor.DelEq 10 f f' := by
  obtain ⟨s,hs⟩ := S.live
  exact (hf.cert s).unique (hf'.cert s) (hs.split hf.ready)

attribute [local instance] Abelian.hasFiniteBiproducts in
theorem Tuned.detect (hp : Tuned x p)
    {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
    {i : ℤ} (hi : i ≤ k)
    (U : PCat b ⥤ D) [U.Additive]
    (lim : FaceLimit (S.X ⋙ U)) :
    Nonempty (image ((p.map U).H hi) ≅
      ((faceCochain 0 x.A.block).obj lim.diagram).homology i) :=
  Gear.detect S.stage S.fast hi hp.ready (hp.cert S.live.choose).loc (hp.cert S.live.choose).stays U lim

section

variable [F.Additive] (w : Spur S T F)
  {x' : Seat T K'} {y' : Seat T L'}

lemma Spur.ready (i : w.move.Takes x.a x'.a) (h : x.Ready k) :
    x'.Ready k := by
  rw [Seat.Ready, ← i.sample]
  exact h.relax _

variable [PreservesDel F]

lemma Sends.carry (i : w.move.Takes x.a x'.a) (j : w.move.Takes y.a y'.a)
    (hf : Sends x y p f) :
    Sends x' y' (p.carry F i.obj i.obj) (f.carry F i.obj j.obj) :=
  ⟨w.ready i hf.ready,fun t => (hf.cert S.live.choose).carry t w.enlarge i j⟩

lemma Tuned.carry (i : w.move.Takes x.a x'.a) (hp : Tuned x p) :
    Tuned x' (p.carry F i.obj i.obj) :=
  (hp.self.carry w i i).tuned

variable [PreservesForward F]

omit [PreservesDel F] in
lemma Spur.takes (x : Seat S K) : w.move.Takes x.a (w.push x).a :=
  w.move.takes_push _

lemma Sends.push (hf : Sends x y p f) :
    Sends (w.push x) (w.push y) (p.map F) (f.map F) :=
  hf.carry w (w.takes x) (w.takes y)

lemma Tuned.push (hp : Tuned x p) :
    Tuned (w.push x) (p.map F) :=
  (hp.self.push w).tuned

end

/-- A forward restriction between seats. -/
structure Scroll (x : Seat S K) (y : Seat S L) where
  arrow : x.A ⟶ y.A
  rolls : Rolls S.X arrow

attribute [local instance] HasFastSums.hasFiniteBiproducts

namespace Scroll

abbrev hom (r : Scroll x y) : K ⟶ L := x.a.res y.a r.arrow

lemma forward (r : Scroll x y) (n) : Forward (r.hom.f n) :=
  r.rolls.forward_res x.drv y.drv n

lemma going (r : Scroll x y) (k : ℤ) : GoingMap (PMor.ofHom k r.hom) :=
  Going.goingMap_ofHom _ _ r.forward

end Scroll

lemma Sends.post (hf : Sends x y p f) (r : Scroll y z) :
    Sends x z p (f.comp (PMor.ofHom k r.hom)) :=
  ⟨hf.ready,fun s => (hf.cert s).post
    ((s.local_res y.a z.a r.arrow).intertwines) (r.going k).delayed⟩

variable {D : Type*} [Category* D] [Preadditive D] (U : FCat b ⥤ D) [U.Additive]

abbrev Seat.cut (x : Seat S K) := x.go.cut U

abbrev Scroll.cut (r : Scroll x y) :
    x.cut U ⟶ y.cut U :=
  r.rolls.cut x.drv y.drv U

namespace Sends

abbrev cut (hf : Sends x y p f) : PMor k (x.cut U) (y.cut U) :=
  x.go.transmit y.go U _ hf.delayed

lemma compare (hf : Sends x y p f) (r : Scroll y z)
    {g : PMor k K M} (hg : Sends x z p g) :
    (hf.cut U).classOf ≫ (PMor.ofHom k (r.cut U)).classOf = (hg.cut U).classOf := by
  have e := Going.class_feed_comp x.go y.go z.go U (by norm_num)
    (.ten hf.delayed) (r.going k) (.ten hg.delayed) ((hf.post r).unique hg)
  rw [Going.feed_ofHom y.go z.go U k r.hom r.forward] at e
  exact e

/-- Transport an equation between cuts of restrictions to an
equation between cuts of transfers. -/
theorem replace (hf : Sends x y p f) {g : PMor k K M}
    (hg : Sends x z p g) {H} {joint : Seat S H}
    (r : Scroll joint y) (s : Scroll joint z)
    (e : PMor k (y.cut U) (z.cut U))
    (h : (PMor.ofHom k (r.cut U)).classOf ≫ e.classOf =
      (PMor.ofHom k (s.cut U)).classOf) :
    (hf.cut U).classOf ≫ e.classOf = (hg.cut U).classOf := by
  obtain ⟨a,ha⟩ := hf.tuned.send joint
  rw [← ha.compare U r hf,← ha.compare U s hg,Category.assoc,h]

end Sends


namespace Studio

variable (S) (A : Sample S.short) (h : Drive (A.stars ⋙ S.X))

abbrev reel : CochainComplex (PCat b) ℤ :=
  hub (simplex A.block) (A.stars ⋙ S.X)

def seat (h : Drive (A.stars ⋙ S.X)) : Seat S (S.reel A) where
  A := A
  a := hubFrame _ _
  drv := h.hubDriven _

lemma fixed : (S.seat A h).Fixed := hub_fixed ..

lemma ready (f : Firm m.ℓ m.bw k A) : (S.seat A h).Ready k := f

lemma thin (n i)
    (t : ∀ j, ((S.X.obj (A.stars.obj j)).l i).Thin) :
    (((S.reel A).X n).l i).Thin :=
  hub_thin (X:=A.stars ⋙ S.X) _ _ t _

end Studio
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
