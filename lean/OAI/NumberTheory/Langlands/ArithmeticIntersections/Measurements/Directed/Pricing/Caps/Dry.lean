module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Measure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Scroll.ScrollBasic

/-!
# Dry bounds

Old vertical gain, uniformly across scrolls. We will bound
panels by putting a single color on the wire. At each leaf
switching to that color costs an amount linear in the clock.
No cost from the panel gates or the fit of the baths
(uniform even for enormous baths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter
open scoped Ac NNReal
open Dress

namespace Caps

open Probability.Langlands

variable {C : Ac.{0}} [Tensor C] {k : Kit C}

structure Dry (k : Kit C) (A B : Dress C) (f : Mor A.obj B.obj) (x : ℝ) : Prop where
  src : A.Valid k
  tgt : B.Valid k
  vanishes {s} (h : Scroll.Law s k) : callPayoff (s.law A B f) x = 0

namespace Dry

variable {A B D E : Dress C} {f : Mor A.obj B.obj} {x y : ℝ}

lemma ceiling {a b} (ha : A.Band k a) (hb : B.Band k b) {c} (p : k.Pays c f) :
    Dry k A B f (a+b+k.cost c) :=
  ⟨ha.valid,hb.valid,fun h => (h.capped ha.valid hb.valid f).call_eq_zero.mpr
    (h.ceiling ha hb p)⟩

lemma seq {g} (p : Dry k A B f x) (q : Dry k B D g y) :
    Dry k A D (f ≫ₐ g) (x+y) := by
  refine ⟨p.src,q.tgt,fun h => le_antisymm
    ((h.seq p.src p.tgt q.tgt f g x y).trans ?_) (callPayoff_nonneg ..)⟩
  rw [p.vanishes h,q.vanishes h,zero_add]

lemma tensor {g} (p : Dry k A B f x) (q : Dry k D E g y) :
    Dry k (A.pair D) (B.pair E) (f ⊗ₐ g) (x+y) := by
  refine ⟨p.src.pair q.src,p.tgt.pair q.tgt,fun h => ?_⟩
  have := h.finite p.src p.tgt f
  have := h.finite q.src q.tgt g
  apply (h.capped (p.src.pair q.src) (p.tgt.pair q.tgt) _).call_eq_zero.mpr
  rw [h.tensor p.src q.src p.tgt q.tgt]
  exact cap_conv
    ((h.capped p.src p.tgt _).call_eq_zero.mp (p.vanishes h))
    ((h.capped q.src q.tgt _).call_eq_zero.mp (q.vanishes h))

lemma finsum (a : A.Valid k) (b : B.Valid k) {L : Type} [Finite L]
    {f : L → Mor A.obj B.obj} (p : ∀ l, Dry k A B (f l) x) :
    Dry k A B (∑ᶠ l, f l) x := by
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  refine ⟨a,b,fun h => le_antisymm ((h.sum a b ..).trans ?_) (callPayoff_nonneg ..)⟩
  exact (Finset.sum_eq_zero fun l _ => (p l).vanishes h).le

lemma pre {g} (p : Dry k A B f x) (q : Dry k D A g 0) :
    Dry k D B (g ≫ₐ f) x :=
  zero_add x ▸ q.seq p

lemma post {g} (p : Dry k A B f x) (q : Dry k B D g 0) :
    Dry k A D (f ≫ₐ g) x :=
  add_zero x ▸ p.seq q

lemma id (a : A.Valid k) : Dry k A A (aid _) 0 :=
  ⟨a,a,fun h => h.clean_id a⟩

lemma left (p : Dry k A B f x) (a : D.Valid k) : Dry k (D.pair A) (D.pair B) (D.obj ◁ₐ f) x :=
  zero_add x ▸ (id a).tensor p

lemma right (p : Dry k A B f x) (a : D.Valid k) : Dry k (A.pair D) (B.pair D) (f ▷ₐ D.obj) x :=
  add_zero x ▸ p.tensor (id a)

lemma leaf {X Y} (u : k.good X) (v : k.good Y) {f} (p : k.Free f) (c) :
    Dry k (.leaf X c) (.leaf Y c) f 0 :=
  ⟨valid_leaf u _,valid_leaf v _,fun h => h.free u v p _⟩

lemma assoc (a : A.Valid k) (b : B.Valid k) (d : D.Valid k) :
    Dry k ((A.pair B).pair D) (A.pair (B.pair D)) (tAssoc ..).hom 0 :=
  ⟨(a.pair b).pair d,a.pair (b.pair d),fun h => (h.assoc a b d).1⟩

lemma braid (a : A.Valid k) (b : B.Valid k) :
    Dry k (A.pair B) (B.pair A) (tBraid ..).hom 0 :=
  ⟨a.pair b,b.pair a,fun h => (h.braid a b).1⟩

lemma fuse {X Y} (u : k.good X) (v : k.good Y) (c) :
    Dry k (.pair (.leaf X c) (.leaf Y c)) (.leaf (X ⊗ₒ Y) c) (aid _) 0 :=
  ⟨(valid_leaf u _).pair (valid_leaf v _),valid_leaf (u.tensor v) _,fun h => (h.fuse_pair u v _).1⟩

lemma split {X Y} (u : k.good X) (v : k.good Y) (c) :
    Dry k (.leaf (X ⊗ₒ Y) c) (.pair (.leaf X c) (.leaf Y c)) (aid _) 0 :=
  ⟨valid_leaf (u.tensor v) _,(valid_leaf u _).pair (valid_leaf v _),fun h => (h.fuse_pair u v _).2⟩

private lemma change {s : Scroll C} (h : s.Law k)
    (a : A.Valid k) (b : B.Valid k) (d : D.Valid k) (e : E.Valid k) :
    s.Change k ((A.pair B).pair (D.pair E)) ((A.pair D).pair (B.pair E))
      (tInterchange ..) :=
  h.trans (h.assoc' a b (d.pair e)) (h.trans
    (h.pair (h.refl a) (h.trans (h.assoc' b d e).symm (h.trans
      (h.pair (h.braid' b d) (h.refl e)) (h.assoc' d b e))))
    (h.assoc' a d (b.pair e)).symm)

lemma shuffle (a : A.Valid k) (b : B.Valid k) (d : D.Valid k) (e : E.Valid k) :
    Dry k ((A.pair B).pair (D.pair E)) ((A.pair D).pair (B.pair E)) (tInterchange ..).hom 0 :=
  ⟨(a.pair b).pair (d.pair e),(a.pair d).pair (b.pair e),fun h => (change h a b d e).hom.clean⟩

lemma unshuffle (a : A.Valid k) (b : B.Valid k) (d : D.Valid k) (e : E.Valid k) :
    Dry k ((A.pair D).pair (B.pair E)) ((A.pair B).pair (D.pair E)) (tInterchange ..).inv 0 :=
  ⟨(a.pair d).pair (b.pair e),(a.pair b).pair (d.pair e),fun h => (change h a b d e).inv.clean⟩

end Dry

variable {A B U V : Dress C} {X Y : C} {d : Pole} {c : ℝ≥0} {x y z : ℝ}

/-- Dry bound for a jack; use color c on its socket. -/
def Quiet (k : Kit C) (c : ℝ≥0) (A B : Dress C) (X : C) (d : Pole)
    (j : Jack d A.obj B.obj X) (x : ℝ) :=
  match d with
  | .send => Dry k A (B.pair (.leaf X c)) j x
  | .take => Dry k (A.pair (.leaf X c)) B j x

namespace Quiet

lemma attach {j k' f}
    (a : Quiet k c A B X .send j x) (b : Quiet k c U V Y .take k' z)
    (p : Dry k (.leaf X c) (.leaf Y c) f y) :
    Dry k (A.pair U) (B.pair V) (Jack.attach f j k') (x+(y+z)) := by
  unfold Quiet at a b
  exact (a.right b.src.1).seq
    ((((p.left b.src.1).seq b).pre (.braid p.src b.src.1) |>.left a.tgt.1).pre
      (.assoc a.tgt.1 p.src b.src.1))

lemma pair {j l} (a : Quiet k c A B X d j x) (b : Quiet k c U V Y d l y) :
    Quiet k c (A.pair U) (B.pair V) (X ⊗ₒ Y) d (j.pair l) (x+y) := by
  cases d with
  | send =>
    unfold Quiet at a b
    have h1 : k.good X := a.tgt.2
    have h2 : k.good Y := b.tgt.2
    have h3 : B.Valid k := a.tgt.1
    have h4 : V.Valid k := b.tgt.1
    have u := Dry.shuffle h3 (valid_leaf h1 c) h4 (valid_leaf h2 c)
    have v := u.post ((Dry.fuse h1 h2 c).left (h3.pair h4))
    rw [tMap_aid,Mor.seq_aid] at v
    exact ((a.tensor b).post v).pre (.id (a.src.pair b.src))
  | take =>
    unfold Quiet at a b
    have h1 : k.good X := a.src.2
    have h2 : k.good Y := b.src.2
    have h3 : A.Valid k := a.src.1
    have h4 : U.Valid k := b.src.1
    have u := Dry.unshuffle h3 (valid_leaf h1 c) h4 (valid_leaf h2 c)
    have v := u.pre ((Dry.split h1 h2 c).left (h3.pair h4))
    rw [tMap_aid,Mor.aid_seq] at v
    exact ((a.tensor b).post (.id (a.tgt.pair b.tgt))).pre v

lemma mono_leaf {W} (u : k.good X) (v : k.good Y) (w : k.good W)
    {j : Jack d X Y W} (h : k.Free j) :
    Quiet k c (.leaf X c) (.leaf Y c) W d j 0 := by
  cases d
  · have t := (Dry.leaf u (v.tensor w) h c).post (.split v w c)
    rwa [Mor.seq_aid] at t
  · have t := (Dry.leaf (u.tensor w) v h c).pre (.fuse u w c)
    rwa [Mor.aid_seq] at t

lemma one (k : Kit C) (c d) :
    Quiet k c .one .one (tUnit C) d (.one d) 0 := by
  have a : Dry k .one (.leaf (tUnit C) c) (aid _) 0 :=
    ⟨valid_one _,valid_leaf k.good_unit _,fun h => (h.fuse_one c).1⟩
  have b : Dry k (.leaf (tUnit C) c) .one (aid _) 0 :=
    ⟨a.tgt,a.src,fun h => (h.fuse_one c).2⟩
  cases d
  · have p : Dry k (.leaf (tUnit C) c) (.pair .one (.leaf (tUnit C) c)) (tLUnit _).inv 0 :=
      ⟨a.tgt,a.src.pair a.tgt,fun h => (h.lunit a.tgt).2⟩
    have t := p.pre a
    rwa [Mor.aid_seq] at t
  · have p : Dry k (.pair .one (.leaf (tUnit C) c)) (.leaf (tUnit C) c) (tLUnit _).hom 0 :=
      ⟨a.src.pair a.tgt,a.tgt,fun h => (h.lunit a.tgt).1⟩
    have t := p.post b
    rwa [Mor.seq_aid] at t

lemma paint {j} (a : Quiet k c A B X d j 0) {c'}
    (p : Dry k (.leaf X c) (.leaf X c') (aid _) x)
    (q : Dry k (.leaf X c') (.leaf X c) (aid _) x) :
    Quiet k c' A B X d j x := by
  cases d
  · unfold Quiet at a
    have u := (p.left (D := B) a.tgt.1).pre a
    rwa [tMap_aid,Mor.seq_aid] at u
  · unfold Quiet at a
    have u := (q.left (D := A) a.src.1).post a
    rwa [tMap_aid,Mor.aid_seq] at u

end Quiet

end Caps

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
