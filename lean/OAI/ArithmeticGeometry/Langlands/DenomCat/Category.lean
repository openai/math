module

public import OAI.ArithmeticGeometry.Langlands.DenomCat.Objects
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Denominator category

## Padding and sums

We first construct the tensor product of denominator objects,
then pad by tensoring with a unit. This allows the construction
of biproducts from biproducts on a common denominator.
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C}

lemma Tri.pair {P Q R u v w P' Q' R' u' v' w' : C}
    {f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)} {g : Mor (Q ⊗ₒ w) (R ⊗ₒ v)} {h}
    {f' : Mor (P' ⊗ₒ v') (Q' ⊗ₒ u')} {g' : Mor (Q' ⊗ₒ w') (R' ⊗ₒ v')} {h'}
    (a : Tri f g h) (b : Tri f' g' h') :
    Tri (beside f f') (beside g g') (beside h h') := by
  unfold Tri at *
  let sep := fun (P Q u v x y : C) =>
    ((tInterchange P Q u v).tensor (.refl (x ⊗ₒ y))).trans (tInterchange ..)
  refine Eq.trans ?_ ((congrArg₂
    (fun m n => (sep P P' v v' w w').hom ≫ₐ m ⊗ₐ n ≫ₐ (sep ..).inv) a b).trans ?_)
  all_goals
    simp only [sep, beside, tInterchange, sw, tSwapRight_hom]
    strings

lemma Swap.pair {P Q u v : C}
    {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)} {t : Mor (Q ⊗ₒ v) (Q ⊗ₒ v)}
    (a : Swap s) (b : Swap t) :
    Swap (beside s t) where
  tri := a.tri.pair b.tri
  inv := by
    simp only [beside, Mor.seq_assoc, IsoA.inv_hom_seq]
    rw [← Mor.seq_assoc (s ⊗ₐ t), tMap_seq_tMap, a.inv, b.inv, tMap_aid, Mor.aid_seq,
      IsoA.hom_inv]

lemma swapTwin (u : C) : Swap (tBraid u u).hom where
  tri := by simp only [Tri, sw, tSwapRight_hom]; strings
  inv := tSymmetry ..

namespace Obj

def base (r : Admits C) (P : C) : Obj r where
  num := P
  den := tUnit C
  ok := r.unit
  swap := aid _
  valid := {
    tri := by simp only [Tri, sw, tSwapRight_hom]; strings
    inv := Mor.aid_seq _
  }

/-- Auxiliary padded unit. -/
def twin (u : C) (hu : r.good u) : Obj r where
  num := u
  den := u
  ok := hu
  swap := (tBraid u u).hom
  valid := swapTwin u

def pair (X Y : Obj r) : Obj r where
  num := X.num ⊗ₒ Y.num
  den := X.den ⊗ₒ Y.den
  ok := r.mul X.ok Y.ok
  swap := beside X.swap Y.swap
  valid := X.valid.pair Y.valid

def one (r : Admits C) := base r (tUnit C)

end Obj

variable {X Y Z X' Y' Z' : Obj r}

namespace Arrow

def pair (f : Arrow X Y) (g : Arrow X' Y') : Arrow (X.pair X') (Y.pair Y') :=
  ⟨beside f.crossing g.crossing, f.left.pair g.left, f.right.pair g.right⟩

lemma seq_pair (f : Arrow X Y) (g : Arrow X' Y') (h : Arrow Y Z) (k : Arrow Y' Z') :
    (f.seq h).pair (g.seq k) = (f.pair g).seq (h.pair k) :=
  (eq ((tri_seq f h).pair (tri_seq g k))).symm

end Arrow

namespace Bridge

def pair (b : Bridge X Y) (c : Bridge X' Y') : Bridge (X.pair X') (Y.pair Y') where
  fwd := b.fwd.pair c.fwd
  fro := b.fro.pair c.fro
  to_fro := by rw [← Arrow.seq_pair, b.to_fro, c.to_fro]; rfl
  fro_to := by rw [← Arrow.seq_pair, b.fro_to, c.fro_to]; rfl

def refl (X : Obj r) : Bridge X X :=
  ⟨.refl _, .refl _, Arrow.refl_seq _, Arrow.seq_refl _⟩

def symm (b : Bridge X Y) : Bridge Y X := ⟨b.fro, b.fwd, b.fro_to, b.to_fro⟩

lemma inject (b : Bridge X Y) (f : Arrow X Z) : b.fwd.seq (b.fro.seq f) = f := by
  rw [← Arrow.seq_assoc, b.to_fro, Arrow.refl_seq]

lemma retract (b : Bridge X Y) (f : Arrow Y Z) : b.fro.seq (b.fwd.seq f) = f :=
  b.symm.inject f

def trans (b : Bridge X Y) (c : Bridge Y Z) : Bridge X Z where
  fwd := b.fwd.seq c.fwd
  fro := c.fro.seq b.fro
  to_fro := by rw [Arrow.seq_assoc, inject, to_fro]
  fro_to := by rw [Arrow.seq_assoc, retract, fro_to]

lemma twin (u : C) (hu : r.good u) : Nonempty (Bridge (.one r) (.twin u hu)) := by
  refine ⟨⟨⟨(tBraid (tUnit C) u).hom, ?_, ?_⟩, ⟨(tBraid u (tUnit C)).hom, ?_, ?_⟩,
    Arrow.eq ?_, Arrow.eq ?_⟩⟩
  all_goals
    simp only [Tri, Obj.twin, Obj.one, Obj.base, sw, tSwapRight_hom, Arrow.refl]
    strings

lemma left (X : Obj r) :
    ∃ b : Bridge ((Obj.one r).pair X) X,
      Shot (tLUnit X.den) b.fwd (tLUnit X.num).hom := by
  refine Shot.iso _ _ ?_
  simp only [Obj.pair, Obj.one, Obj.base, beside, tInterchange]
  strings

lemma right (X : Obj r) :
    ∃ b : Bridge (X.pair (.one r)) X,
      Shot (tRUnit X.den) b.fwd (tRUnit X.num).hom := by
  refine Shot.iso _ _ ?_
  simp only [Obj.pair, Obj.one, Obj.base, beside, tInterchange]
  strings

/-- Pad left or right. -/
lemma pad (X : Obj r) (u : C) (hu : r.good u) :
    Nonempty (Bridge X ((Obj.twin u hu).pair X)) ∧
      Nonempty (Bridge X (X.pair (.twin u hu))) := by
  obtain ⟨l, _⟩ := left X
  obtain ⟨r, _⟩ := right X
  obtain ⟨t⟩ := twin u hu
  exact ⟨⟨l.symm.trans (t.pair (.refl X))⟩, ⟨r.symm.trans ((refl X).pair t)⟩⟩

end Bridge

namespace Obj

/-- Data for a biproduct. -/
structure Fork (X Y : Obj r) where
  sum : Obj r
  i : Arrow X sum
  j : Arrow Y sum
  p : Arrow sum X
  q : Arrow sum Y
  ip : i.seq p = Arrow.refl X
  iq : i.seq q = 0
  jp : j.seq p = 0
  jq : j.seq q = Arrow.refl Y
  total : p.seq i + q.seq j = Arrow.refl sum

private def Fork.pull (b : Bridge X X') (c : Bridge Y Y') (F : Fork X' Y') : Fork X Y where
  sum := F.sum
  i := b.fwd.seq F.i
  j := c.fwd.seq F.j
  p := F.p.seq b.fro
  q := F.q.seq c.fro
  ip := by rw [Arrow.seq_assoc, ← Arrow.seq_assoc F.i, F.ip, Arrow.refl_seq, b.to_fro]
  iq := by rw [Arrow.seq_assoc, ← Arrow.seq_assoc F.i, F.iq, Arrow.zero_seq, Arrow.seq_zero]
  jp := by rw [Arrow.seq_assoc, ← Arrow.seq_assoc F.j, F.jp, Arrow.zero_seq, Arrow.seq_zero]
  jq := by rw [Arrow.seq_assoc, ← Arrow.seq_assoc F.j, F.jq, Arrow.refl_seq, c.to_fro]
  total := by rw [Arrow.seq_assoc, Arrow.seq_assoc, b.retract, c.retract, F.total]

open bip

variable {P Q u : C}

omit [Tensor C] in
private lemma test (F : AF C C) {Z} {f g : Mor (F (bip P Q)) Z}
    (a : F.map inl ≫ₐ f = F.map inl ≫ₐ g)
    (b : F.map inr ≫ₐ f = F.map inr ≫ₐ g) : f = g := by
  apply (F.bipIso P Q).inv_isIso.cancel_left.mp
  apply ext_out <;> simpa

omit [Tensor C] in
private lemma block (F : AF C C) (s : Mor (F P) (F P)) (t : Mor (F Q) (F Q)) :
    ∃ k : Mor (F (bip P Q)) (F (bip P Q)),
      F.map inl ≫ₐ k = s ≫ₐ F.map inl ∧
      F.map inr ≫ₐ k = t ≫ₐ F.map inr ∧
      F.map fst ≫ₐ s = k ≫ₐ F.map fst ∧
      F.map snd ≫ₐ t = k ≫ₐ F.map snd := by
  exact ⟨(F.bipIso P Q).hom ≫ₐ bip.map s t ≫ₐ (F.bipIso P Q).inv, by simp⟩

variable {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)} {t : Mor (Q ⊗ₒ u) (Q ⊗ₒ u)}

private lemma inducedInv (a : Swap s) {f : Mor P Q}
    (e : f ▷ₐ u ≫ₐ t = s ≫ₐ f ▷ₐ u) :
    f ▷ₐ u ≫ₐ t ≫ₐ t = f ▷ₐ u ≫ₐ aid _ := by
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, e, ← Mor.seq_assoc, a.inv, Mor.aid_seq, Mor.seq_aid]

private lemma inducedTri (a : Swap s) {f : Mor P Q}
    (e : f ▷ₐ u ≫ₐ t = s ≫ₐ f ▷ₐ u) :
    (f ▷ₐ u) ▷ₐ u ≫ₐ t ▷ₐ u ≫ₐ sw .. ≫ₐ t ▷ₐ u =
      (f ▷ₐ u) ▷ₐ u ≫ₐ sw .. ≫ₐ t ▷ₐ u ≫ₐ sw .. := by
  have v : (f ▷ₐ u) ▷ₐ u ≫ₐ t ▷ₐ u = s ▷ₐ u ≫ₐ (f ▷ₐ u) ▷ₐ u := by
    rw [← wr_seq, e, wr_seq]
  have w : (f ▷ₐ u) ▷ₐ u ≫ₐ sw .. = sw .. ≫ₐ (f ▷ₐ u) ▷ₐ u := tSwapRight_nat ..
  rw [raₐ% v, raₐ% w, v, raₐ% w, raₐ% v, w, raₐ% (show _ = _ from a.tri)]

-- Biproduct: use the block diagonal exchange; test axioms on summands.
private lemma equal_den (a : Swap s) (b : Swap t) (hu : r.good u) :
    Nonempty (Fork (r := r) ⟨P, u, hu, s, a⟩ ⟨Q, u, hu, t, b⟩) := by
  let X : Obj r := ⟨P, u, hu, s, a⟩
  let Y : Obj r := ⟨Q, u, hu, t, b⟩
  obtain ⟨k, l, m, n, o⟩ := block (tRight u) s t
  have valid : Swap k :=
    ⟨test ((tRight u).seq (tRight u)) (inducedTri a l) (inducedTri b m),
      test (tRight u) (inducedInv a l) (inducedInv b m)⟩
  let S : Obj r := ⟨bip P Q, u, hu, k, valid⟩
  obtain ⟨i, hi⟩ := Shot.make (X := X) (Y := S) (i := .refl u) l
  obtain ⟨j, hj⟩ := Shot.make (X := Y) (Y := S) (i := .refl u) m
  obtain ⟨p, hp⟩ := Shot.make (X := S) (Y := X) (i := .refl u) n
  obtain ⟨q, hq⟩ := Shot.make (X := S) (Y := Y) (i := .refl u) o
  have e : (IsoA.refl u).trans (.refl u) = .refl u := by simp
  exact ⟨⟨S, i, j, p, q,
    (hi.seq hp).detect (Shot.refl X) e (inl_fst P Q),
    (hi.seq hq).detect (Shot.zero _) e (inl_snd P Q),
    (hj.seq hp).detect (Shot.zero _) e (inr_fst P Q),
    (hj.seq hq).detect (Shot.refl Y) e (inr_snd P Q),
    ((hp.seq hi).add (hq.seq hj)).detect (Shot.refl S) e (total P Q)⟩⟩

lemma fork_exists (X Y : Obj r) : Nonempty (Fork X Y) := by
  obtain ⟨b⟩ := (Bridge.pad X _ Y.ok).2
  obtain ⟨c⟩ := (Bridge.pad Y _ X.ok).1
  suffices Nonempty (Fork (X.pair (.twin _ Y.ok)) ((Obj.twin _ X.ok).pair Y)) from
    this.map (Fork.pull b c)
  exact equal_den (X.pair (.twin _ Y.ok)).valid ((Obj.twin _ X.ok).pair Y).valid
    (r.mul X.ok Y.ok)

def fork (X Y : Obj r) : Fork X Y := Classical.choice (fork_exists X Y)

end Obj
end OAI.ArithmeticGeometry.Langlands.DenomCat

/-!
## Now form the additive category
-/

namespace OAI.ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C}

lemma Obj.zero_refl (r : Admits C) : Arrow.refl (base r 0) = 0 :=
  (Shot.refl _).detect (Shot.zero _) rfl (Mor.aid_zero _)

/-- Category of objects with denominators, arrows given by crossing. -/
def DC (r : Admits C) : Ac where
  Carrier := Obj r
  Hom := Arrow
  id := Arrow.refl
  seq := Arrow.seq
  id_seq := Arrow.refl_seq
  seq_id := Arrow.seq_refl
  seq_assoc := Arrow.seq_assoc
  add_seq := Arrow.add_seq
  seq_add := Arrow.seq_add
  zero := Obj.base r 0
  id_zero := Obj.zero_refl r
  plus X Y := (Obj.fork X Y).sum
  fst := (Obj.fork ..).p
  snd := (Obj.fork ..).q
  inl := (Obj.fork ..).i
  inr := (Obj.fork ..).j
  inl_fst X Y := (Obj.fork X Y).ip
  inl_snd X Y := (Obj.fork X Y).iq
  inr_fst X Y := (Obj.fork X Y).jp
  inr_snd X Y := (Obj.fork X Y).jq
  total X Y := (Obj.fork X Y).total

namespace DC

variable {A B J : DC r}

lemma cross_id (A : DC r) : (aid A).crossing = A.swap := rfl

lemma cross_zero : (0 : Mor A B).crossing = 0 := rfl

lemma cross_add (f g : Mor A B) : (f + g).crossing = f.crossing + g.crossing := rfl

lemma cross_tri (f : Mor A B) (g : Mor B J) :
    Tri f.crossing g.crossing (f ≫ₐ g).crossing :=
  Arrow.tri_seq f g

/- Show that an isomorphism gives an invertible crossing:
  * Whiskering by a denominator reflects isomorphisms (`reflect`).
  * Whiskering the crossing by the source denominator gives a
    factor of an isomorphism (`pathIso`); similarly the target
    denominator.
  * Whisker by both to conclude (`double`). -/
private lemma reflect {u P Q : C} (hu : r.good u) (f : Mor P Q)
    (h : Mor.IsIso (f ▷ₐ u)) : Mor.IsIso f := by
  obtain ⟨g, hg, kg⟩ := h
  have iso : Mor.IsIso ((f ▷ₐ u) ▷ₐ u) := (tRight u).map_isIso ⟨g, hg, kg⟩
  have sl : Slide g := by
    apply iso.cancel_left.mp
    unfold sw
    rw [← Mor.seq_assoc, ← wr_seq, hg, raₐ% tSwapRight_nat, ← wr_seq, hg,
      tMap_aid, Mor.aid_seq, Mor.seq_aid]
  obtain ⟨a, rfl⟩ := r.fill hu _ sl
  exact ⟨a, r.cancel hu _ _ (by rw [wr_seq, hg, tMap_aid]),
    r.cancel hu _ _ (by rw [wr_seq, kg, tMap_aid])⟩

private lemma pathIso (f : IsoA A B) :
    Mor.IsIso (f.hom.crossing ▷ₐ A.den ≫ₐ sw .. ≫ₐ f.inv.crossing ▷ₐ A.den) := by
  rw [cross_tri, f.hom_inv, cross_id]
  exact (tSwapRight ..).hom_isIso.seq (((tRight B.den).map_isIso A.valid.iso).seq
    (tSwapRight ..).hom_isIso)

omit [Tensor C] in
private lemma middleIso {P Q R S : C} {f : Mor P Q} {g : Mor Q R} {h : Mor R S}
    (a : Mor.IsIso (f ≫ₐ g)) (b : Mor.IsIso (g ≫ₐ h)) : Mor.IsIso g := by
  obtain ⟨u, _, hu⟩ := a
  obtain ⟨v, hv, _⟩ := b
  have e : u ≫ₐ f = h ≫ₐ v := by
    rw [← Mor.aid_seq (_ ≫ₐ v), ← hu, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc g,
      hv, Mor.seq_aid]
  exact ⟨u ≫ₐ f, by rw [e, ← Mor.seq_assoc, hv], by rw [Mor.seq_assoc, hu]⟩

private lemma double {P Q R S v w : C} {g : Mor P Q} {f : Mor S (P ⊗ₒ v)}
    {h : Mor (Q ⊗ₒ w) R}
    (a : Mor.IsIso (f ≫ₐ g ▷ₐ v)) (b : Mor.IsIso (g ▷ₐ w ≫ₐ h))
    (hv : r.good v) (hw : r.good w) : Mor.IsIso g := by
  have a' : Mor.IsIso ((f ≫ₐ g ▷ₐ v) ▷ₐ w ≫ₐ sw ..) :=
    ((tRight w).map_isIso a).seq (tSwapRight ..).hom_isIso
  have b' : Mor.IsIso ((g ▷ₐ w ≫ₐ h) ▷ₐ v) := (tRight v).map_isIso b
  unfold sw at a'
  rw [wr_seq, Mor.seq_assoc, tSwapRight_nat, ← Mor.seq_assoc] at a'
  rw [wr_seq] at b'
  exact reflect hw _ (reflect hv _ (middleIso a' b'))

/-- An isomorphism is an isomorphism after clearing. -/
lemma cross_iso (f : IsoA A B) : Mor.IsIso f.hom.crossing := by
  have a := pathIso f.symm
  rw [← Mor.seq_assoc] at a
  exact double a (pathIso f) B.ok A.ok

def iso (b : Bridge A B) : IsoA A B :=
  ⟨b.fwd, b.fro, b.to_fro, b.fro_to⟩

/-- Synchronized representation once denominators identified.
`h` is the picture of `f` against the identification `i`.
This restates `Shot` for the additive category. -/
def Picture (i : IsoA A.den B.den) (f : Mor A B) (h : Mor A.num B.num) : Prop :=
  Shot i f h

namespace Picture

variable {i : IsoA A.den B.den} {f : Mor A B} {h : Mor A.num B.num}

lemma source (p : Picture i f h) :
    A.num ◁ₐ i.inv ≫ₐ A.swap ≫ₐ h ▷ₐ A.den = f.crossing :=
  Shot.source p

lemma target (p : Picture i f h) :
    h ▷ₐ B.den ≫ₐ B.swap ≫ₐ B.num ◁ₐ i.inv = f.crossing :=
  Shot.target p

lemma obtain_picture (i : IsoA A.den B.den) (f : Mor A B) : ∃ h, Picture i f h :=
  Shot.find i f

lemma unique (p : Picture i f h) {h'} (q : Picture i f h') : h = h' :=
  Shot.unique p q

lemma id (A : DC r) : Picture (.refl _) (aid A) (aid A.num) :=
  Shot.refl A

lemma add (p : Picture i f h) {g k} (q : Picture i g k) : Picture i (f + g) (h + k) :=
  Shot.add p q

lemma zero (i : IsoA A.den B.den) : Picture i (0 : Mor A B) 0 :=
  Shot.zero i

lemma seq (p : Picture i f h) {j : IsoA B.den J.den} {g : Mor B J} {k} (q : Picture j g k) :
    Picture (i.trans j) (f ≫ₐ g) (h ≫ₐ k) :=
  Shot.seq p q

lemma detect (p : Picture i f h) {j g k} (q : Picture (A := A) (B := B) j g k)
    (e : i = j) (e' : h = k) : f = g :=
  Shot.detect p q e e'

lemma first (p : Picture i f h) (g : Mor B J) :
    (f ≫ₐ g).crossing = h ▷ₐ J.den ≫ₐ g.crossing ≫ₐ J.num ◁ₐ i.inv :=
  Shot.pre p g

lemma second (p : Picture i f h) (g : Mor J A) :
    (g ≫ₐ f).crossing = J.num ◁ₐ i.inv ≫ₐ g.crossing ≫ₐ h ▷ₐ J.den :=
  Shot.post p g

lemma iso (e : IsoA A.num B.num)
    (sq : e.hom ⊗ₐ i.hom ≫ₐ B.swap = A.swap ≫ₐ e.hom ⊗ₐ i.hom) :
    ∃ g : IsoA A B, Picture i g.hom e.hom :=
  let ⟨b, p⟩ := Shot.iso i e sq
  ⟨DC.iso b, p⟩

end Picture

/-- Realignment, at arbitrarily large denominator. -/
theorem pad (A : DC r) (v : C) (hv : r.good v) :
    ∃ B : DC r, Nonempty (IsoA A B) ∧ Nonempty (IsoA B.den (A.den ⊗ₒ v)) := by
  obtain ⟨b⟩ := (Bridge.pad A v hv).2
  exact ⟨A.pair (.twin v hv), ⟨iso b⟩, ⟨.refl _⟩⟩

end DC
end OAI.ArithmeticGeometry.Langlands.DenomCat
