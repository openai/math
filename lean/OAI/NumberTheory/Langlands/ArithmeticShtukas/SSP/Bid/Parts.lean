module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Braid
public import OAI.NumberTheory.Langlands.AbelEnd

/-!
# Working with retracts

Bridge between idempotent flag algebra and objects of additive
categories. In particular,

* generating flag algebra expressions from triangular input;
* consuming them with triangular output under an equivariant
  "column" operation in (possibly) another additive category.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

open scoped Ac
open Mor

variable {C : Ac.{0}} {W Z X X' Y Y' : C}

structure Part (W X : C) where
  i : Mor X W
  r : Mor W X
  law : i ≫ₐ r = aid _

def corner (a : Mor X Y) (b : Mor X' Y') (c : Mor X' Y) :
    Mor (bip X X') (bip Y Y') :=
  bip.fst ≫ₐ a ≫ₐ bip.inl +
  bip.snd ≫ₐ b ≫ₐ bip.inr +
  bip.snd ≫ₐ c ≫ₐ bip.inl

namespace Part

def mark (s : Part W X) : Mor W W :=
  s.r ≫ₐ s.i

def put (s : Part W X) (t : Part Z Y) (f : Mor X Y) : Mor W Z :=
  s.r ≫ₐ f ≫ₐ t.i

def get (s : Part W X) (t : Part Z Y) (f : Mor W Z) : Mor X Y :=
  s.i ≫ₐ f ≫ₐ t.r

variable (s : Part W X) (t : Part Z Y)

lemma law_seq (f : Mor X Z) : s.i ≫ₐ s.r ≫ₐ f = f := by rw [← seq_assoc, law, aid_seq]

attribute [local simp] law law_seq

lemma idem : s.mark * s.mark = s.mark := by simp [mul_def, mark]

lemma get_put (f) : s.get t (s.put t f) = f := by simp [put, get]

lemma put_get (f) : s.put t (s.get t f) = s.mark ≫ₐ f ≫ₐ t.mark := by simp [put, get, mark]

lemma frame (f) : s.mark ≫ₐ s.put t f ≫ₐ t.mark = s.put t f := by simp [mark, put]

def whole (W : C) : Part W W :=
  ⟨aid _, aid _, by simp⟩

def iso (h : s.mark = 1) : IsoA X W :=
  ⟨s.i, s.r, s.law, h⟩

def turn (e : IsoA X' X) : Part W X' where
  i := e.hom ≫ₐ s.i
  r := s.r ≫ₐ e.inv
  law := by simp

lemma mark_turn (e : IsoA X' X) : (s.turn e).mark = s.mark := by simp [turn, mark]

lemma turn_put (e : IsoA X' X) (a : Mor X' X') (b : Mor X X)
    (h : a ≫ₐ e.hom = e.hom ≫ₐ b) :
    (s.turn e).put (s.turn e) a = s.put s b := by
  have := post h s.i
  simp only [seq_assoc] at this
  simp [put, turn, this]

def left (u : Part W (bip X X')) : Part W X :=
  ⟨bip.inl ≫ₐ u.i, u.r ≫ₐ bip.fst, by simp⟩

def right (u : Part W (bip X X')) : Part W X' :=
  ⟨bip.inr ≫ₐ u.i, u.r ≫ₐ bip.snd, by simp⟩

lemma cut (u : Part W (bip X X')) : Cut u.mark u.left.mark u.right.mark := by
  refine ⟨idem _, idem _, by simp [mul_def, mark, left, right],
    by simp [mul_def, mark, left, right], ?_⟩
  have h := pre u.r (post (bip.total X X') u.i)
  simpa only [seq_assoc, aid_seq, add_seq, seq_add, left, right, mark] using h

lemma corner_put (u : Part W (bip X X')) (v : Part Z (bip Y Y'))
    (a b c) :
    u.put v (corner a b c) =
      u.left.put v.left a + u.right.put v.right b + u.right.put v.left c := by
  simp [put, corner, left, right, add_seq, seq_add]

variable (s' : Part W X')

private lemma disj (h : s'.mark * s.mark = 0) : s.i ≫ₐ s'.r = 0 := by
  simpa [mul_def, mark] using pre s.i (post h s'.r)

def zip {e} (h : Cut e s.mark s'.mark) : Part W (bip X X') where
  i := bip.desc s.i s'.i
  r := bip.lift s.r s'.r
  law := by
    apply bip.ext_out <;> apply bip.ext_in <;>
      simp [disj _ _ h.pq, disj _ _ h.qp]

lemma mark_zip {e} (h : Cut e s.mark s'.mark) : (s.zip s' h).mark = e :=
  (bip.lift_desc ..).trans h.sum

lemma ext {s t : Part W X} (hi : s.i = t.i) (hr : s.r = t.r) : s = t := by
  cases s; cases t; congr

lemma left_zip {e} (h : Cut e s.mark s'.mark) : (s.zip s' h).left = s := by
  apply ext <;> simp [left, zip]

lemma right_zip {e} (h : Cut e s.mark s'.mark) : (s.zip s' h).right = s' := by
  apply ext <;> simp [right, zip]

end Part

lemma corner_zero (a : Mor X Y) (b : Mor X' Y') : corner a b 0 = bip.map a b := by
  simp [corner, bip.map, bip.lift]

variable {Λ : Type}

/-- Can express any realization of `f` as braided to some realization
of `g`. -/
def Dressed (f : Λ → Mor X X) (g : Λ → Mor Y Y) : Prop :=
  ∀ (W : C) (s : Part W X),
  ∃ t : Part W Y, t.mark = s.mark ∧ Braid s.mark (s.put s ∘ f) (t.put t ∘ g)

namespace Dressed

lemma refl (f : Λ → Mor X X) : Dressed f f :=
  fun _ s => ⟨s, rfl, .one ..⟩

lemma left {f : Λ → Mor X X} {g : Λ → Mor Y Y}
    {x : Λ → Mor X' X'} (h : Dressed f g)
    (e : IsoA X X') (he : ∀ i, f i ≫ₐ e.hom = e.hom ≫ₐ x i) :
    Dressed x g := by
  intro W s
  have hw := h W (s.turn e)
  exact (funext fun i => s.turn_put e _ _ (he i) :
    (s.turn e).put (s.turn e) ∘ f = s.put s ∘ x) ▸ (s.mark_turn e ▸ hw)

lemma right {f : Λ → Mor X X} {g : Λ → Mor Y Y}
    {y : Λ → Mor Y' Y'} (h : Dressed f g)
    (e : IsoA Y' Y) (he : ∀ i, y i ≫ₐ e.hom = e.hom ≫ₐ g i) :
    Dressed f y := by
  intro W s
  obtain ⟨t, r, b⟩ := h W s
  exact ⟨t.turn e, (t.mark_turn e).trans r,
    (funext fun i => t.turn_put e _ _ (he i) :
     (t.turn e).put (t.turn e) ∘ y = t.put t ∘ g).symm ▸ b⟩

private lemma stitched (s : Part W (bip X Z))
    (f : Λ → Mor X X) (z : Λ → Mor Z Z) (w : Λ → Mor Z X) :
    s.put s ∘ (fun i => corner (f i) (z i) (w i)) =
    stitch s.left.mark s.right.mark (s.left.put s.left ∘ f) (s.right.put s.right ∘ z)
      (s.right.put s.left ∘ w) := by
  funext i
  simp only [Function.comp_apply, Part.corner_put, stitch, mul_def, Part.frame]

lemma extend {f : Λ → Mor X X} {g : Λ → Mor Y Y} (h : Dressed f g)
    (z : Λ → Mor Z Z) (w : Λ → Mor Z X) :
    Dressed (fun i => corner (f i) (z i) (w i)) (fun i => bip.map (g i) (z i)) := by
  intro W s
  obtain ⟨t, r, b⟩ := h W s.left
  refine ⟨t.zip s.right (r.symm ▸ s.cut), t.mark_zip .., ?_⟩
  rw [stitched, ← show (fun i => corner (g i) (z i) ((0 : Λ → Mor Z Y) i)) = _ from
    funext fun i => corner_zero (g i) (z i)]
  rw [stitched, Part.left_zip, Part.right_zip, r,
    show s.right.put t ∘ (0 : Λ → Mor Z Y) = 0 by funext; simp [Part.put]]
  exact b.peel s.cut _ _

lemma graded {f g : Λ → Mor W W} (h : Dressed f g) : Graded f g := by
  obtain ⟨t, r, b⟩ := h W (.whole W)
  have e : (Part.whole W).mark = 1 := by simp [Part.whole, Part.mark, one_def]
  rw [e, show (Part.whole W).put (Part.whole W) ∘ f = f by
    funext; simp [Part.put, Part.whole]] at b
  refine ⟨_, b, Similar.symm ⟨⟨t.i, t.r, r.trans e, t.law⟩, fun _ => rfl⟩⟩

end Dressed

lemma Dressed.grow {f : Λ → Mor X X} {g : Λ → Mor Y Y}
    (h : Dressed f g) {z : Λ → Mor Z Z} {x : Λ → Mor W W}
    (e : IsoA (bip X Z) W)
    (hl : ∀ i, f i ≫ₐ (bip.inl ≫ₐ e.hom) = (bip.inl ≫ₐ e.hom) ≫ₐ x i)
    (hr : ∀ i, x i ≫ₐ (e.inv ≫ₐ bip.snd) = (e.inv ≫ₐ bip.snd) ≫ₐ z i) :
    Dressed x (fun i => bip.map (g i) (z i)) := by
  refine (h.extend z (fun i => bip.inr ≫ₐ e.hom ≫ₐ x i ≫ₐ e.inv ≫ₐ bip.fst)).left e
    (fun i => ?_)
  have hr' := hr i
  have hl' := post (hl i).symm e.inv
  simp only [seq_assoc, e.hom_inv, seq_aid] at hr' hl'
  have H : e.hom ≫ₐ x i ≫ₐ e.inv =
      corner (f i) (z i) (bip.inr ≫ₐ e.hom ≫ₐ x i ≫ₐ e.inv ≫ₐ bip.fst) := by
    apply bip.ext_out
    · simp [hl', corner, seq_add]
    apply bip.ext_in <;> simp [corner, seq_add, add_seq, hr']
  rw [← H]
  simp

/-- The converse direction: construct triangles/filtrations on arrows
from ring coordinates, when the column giving rise to them is
equivariant. -/
inductive Frame : {X Y : C} → Mor X Y → Mor X Y → Prop
  | same {X Y : C} (a : Mor X Y) : Frame a a
  | step {X Y X' Y' : C} {a b : Mor X Y} (h : Frame a b)
      (z : Mor X' Y') (w : Mor X' Y) : Frame (corner a z w) (bip.map b z)
  | iso {X Y X' Y' : C} {a b : Mor X Y} (h : Frame a b)
      {a' b' : Mor X' Y'}
      (s t : IsoA X X') (u v : IsoA Y Y')
      (ha : a ≫ₐ u.hom = s.hom ≫ₐ a')
      (hb : b ≫ₐ v.hom = t.hom ≫ₐ b') : Frame a' b'

variable {R : Type} [Ring R]

structure Wraps (f : (Λ → R) → Mor W Z) where
  src : R →+* Mor W W
  tgt : R →+* Mor Z Z
  add (x y) : f (x+y) = f x + f y
  roll (x p q) : f (fun i => p * x i * q) = src q ≫ₐ f x ≫ₐ tgt p

def Cuttable (C : Ac) : Prop :=
  ∀ {W : C} {e : Mor W W}, e * e = e → ∃ X : C, ∃ s : Part W X, s.mark = e

namespace Wraps

variable {f : (Λ → R) → Mor W Z} (w : Wraps f)
  {e p q : R} {x y : Λ → R}

private lemma blocks (s : Part W (bip X X')) (t : Part Z (bip Y Y'))
    (a : s.left.mark = w.src p) (b : s.right.mark = w.src q)
    (c : t.left.mark = w.tgt p) (d : t.right.mark = w.tgt q)
    (x z v) :
    s.get t (f (stitch p q x z v)) =
      corner (s.left.get t.left (f x)) (s.right.get t.right (f z))
        (s.right.get t.left (f v)) := by
  rw [← s.get_put t (corner ..), Part.corner_put,
    Part.put_get, Part.put_get, Part.put_get, a, b, c, d,
    ← w.roll, ← w.roll, ← w.roll, ← w.add, ← w.add]
  rfl

private lemma part (h : Braid e x y) (he : e * e = e) (hc : Cuttable C) :
    ∃ X Y, ∃ (s : Part W X) (t : Part Z Y),
      s.mark = w.src e ∧ t.mark = w.tgt e ∧ Frame (s.get t (f x)) (s.get t (f y)) := by
  have fs (p) (hp : p * p = p) := hc (e := w.src p) (by rw [← map_mul, hp])
  have ft (p) (hp : p * p = p) := hc (e := w.tgt p) (by rw [← map_mul, hp])
  induction h with
  | one e x =>
    obtain ⟨_, s, a⟩ := fs e he
    obtain ⟨_, t, b⟩ := ft e he
    exact ⟨_, _, s, t, a, b, .same _⟩
  | @peel e p q x y h c z v ih =>
    obtain ⟨_, _, s, t, a, b, r⟩ := ih c.pp
    obtain ⟨_, s', a'⟩ := fs q c.qq
    obtain ⟨_, t', b'⟩ := ft q c.qq
    have ks : Cut (w.src e) s.mark s'.mark := a.symm ▸ a'.symm ▸ c.map w.src
    have kt : Cut (w.tgt e) t.mark t'.mark := b.symm ▸ b'.symm ▸ c.map w.tgt
    refine ⟨_, _, s.zip s' ks, t.zip t' kt, s.mark_zip .., t.mark_zip .., ?_⟩
    have hw := w.blocks (s.zip s' ks) (t.zip t' kt)
      ((s.left_zip s' ks).symm ▸ a) ((s.right_zip s' ks).symm ▸ a')
      ((t.left_zip t' kt).symm ▸ b) ((t.right_zip t' kt).symm ▸ b')
    simp only [Part.left_zip, Part.right_zip] at hw
    have f0 : f 0 = 0 := by simpa using w.add 0 0
    rw [hw, hw, show s'.get t (f 0) = 0 by simp [f0, Part.get], corner_zero]
    exact r.step _ _

include w

lemma braid (h : Braid 1 x y) (hc : Cuttable C) : Frame (f x) (f y) := by
  obtain ⟨_, _, s, t, a, b, r⟩ := w.part h (one_mul _) hc
  rw [map_one] at a b
  have sq z : s.get t (f z) ≫ₐ (t.iso b).hom = (s.iso a).hom ≫ₐ f z := by
    have : t.r ≫ₐ t.i = aid _ := b
    simp [Part.get, Part.iso, this]
  exact r.iso _ _ _ _ (sq x) (sq y)

omit w in
private def along (u : Rˣ) (g : R →+* Mor W W) : IsoA W W :=
  ⟨g u.val, g u.inv,
    by rw [← mul_def, ← map_mul, u.inv_val, map_one]; rfl,
    by rw [← mul_def, ← map_mul, u.val_inv, map_one]; rfl⟩

lemma similar_iso (h : Similar x y) :
    ∃ (s : IsoA W W) (t : IsoA Z Z), f x ≫ₐ t.hom = s.hom ≫ₐ f y := by
  obtain ⟨u, h⟩ := h
  refine ⟨along u w.src, along u w.tgt, ?_⟩
  rw [funext h, w.roll]
  change _ = (along u w.src).hom ≫ₐ (along u w.src).inv ≫ₐ _ ≫ₐ (along u w.tgt).hom
  simp

lemma graded (h : Graded x y) (hc : Cuttable C) : Frame (f x) (f y) := by
  obtain ⟨z, b, h⟩ := h
  obtain ⟨s, t, e⟩ := w.similar_iso h
  exact (w.braid b hc).iso (.refl _) s (.refl _) t (by simp) e

end Wraps
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
