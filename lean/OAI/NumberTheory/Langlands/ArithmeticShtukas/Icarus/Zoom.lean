module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Label

/-!
# Positive formulas for updating the observed range

A pair of actor messages (peg and cargo), admitted by the ink and read on some
canvas yields the range predicate in K (its icon). Through spectator and
postprocessing operations oriented with asset labels, the icon of the result is
given by a uniform positive primitive formula from the original icon.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Coat Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {v : x.View} {d : ink x} {c : Canvas K}
variable {X Y Z : K}

/-- A small language of positive formulas. -/
inductive Zoom : K → K → Type where
  | same {X : K} : Zoom X X
  | map {X Y : K} (f : Mor X Y) : Zoom X Y
  | thru {X Y Z : K} : Zoom X Y → Zoom Y Z → Zoom X Z
  | cyl {X : K} (w) : Zoom X (X ⊗ₒ w)

namespace Zoom

def eval (S : WireSys K) {X Y : K} : Zoom X Y → S.pred X → S.pred Y
  | .same => id
  | .map f => S.map f
  | .thru p q => eval S q ∘ eval S p
  | .cyl w => S.ten.cyl w

lemma chain (S : WireSys K) (p : Zoom X Y) (q : Zoom Y Z) (u) :
    (p.thru q).eval S u = q.eval S (p.eval S u) := by rw [eval]; rfl

abbrev push {Y' Z'} (f : Mor Y Y') (g : Mor Z Z') : Zoom (bip Y Z) (bip Y' Z') :=
  .map (bip.map f g)

abbrev splitter (Y Z W : K) : Mor ((bip Y Z) ⊗ₒ W) (bip (Y ⊗ₒ W) (Z ⊗ₒ W)) :=
  bip.lift (bip.fst ▷ₐ W) (bip.snd ▷ₐ W)

abbrev turn (W : K) : Zoom (bip Y Z) (bip (Y ⊗ₒ W) (Z ⊗ₒ W)) :=
  .thru (.cyl W) (.map (splitter ..))

section
variable (c) (p : Mor (c.see X) (c.see Y)) (m : Mor (c.see X) (c.see Z))

lemma fork_eq (h : Mor (c.see X) (c.see (bip Y Z)))
    (h₁ : h ≫ₐ c.see.map bip.fst = p) (h₂ : h ≫ₐ c.see.map bip.snd = m) :
    fork c p m = h := by
  rw [← h₁, ← h₂]
  apply Mor.ext; intro a
  rw [fork_apply, Mor.seq_apply, Mor.seq_apply, c.see.pair_eta]

lemma post {Y' Z'} (f : Mor Y Y') (g : Mor Z Z') :
    icon c (p ≫ₐ c.see.map f) (m ≫ₐ c.see.map g) =
      (push f g).eval c.sys (icon c p m) := by
  have r : fork c (p ≫ₐ c.see.map f) (m ≫ₐ c.see.map g) =
      fork c p m ≫ₐ c.see.map (bip.map f g) := by
    apply fork_eq
    · rw [Mor.seq_assoc, ← c.see.map_seq, bip.map_fst, c.see.map_seq,
        ← Mor.seq_assoc, fork_fst]
    · rw [Mor.seq_assoc, ← c.see.map_seq, bip.map_snd, c.see.map_seq,
        ← Mor.seq_assoc, fork_snd]
  rw [icon, r, Mor.range_seq, push, eval]
  rfl

lemma pre {X'} (e : IsoA X' X) :
    icon c (c.see.map e.hom ≫ₐ p) (c.see.map e.hom ≫ₐ m) = icon c p m := by
  have r : fork c (c.see.map e.hom ≫ₐ p) (c.see.map e.hom ≫ₐ m) =
      (c.see.iso e).hom ≫ₐ fork c p m := by
    rw [fork, fork, Mor.seq_add, Mor.seq_assoc, Mor.seq_assoc]; rfl
  rw [icon, r, Mor.range_seq, Mor.epic_iff_range.mp (c.see.iso e).hom_epic, Mor.push_top]

lemma wr (W : K) :
    icon c (c.port.active.wr p W) (c.port.active.wr m W) =
      (turn W).eval c.sys (icon c p m) := by
  let a := c.port.active
  have r : fork c (a.wr p W) (a.wr m W) =
      a.wr (fork c p m) W ≫ₐ c.see.map (splitter ..) := by
    apply fork_eq
    · rw [Mor.seq_assoc, ← c.see.map_seq, splitter, bip.lift_fst,
        ← a.wr_passive, ← a.wr_seq, fork_fst]
    · rw [Mor.seq_assoc, ← c.see.map_seq, splitter, bip.lift_snd,
        ← a.wr_passive, ← a.wr_seq, fork_snd]
  rw [icon, r, Mor.range_seq, turn, chain, eval, eval]
  change _ = (c.see.map (splitter Y Z W)).push (c.port.ten.cylSb W (fork c p m).range)
  congr 1
  rw [← Mor.push_top, ← Mor.push_top, TensorPP.cyl_push]
  exact congrArg _ (c.port.ten.cyl_top W).symm

end
end Zoom

/-- Observed mark. -/
structure Flash (i : Image v d c) (a : Tab x X) (b : Tab x Y) (t : Tab x Z)
    (p : a.Arr b) (m : a.Arr t) (u : c.sys.pred (bip Y Z)) : Prop where
  ok : d.ok p
  more : d.ok m
  observed : icon c (gloss i a b p) (gloss i a t m) = u

namespace Flash

variable (s : Still x d) {i : Image v d c}
variable {a : Tab x X} {b : Tab x Y} {t : Tab x Z}
variable {p : a.Arr b} {m : a.Arr t} {u : c.sys.pred (bip Y Z)} {W : K}
include s

lemma wr (k : Tab x W) (h : Flash i a b t p m u) :
    Flash i (a.pair k) (b.pair k) (t.pair k)
      (x.B.A.wr p k.aux) (x.B.A.wr m k.aux) ((Zoom.turn W).eval c.sys u) :=
  ⟨d.wr h.ok _, d.wr h.more _, by
    rw [gloss_wr i s _ _ _ h.ok, gloss_wr i s _ _ _ h.more,
      Zoom.wr, h.observed]⟩

lemma post (h : Flash i a b t p m u)
    {Y' Z'} {b' : Tab x Y'} {t' : Tab x Z'}
    {f : Mor Y Y'} {g : Mor Z Z'} {f' g'}
    (hf : b.Pull b' f f') (hg : t.Pull t' g g') :
    Flash i a b' t' (p ≫ₐ x.B.F.map f') (m ≫ₐ x.B.F.map g')
      ((Zoom.push f g).eval c.sys u) :=
  ⟨d.seq h.ok (hf.admits s), d.seq h.more (hg.admits s), by
    rw [gloss_seq i s _ b _ h.ok (hf.admits s), gloss_seq i s _ t _ h.more (hg.admits s),
      hf.gloss_eq, hg.gloss_eq, Zoom.post, h.observed]⟩

lemma back (h : Flash i a b t p m u)
    {k : Tab x W} {e : IsoA W X} {f} (hf : k.Pull a e.hom f) :
    Flash i k b t (x.B.F.map f ≫ₐ p) (x.B.F.map f ≫ₐ m) u :=
  ⟨d.seq (hf.admits s) h.ok, d.seq (hf.admits s) h.more, by
    rw [gloss_seq i s _ a _ (hf.admits s) h.ok, gloss_seq i s _ a _ (hf.admits s) h.more,
      hf.gloss_eq, Zoom.pre, h.observed]⟩

lemma step (h : Flash i a b t p m u)
    {Z'} {t' : Tab x Z'}
    {g : Mor Z Z'} {g'} (hg : t.Pull t' g g') :
    Flash i a b t' p (m ≫ₐ x.B.F.map g')
      ((Zoom.push (aid _) g).eval c.sys u) := by
  simpa using h.post s b.refl hg


abbrev left (W : K) : Zoom (bip Y Z) (bip (W ⊗ₒ Y) (W ⊗ₒ Z)) :=
  (Zoom.turn W).thru (.push (tBraid ..).inv (tBraid ..).inv)

lemma wl (k : Tab x W) (h : Flash i a b t p m u) :
    Flash i (k.pair a) (k.pair b) (k.pair t)
      (x.B.A.wl k.aux p) (x.B.A.wl k.aux m) ((left W).eval c.sys u) := by
  rw [left, Zoom.chain]
  exact (((h.wr s k).post s (k.braid b).inv (k.braid t).inv)).back s (k.braid a)

end Flash

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
