module
public import OAI.NumberTheory.EllipticRank.Gate.Voice
public import OAI.NumberTheory.RankCircuits.Flow.TestLemmas

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems
set_option synthInstance.maxSize 4096

private theorem reindex_ent {M : Type*} {α : M → Type} {K : Gems.Clock}
    {p : Db α K} (h : Db.Invariant p)
    {c d : Ctx α} (r : c.Reindex d) {A : Type} (f : d.Ω → A) :
    p.ent c (f ∘ r.b) = p.ent d f := by
  have w := h.reindex r none 0 (.exact 1 f)
  rw [OAI.NumberTheory.RankCircuits.Flow.Test.exact_pull] at w
  exact w

namespace Arrow.Lyric

variable {g : Grid} {S : Shape g}

abbrev Six (S : Shape g) := (Duo (Duo S)).prod (Duo (Duo (Duo S)))

abbrev braid : (Six S).Iso (Read S) where
  toFun z := Col.tuple z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2
  invFun f := ((f .x,f .y),((f .a,f .b),(f .c,f .d)))
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

/-- Lyric matrix on nested pairs rather than six columns. -/
def chord (L : Lyric S) := L.matrix.comp braid.toLinearMap

end Arrow.Lyric

namespace Gate.Script
open Arrow Arrow.Lyric
variable (t : Script) (r : Shard)

/-- Base price induced on primitive slots. -/
abbrev first (p : t.Price r) : Db (t.cat r).Sym t.clock :=
  p ∘ (t.cat r).offer.query

abbrev note (x : t.Mark) : Bundle (t.cat r) (t.Pair r) := .single (t.cat r) (.mark x)

abbrev chorus (x y a b c d : t.Mark) : Bundle (t.cat r) (Six (t.S r)) :=
  let n := t.note r
  ((n x).prod (n y)).prod (((n a).prod (n b)).prod ((n c).prod (n d)))

theorem full_note (p : t.Price r) (x : t.Mark) :
    (t.first r p).ent (t.note r x).ctx ((LinearMap.id (R := (t.g r).𝕜)).compLeft _) =
    (t.lyr r p).rate x := rfl

theorem face_note (p : t.Price r) (x : t.Mark)  (s : (t.Pair r).Hom (t.S r)) :
    (t.first r p).ent (t.note r x).ctx (s.compLeft _) = face (t.lyr r p) x s := rfl

private abbrev idx : ((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ Unit ⊕ Unit)) ≃ Col where
  toFun := let h i j := Sum.elim (fun _ => i) (fun _ => j)
           Sum.elim (h .x .y) (Sum.elim (h .a .b) (h .c .d))
  invFun := Col.tuple (.inl (.inl ())) (.inl (.inr ()))
    (.inr (.inl (.inl ()))) (.inr (.inl (.inr ())))
    (.inr (.inr (.inl ()))) (.inr (.inr (.inr ())))
  left_inv := by rintro ((_|_)|((_|_)|(_|_))) <;> rfl
  right_inv z := by cases z <;> rfl

private abbrev crew (x y a b c d : t.Mark) :
    ((t.cat r).offer.ctx (t.chorus r x y a b c d).ctx).Reindex
      ((t.read r).ctx (ctx (t.S r) (Col.tuple x y a b c d))) where
  a := idx
  b := Equiv.arrowCongr (.refl _) braid.toEquiv
  ha := by rintro ((_|_)|((_|_)|(_|_))) <;> rfl
  hb := by rintro ((_|_)|((_|_)|(_|_))) z <;> rfl

/-- Reindex chorus reading ENT to Lyric.ent. -/
theorem chorus_ent {p : t.Price r} (hp : Db.Invariant p) (L : Lyric (t.S r))
    (x y a b c d : t.Mark) :
    (t.first r p).ent (t.chorus r x y a b c d).ctx (L.chord.compLeft _) =
    L.ent (t.lyr r p) (Col.tuple x y a b c d) :=
  reindex_ent hp (crew t r x y a b c d) (L.matrix.compLeft _)

abbrev gong (s : t.stock.Scalar) : (Duo (t.Pair r)).Hom (t.Pair r) :=
  let f := t.slotMul r s
  let u := f.comp (fst (S:=t.S r))
  let v := f.comp (snd (S:=t.S r))
  snd (S:=t.Pair r) + (u.prod v).comp (fst (S:=t.Pair r))

private abbrev duoCast (x : t.Mark) :
    let c := Ctx.single (aln (t.S r) t.Mark) x
    let n := t.note r x
    ((t.cat r).offer.ctx (n.prod n).ctx).Reindex ((t.read r).ctx (c.prod c)) where
  a := .refl _
  b := {
    toFun z := (fun i => (z i).1,fun i => (z i).2)
    invFun y i := (y.1 i, y.2 i)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  ha i := by cases i <;> rfl
  hb i := by cases i <;> intros <;> rfl

theorem gong_ent {p : t.Price r} (hp : Db.Invariant p) (u : t.U) (s) :
    let n := t.note r (.mask (some u))
    (t.first r p).ent (n.prod n).ctx ((t.gong r s).compLeft _) =
    t.PlainSum r p u s :=
  reindex_ent hp (duoCast t r (.mask (some u)))
    (fun z i => z.2 i + (t.slotMul r s (z.1 i).1, t.slotMul r s (z.1 i).2))

end Gate.Script
end OAI.NumberTheory.EllipticRank
