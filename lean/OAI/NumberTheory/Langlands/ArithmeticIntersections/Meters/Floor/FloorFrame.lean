module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorPure
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Flattening — joint decomposition through pure pieces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open scoped Ac SG

namespace Floor

variable {D : Type} [Finite D] {C : Ac.{0}} [Tensor C]
variable {L : LabelCat C (Shelf D)} (R : LabelCat C Floor)
variable {X Y Z W : L.cat}

structure Chip (R : LabelCat C Floor) (X : L.cat) where
  V : L.cat
  hv : L.Pure V
  i : Mor V X
  p : Mor X V
  j : Mor (mat R V) (mat R X)
  q : Mor (mat R X) (mat R V)
  match_i (x : L.Pure X) : gloss R hv x i = j
  match_p (x : L.Pure X) : gloss R x hv p = q

structure Board (R : LabelCat C Floor) (X : L.cat) where
  I : Type
  [fin : Fintype I]
  c : I → Chip R X
  sum : ∑ a, (c a).p ≫ₐ (c a).i = aid X
  sum' : ∑ a, (c a).q ≫ₐ (c a).j = aid _
  corner (a b) :
    gloss R (c a).hv (c b).hv ((c a).i ≫ₐ (c b).p) = (c a).j ≫ₐ (c b).q

attribute [instance] Board.fin

def Board.zero : Board R (0 : L.cat) where
  I := Empty
  c a := nomatch a
  sum := by simp [Mor.aid_zero]
  sum' := by simp; exact (Mor.aid_zero R.cat).symm
  corner a := nomatch a

variable {R}
namespace Board

open CategoryTheory.Langlands

def joined (h : ¬ L.Pure (bip X Y))
    (x : Board R X) (y : Board R Y) : x.I ⊕ y.I → Chip R (bip X Y)
 | .inl a => let k := x.c a; ⟨_,k.hv,k.i ≫ₐ bip.inl, bip.fst ≫ₐ k.p,
     k.j ≫ₐ (bip.inl (X := mat R X) (Y := mat R Y)), (bip.fst (X := mat R X) (Y := mat R Y)) ≫ₐ k.q,
     fun e => (h e).elim, fun e => (h e).elim⟩
 | .inr b => let k := y.c b; ⟨_,k.hv,k.i ≫ₐ bip.inr, bip.snd ≫ₐ k.p,
     k.j ≫ₐ (bip.inr (X := mat R X) (Y := mat R Y)), (bip.snd (X := mat R X) (Y := mat R Y)) ≫ₐ k.q,
     fun e => (h e).elim, fun e => (h e).elim⟩

lemma wing {T : Ac} {X Y : T} {I : Type} [Fintype I] {V : I → T}
    {i : ∀ a, Mor (V a) X} {p : ∀ a, Mor X (V a)}
    (h : ∑ a, p a ≫ₐ i a = aid X) (e : Mor X Y) (f : Mor Y X) :
    ∑ a, ((f ≫ₐ p a) ≫ₐ i a ≫ₐ e) = f ≫ₐ e := by
  nth_rw 2 [← Mor.aid_seq e]
  rw [← h, Mor.sum_seq, Mor.seq_sum]
  simp only [Mor.seq_assoc]

def both (h : ¬ L.Pure (bip X Y))
    (x : Board R X) (y : Board R Y) : Board R (bip X Y) where
  I := x.I ⊕ y.I
  c := joined h x y
  sum := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·)
      (wing x.sum (bip.inl (Y := Y)) bip.fst)
      (wing y.sum bip.inr bip.snd)).trans (bip.total _ _)
  sum' := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·)
      (wing x.sum' (bip.inl (X := mat R X) (Y := mat R Y)) bip.fst)
      (wing y.sum' bip.inr bip.snd)).trans (bip.total _ _)
  corner := by
    rintro (a|a) (b|b)
    · change gloss R (x.c a).hv (x.c b).hv (((x.c a).i ≫ₐ bip.inl (X := X) (Y := Y)) ≫ₐ
          bip.fst ≫ₐ (x.c b).p) = ((x.c a).j ≫ₐ
          bip.inl (X := mat R X) (Y := mat R Y)) ≫ₐ bip.fst ≫ₐ (x.c b).q
      simp [corner]
    · change gloss R (x.c a).hv (y.c b).hv (((x.c a).i ≫ₐ bip.inl (X := X) (Y := Y)) ≫ₐ
          bip.snd ≫ₐ (y.c b).p) = ((x.c a).j ≫ₐ
          bip.inl (X := mat R X) (Y := mat R Y)) ≫ₐ bip.snd ≫ₐ (y.c b).q
      simp
    · change gloss R (y.c a).hv (x.c b).hv (((y.c a).i ≫ₐ bip.inr (X := X) (Y := Y)) ≫ₐ
          bip.fst ≫ₐ (x.c b).p) = ((y.c a).j ≫ₐ
          bip.inr (X := mat R X) (Y := mat R Y)) ≫ₐ bip.fst ≫ₐ (x.c b).q
      simp
    · change gloss R (y.c a).hv (y.c b).hv (((y.c a).i ≫ₐ bip.inr (X := X) (Y := Y)) ≫ₐ
          bip.snd ≫ₐ (y.c b).p) = ((y.c a).j ≫ₐ
          bip.inr (X := mat R X) (Y := mat R Y)) ≫ₐ bip.snd ≫ₐ (y.c b).q
      simp [corner]

variable [L.Law] [R.Law]

@[instance_reducible] def one (R : LabelCat C Floor) [R.Law] (x : L.Pure X) :
    Board R X where
  I := Unit
  c _ := ⟨X,x,aid _,aid _,aid _,aid _,fun _ => gloss_id R x,fun _ => gloss_id R x⟩
  sum := by simp
  sum' := by simp
  corner := by simp [gloss_id]

def sumBoard (x : Board R X) (y : Board R Y) : Board R (bip X Y) := by
  classical
  exact if h : L.Pure (bip X Y) then one R h else both h x y

lemma wing₂ {T : Ac} [Tensor T] {X Y : T}
    {I J : Type} [Fintype I] [Fintype J] {V : I → T} {W : J → T}
    {i : ∀ a, Mor (V a) X} {p : ∀ a, Mor X (V a)}
    {j : ∀ b, Mor (W b) Y} {q : ∀ b, Mor Y (W b)}
    (h : ∑ a, p a ≫ₐ i a = aid X) (k : ∑ b, q b ≫ₐ j b = aid Y) :
    ∑ a : I × J, p a.1 ⊗ₐ q a.2 ≫ₐ i a.1 ⊗ₐ j a.2 = aid _ := by
  simp_rw [Fintype.sum_prod_type, ← tMap_seq, ← tMap_sum, ← sum_tMap, k, h, tMap_aid]

@[instance_reducible] def tensor (x : Board R X) (y : Board R Y) : Board R (X ⊗ₒ Y) where
  I := x.I × y.I
  c ab :=
    let v := x.c ab.1
    let w := y.c ab.2
    { V := _
      hv := v.hv.mul w.hv
      i := v.i ⊗ₐ w.i
      p := v.p ⊗ₐ w.p
      j := v.j ⊗ₐ w.j
      q := v.q ⊗ₐ w.q
      match_i z := (gloss_tensor R v.hv z.1 w.hv z.2 _ _).trans
        (congrArg₂ tMap (v.match_i z.1) (w.match_i z.2))
      match_p z := (gloss_tensor R z.1 v.hv z.2 w.hv _ _).trans
        (congrArg₂ tMap (v.match_p z.1) (w.match_p z.2)) }
  sum := wing₂ x.sum y.sum
  sum' := wing₂ x.sum' y.sum'
  corner a b := by
    dsimp
    rw [← tMap_seq, gloss_tensor R (x.c a.1).hv (x.c b.1).hv (y.c a.2).hv (y.c b.2).hv, corner, corner]
    exact tMap_seq ..

end Board

variable [L.Law]
open LabelCat

@[instance_reducible] def basis (R : LabelCat C Floor) [R.Law]
    (X : L.cat) : Board R X :=
  Expr.rec (motive := fun _ _ e => Board R (L := L) ⟨_, _, e⟩)
    (.zero R) (.one R L.pure_unit) (fun _ _ => .one R (L.pure_atom ..))
    (fun _ _ => Board.sumBoard) (fun _ _ => Board.tensor) (Obj.expr X)

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
