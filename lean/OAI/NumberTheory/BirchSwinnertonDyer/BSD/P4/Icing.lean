module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Frosting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.ImprintInk

/-!
# Making arch band operations

Unrestricted durations with same raw profile on singleton layouts give
a strict band morphism, by naturality. Reflection along steps and
impressions imply coherence between layouts and global formulas.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Ribbon _root_.CategoryTheory CategoryTheory

namespace Wide.Band

lemma strict_of_long {C : Type*} [Category* C] [Preadditive C]
    {X Y : Band C} (f : ∀ k l, X.B k l ⟶ Y.B k l)
    (h : ∀ {k l i j} (a : i ≤ k) (b : j ≤ l),
      j - i ≤ l - k → X.tr a b ≫ f i j = f k l ≫ Y.tr a b) :
    ∃ m : X ⟶ Y, ∃ s : m.Fits 1, ∀ k l, m.app (s.refl k) (s.refl l) = f k l := by
  have e {k l i j} (a : i ≤ k) (b : j ≤ l) : X.tr a b ≫ f i j = f k l ≫ Y.tr a b := by
    have r : l ≤ l + k - i := by linarith
    have := X.epi_tr k r
    rw [← cancel_epi (X.tr (le_refl k) r), ← Category.assoc,
      ← Category.assoc (X.tr ..), X.tr_tr, h _ _ (by linarith), h _ _ (by linarith),
      Category.assoc, Y.tr_tr]
  exact ⟨_,Rep.strict_fits f e,Rep.strict_app f e⟩

private lemma strict_ctrl {C : Type*} [Category* C] [Preadditive C]
    {X Y : Band C} {I : Type} [Subsingleton I] {u : I → ℝ}
    (a : I) (f : ∀ k l : P2.Ctrl u ℝ, X.B (k a) (l a) ⟶ Y.B (k a) (l a))
    (h : ∀ {k l i j : P2.Ctrl u ℝ} (p : i ≤ k) (q : j ≤ l),
      j - i ≤ l - k → X.tr (p a) (q a) ≫ f i j = f k l ≫ Y.tr (p a) (q a)) :
    ∃ m : X ⟶ Y, ∃ s : m.Fits 1,
      ∀ k l, m.app (s.refl _) (s.refl _) = f k l := by
  have c (k : P2.Ctrl u ℝ) : ∃ x, k = P2.Ctrl.const u x :=
    ⟨k a, P2.Ctrl.ext <| funext fun j => by rw [Subsingleton.elim j a]; rfl⟩
  obtain ⟨m,s,t⟩ := strict_of_long (X := X) (Y := Y)
    (fun k l => f (P2.Ctrl.const u k) (P2.Ctrl.const u l))
    (fun {k l i j} p q le => @h (P2.Ctrl.const u k) (P2.Ctrl.const u l)
      (P2.Ctrl.const u i) (P2.Ctrl.const u j) (fun _ => p) (fun _ => q) (fun _ => le))
  refine ⟨m,s,fun k l => ?_⟩
  obtain ⟨_,rfl⟩ := c k
  obtain ⟨_,rfl⟩ := c l
  exact t _ _

end Wide.Band

variable {C : Context}

namespace WX.Pose.Lays
open Ribbon

variable {W : WX C} [Nonempty W.α]
variable {X : Ribbon} {x y : Wrd Unit} {p : W.Pose}
variable {tx : p.Lays (fun _ => X.tag x)}
variable {ty : p.Lays (fun _ => X.tag y)}
variable {φ : Signal (X.tag x) (X.tag y)}

@[expose] def Cake (tx : p.Lays (fun _ => X.tag x)) (ty : p.Lays (fun _ => X.tag y))
    (f : W.Depth → p.FaceOp (fun _ => x) (fun _ => y))
    (m : Pen C (X.tag x) (X.tag y)) : Prop :=
  ∀ k l i, tx.Slice ty k l (f (l-k)) i m

variable {f : W.Depth → p.FaceOp (fun _ => x) (fun _ => y)}
variable (hf : ∀ t, tx.Frosting ty (fun _ => φ) t (f t))
variable {m n : Pen C (X.tag x) (X.tag y)}

lemma Cake.fits (h : tx.Cake ty f m) : m.Fits 1 :=
  (h 0 0 Classical.ofNonempty).fits

lemma Cake.unique (h : tx.Cake ty f m) (j : tx.Cake ty f n) : m = n := by
  obtain ⟨i⟩ : Nonempty W.α := inferInstance
  exact Wide.Band.Hom.ext_strict h.fits j.fits fun k l =>
    (h (P2.Ctrl.const W.b.u k) (P2.Ctrl.const W.b.u l) i).send.symm.trans (j _ _ i).send

include hf

lemma Cake.column {Z} {r : W.Pose} (z : r.Lays (fun _ => Z))
    (le : X.star ≤ Z.star) (h : tx.Cake ty f m) :
    tx.Column ty z m φ :=
  column_pin le f (fun t => (hf t).has) (fun t => (hf t).works.single) (fun t => (hf t).mat)
    (fun _ k l ha => Slice.onR ha (h k l))

lemma exists_cake [Subsingleton W.α] : ∃ m, tx.Cake ty f m := by
  obtain ⟨i⟩ : Nonempty W.α := inferInstance
  obtain ⟨m,s,a⟩ := Wide.Band.strict_ctrl
    (X := (X.tag x).arch C) (Y := (X.tag y).arch C) (u := W.b.u) i
    (fun k l => tx.cakeSend ty k l i (f (l-k)))
    (fun hk hl le => (hf _).cake_square (hf _) hk hl le i)
  refine ⟨m,fun k l j => ?_⟩
  rw [Subsingleton.elim j i]
  exact ⟨s, (a k l).symm⟩

end WX.Pose.Lays

namespace Ribbon
open WX WX.Pose.Lays

variable {X : Ribbon} {x y : Wrd Unit}

/-- A profile realizable by arch gate operations at every duration
on every singleton layout. -/
@[expose] def Baked (C : Context) (X : Ribbon) (x y : Wrd Unit)
    (φ : Signal (X.tag x) (X.tag y)) : Prop :=
  ∀ {W : WX C} [Nonempty W.α] [Subsingleton W.α] {p : W.Pose}
    (tx : p.Lays (fun _ => X.tag x)) (ty : p.Lays (fun _ => X.tag y))
    (t), ∃ f, tx.Frosting ty (fun _ => φ) t f

namespace Baked
variable {φ : Signal (X.tag x) (X.tag y)}
variable (h : Baked C X x y φ)
include h

lemma recipe {W : WX C} [Nonempty W.α] [Subsingleton W.α] {p : W.Pose}
    {tx : p.Lays (fun _ => X.tag x)} {ty : p.Lays (fun _ => X.tag y)}
    {f : W.Depth → p.FaceOp (fun _ => x) (fun _ => y)}
    (hf : ∀ t, tx.Frosting ty (fun _ => φ) t (f t)) :
    let m := bsend C (X.tag x) (X.tag y) φ
    tx.Cake ty f m ∧ BWrites m φ := by
  obtain ⟨i⟩ : Nonempty W.α := inferInstance
  have : ∃ m, tx.Cake ty f m ∧ Imprint m φ := by
    refine Imprint.promote (fun m => m) _ (W := W) i
      (tx.valid i) (ty.valid i) le_rfl φ Cake.unique ?_
    intro V _ _ j e _ _ v w a b
    cases v.same_canon w a b (fun _ => rfl)
    choose g hg using h v w
    obtain ⟨m,c⟩ := exists_cake hg
    refine ⟨m, ?_, fun {_ _} z le => c.column hg z le⟩
    intro k l i'
    rw [Subsingleton.elim i' i]
    exact (hf _).reflect e (hg _) (c _ _ j)
  obtain ⟨m,c,t⟩ := this
  exact (imprint_iff.mp t).eq_send ▸ And.intro c (imprint_iff.mp t)

lemma claim (hx : X.Valid C) :
    let m := bsend C (X.tag x) (X.tag y) φ
    BWrites m φ ∧ m.Fits 1 := by
  apply hx.in_one
  intro W _ _ _ z
  have l := Log.Budget.light_finite W.b
  choose f hf using h (z.tag (.const _ x) (.inl l)) (z.tag (.const _ y) (.inl l))
  exact ⟨(h.recipe hf).2, (h.recipe hf).1.fits⟩

lemma writes (hx : X.Valid C) :
    BWrites (bsend C (X.tag x) (X.tag y) φ) φ :=
  (h.claim hx).1

lemma fits (hx : X.Valid C) :
    (bsend C (X.tag x) (X.tag y) φ).Fits 1 :=
  (h.claim hx).2

end Baked
end Ribbon

namespace WX.Pose.Lays
open Ribbon

variable {W : WX C} {X : W.α → Ribbon} {x y : W.α → Wrd Unit}
variable {p : W.Pose} {tx : p.Lays (fun i => (X i).tag (x i))}
variable {ty : p.Lays (fun i => (X i).tag (y i))}
variable {φ : ∀ i, Signal ((X i).tag (x i)) ((X i).tag (y i))}
variable (b : ∀ i, Baked C (X i) (x i) (y i) (φ i))
variable {k l : W.Depth} {f : p.FaceOp x y}

include b

lemma Frosting.slice (h : tx.Frosting ty φ (l-k) f) (i) :
    tx.Slice ty k l f i (bsend C _ _ (φ i)) := by
  let e := W.spotStep i
  have : Nonempty (W.spot i).α := ⟨()⟩
  have : Subsingleton (W.spot i).α := inferInstanceAs (Subsingleton Unit)
  choose g hg using b i (tx.step e) (ty.step e)
  exact h.reflect (e.extendsAt ()) (hg _) (Baked.recipe (b i) hg |>.1 _ _ ())

lemma Frosting.onR (h : tx.Frosting ty φ (l-k) f) {a} (ha : W.north.get a = -k) :
    tx.OnR ty W.north l l ha ha (fun i => bsend C _ _ (φ i))
      (tx.frostR ty W.north a (l-k) f) :=
  Slice.onR ha (h.slice b)

end WX.Pose.Lays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
