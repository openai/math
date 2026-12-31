module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Warp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.AF.SubVia

/-!
# Deterministic loom along an additive arithmetic functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

/-- A transport along an additive arithmetic functor with uniform rank
and degree scaling (allowing also rescaling all local windows). -/
structure Gear (P : PrimePlaces R) (Q : PrimePlaces S) extends AddMap R S where
  lens : Lens
  red (p : Nat.Primes) (a b : ℝ) :
    AI ((P.reduce p (lens.time a) (lens.time b)).seq c) (c.seq (Q.reduce p a b))
  mass : ℝ
  nonneg : 0 ≤ mass

@[implicit_reducible] def singleMix {r : ℝ} (hr : 0 ≤ r) : Mix Unit where
  support := ⊤
  mass := r
  has f x := x = r * f ()
  const _ := rfl
  add hx hy := by rw [hx,hy,mul_add]
  mul hx _ := by rw [hx,mul_assoc]
  le hx hy h := by rw [hx,hy]; exact mul_le_mul_of_nonneg_left (Filter.eventually_top.mp h ()) hr
  congr hx h := by rw [hx, Filter.eventually_top.mp h ()]

namespace Gear

variable (G : Gear P Q)

/-- Needed for transporting tapes. -/
structure Rigid : Prop where
  deg (X : R.C) : S.deg (G.c X) * G.lens.k = G.mass * R.deg X
  rank (X : R.G) : S.rank (G.g X) = G.mass * R.rank X
  neutral (A : R.Bundle) : A.Neutral → (G.bundle A).Neutral

variable {X : R.C} {Y : S.C}

/-- Needed only for glyphs. -/
def Slides : Prop :=
  ∀ (p) {a b c d} (X : R.C), a ≤ c → c ≤ b → b ≤ d →
    G.c.Carries ((G.red p a b).app X) ((G.red p c d).app X)
      ((P.place p).slide ..) ((Q.place p).slide ..)

def reduced (p a b) (i : IsoA (G.c X) Y) :
    IsoA (G.c (P.reduce p (G.lens.time a) (G.lens.time b) X)) (Q.reduce p a b Y) :=
  ((G.red p a b).app X).trans ((Q.reduce p a b).iso i)

/-- Single-input loom with isomorphisms as tickets. -/
@[implicit_reducible] def loom : Loom (fun _ : Unit => P) Q where
  lens := G.lens
  mix := singleMix G.nonneg
  ticket A A' := IsoA (G.c (A ()).obj) A'.obj
  send i j f := i.inv ≫ₐ G.c.map (f ()) ≫ₐ j.hom
  loc p a b i j f :=
    (G.reduced p a b i).inv ≫ₐ G.c.map (f ()) ≫ₐ (G.reduced p a b j).hom

@[implicit_reducible] def warp : Warp G.loom where
  cut {A A'} i r r' := G.g.subVia (G.cmp (A ()) A' i) (r ()) = r'
  win p a b i r := G.c.subVia (G.reduced p a b i) (r ())

lemma can (A) : G.loom.Can A := ⟨G.bundle (A ()),⟨IsoA.refl _⟩⟩

lemma vary : G.loom.Vary := by
  intro A A' i B' e
  refine ⟨IsoA.trans i e, ?_⟩
  change i.inv ≫ₐ G.c.map _ ≫ₐ _ = _
  simp

variable {A B A' B'} (i : G.loom.ticket A A') (j : G.loom.ticket B B')

lemma send (f : Arr A B) : G.c.Carries i j (f ()) (G.loom.send i j f) :=
  G.c.carries i j (f ())

lemma generic (f : Arr A B) :
    G.g.Carries (G.cmp (A ()) A' i) (G.cmp (B ()) B' j)
      ((A ()).map (B ()) (f ())) (A'.map B' (G.loom.send i j f)) :=
  (G.carries_iff ..).mp (G.send i j f)

lemma loc (p a b) (f : Loc (fun _ => P) G.loom.lens p a b A B) :
    G.c.Carries (G.reduced p a b i) (G.reduced p a b j)
      (f ()) (G.loom.loc p a b i j f) :=
  G.c.carries _ _ _

lemma send_eq (f : Arr A B) (f') (hf : G.c.Carries i j (f ()) f') :
    f' = G.loom.send i j f :=
  hf.eq

lemma loc_eq (p a b) (f : Loc (fun _ => P) G.loom.lens p a b A B) (f')
    (hf : G.c.Carries (G.reduced p a b i) (G.reduced p a b j) (f ()) f') :
    f' = G.loom.loc p a b i j f :=
  hf.eq

end Gear

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
