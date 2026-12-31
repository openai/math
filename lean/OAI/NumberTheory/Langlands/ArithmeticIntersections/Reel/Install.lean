module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Archive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Stretch
public import OAI.NumberTheory.Langlands.PrimeAct

/-!
# Installing the literal archive

Build a valid archive using prime incarnations. Requires a rank agreement
hypothesis on ordinary coordinates (see ordinary coordinate results).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open OC Arith

variable {B : Base} {s : OC.Scale} {d : Realization s B} [SlopeTensor B.R]

section

variable {p : Nat.Primes} [(B.prime p).Central]

/-- Install literal diagrams with ordinary coordinates. -/
def install (I : PrimeAct d p) : ReelCase p (B.prime p) where
  shelf a :=
    { obj X := d.atom (X.space s a)
      map {X Y} M := I.map (.leaf (X.space s a)) (.leaf (Y.space s a)) (M.stretch s a) }


theorem valid_install {T : PlaceTower} {I : PrimeAct d p} (w : I.Law T)
    (h : ∀ X, (d.atom X).rank = X.rank) :
    (install I).Valid where
  neutral _ _ := (d.good ⊥).neutral _
  law :=
    { law := by
        intro a
        constructor
        · intro X
          dsimp only [install]
          rw [Ink.stretch_id]
          exact w.inc.id (.leaf (X.space s a))
        · intro X Y M N hm hn
          dsimp only [install]
          rw [Ink.stretch_add]
          exact w.inc.add (A := .leaf _) (B := .leaf _) (hm.stretch s a) (hn.stretch s a)
        · intro X Y Z M N hm hn
          dsimp only [install]
          rw [Ink.stretch_seq]
          exact w.inc.seq (A := .leaf _) (B := .leaf _) (D := .leaf _)
            (hm.stretch s a) (hn.stretch s a)
        · intro X Y M N hm e
          exact w.inc.congr (A := .leaf _) (B := .leaf _) (hm.stretch s a)
            (Ink.stretch_congr s a e)
      rank_eq a X := (h _).trans (X.rank_space s a)
      cost_bound := by
        intro a X Y M c sm b
        exact w.bound (.leaf _) (.leaf _) _ (sm.stretch s a) _ (b.stretch s a) }

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
