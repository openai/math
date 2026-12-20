module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open CategoryTheory AG AG.Space Function

/--
Descent of sections and invertibility of the deck matrix.

* `injective`, `invariant` apply also to isogenies with a composite-inverse
  (no `additive` hypothesis needed).
* `matrix`: given lines of distinct Pic class and isomorphisms of their
  pullbacks by [n] with one common line, evaluating these isomorphisms
  over a fiber of [n] gives independent columns; here stated as
  invertibility when the matrix is square.
-/
structure DeckFacts {F : Type} [Field F] (X : Space F) [X.Group] (r : ℕ) : Prop where
  injective {n : ℤ} (hn : (n:F) ≠ 0) {f g : X ⟶ X} (h : g ≫ f = n • 𝟙 X) (L : Line X) :
    Injective (L.Γpull f)
  invariant {n : ℤ} (hn : (n:F) ≠ 0) {f g : X ⟶ X} (h : g ≫ f = n • 𝟙 X)
    (h' : f ≫ g = n • 𝟙 X) {L : Line X} {s : X.Fn} (hs : s ∈ (L.pull f).sects)
    (hinv : ∀ x y : X (.of F F), f x = f y → s x = s y) :
    ∃ t ∈ L.sects, f.comap t = s
  matrix {n : ℤ} (hn : (n:F) ≠ 0)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hI : (Fintype.card I : ℤ) = (n^2)^r) (hJ : (Fintype.card J : ℤ) = (n^2)^r)
    (H : Line X) (L : I → Line X) (hL : Injective (fun i => (L i).pic))
    (u : I → X.Fn) (hu : ∀ i, u i ∈ (H - (L i).pull (n • 𝟙 X)).sects) (hu' : ∀ i, IsUnit (u i))
    (y : X (.of F F)) (z : J → X (.of F F)) (hi : Injective z) (hz : ∀ j, n • z j = y) :
    let A : Matrix J I F := Matrix.of (fun j i => u i (z j))
    ∃ B : Matrix I J F, B * A = 1 ∧ A * B = 1

class UnaryDeck : Prop where
  pi {ι : Type} [Finite ι] (E : ι → Curve) (F : Type) [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] :
    DeckFacts (Space.pi fun i => (E i).X F) (Nat.card ι)
  curve (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    DeckFacts (E.X F) 1

end OAI.NumberTheory.BSD.RADCOM
