module

public import OAI.NumberTheory.Langlands.ArrowSys.Grading
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Interface with PP realization

Smithy for scene realization proofs. This file separates their
construction from PP APIs.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arrows

/-- Realization and lifting criteria.

* An arrow system with a normalized strict complete rank grading and
  bounds admits a realization as subobjects for an additive functor.
* A length scaling, lattice preserving interpretation preserving arrows
  between two such realizations extends to an exact functor.
-/
class Bridge : Prop where
  realize {C : Ac.{0}} {P : C → Type} [∀ X, CompleteLattice (P X)]
    [∀ X, Ranked (P X)] [∀ X, CutOK (P X)]
    (A : ArrowSys P) (hb : A.Bounds) (hg : A.Grading (fun _ => rk)) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (F : AF C D) (read : ∀ X, Sb (F X) ≃o P X),
      F.SubquotDense ∧
      (∀ {X Y} (f : Mor X Y) (u v), (F.map f).push u ≤ v ↔ A.arr (read X u) f (read Y v)) ∧
      (∀ X u, (len D).sb u = rk (read X u))
  lift {C D E : Ac.{0}} [Abel D] [Abel E] [Measured D] [Measured E]
    (F : AF C D) (G : AF C E) (dense : F.SubquotDense)
    (r : ℝ) (hr : 0 ≤ r) (f : ∀ X, Sb (F X) → Sb (G X))
    (bot : ∀ X, f X ⊥ = ⊥)
    (top : ∀ X, f X ⊤ = ⊤)
    (inf : ∀ X u v, f X (u ⊓ v) = f X u ⊓ f X v)
    (sup : ∀ X u v, f X (u ⊔ v) = f X u ⊔ f X v)
    (scale : ∀ X u, (len E).sb (f X u) = r * (len D).sb u)
    (test : ∀ {X Y} (g : Mor X Y) {u v}, (F.map g).push u ≤ v →
      (G.map g).push (f X u) ≤ f Y v) :
    ∃ (H : AF D E) (a : AI (F.seq H) G), H.Scales r ∧
      ∀ X u, (a.app X).hom.push (H.sub u) = f X u

end OAI.NumberTheory.Langlands.Arrows
