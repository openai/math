module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Assembly

/-!
# A weak Lefschetz theorem

Weak Lefschetz lets us bound weights outside the middle degree by induction on dimension. ℓ (`p`) invertible.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory AlgebraicGeometry

variable {p : Nat.Primes} {k : Type} [Field k] {X : Land} {d : ℕ}

/-- On an affine with chart of dimension d, compact cohomology with
a lisse adic sheaf vanishes below d. -/
theorem k_ge [Countable k] (v : (spec k).Inv p) {f : X ⟶ spec k} (hf : Chart d f)
    (aff : IsAffine X.scm)
    {A : Box X} (ha : Adic p A) (hl : Lisse A) (hs : A.Single 0) :
    (K! f A).GE d := by
  exact Wlt.low v hf aff ha hl hs

/-- **Weak Lefschetz.** After finite extension, there exists a hyperplane
section Y (with a linear form normalized at a prescribed coordinate)
and a twisted map on compact cohomology with third term concentrated in degree d. -/
theorem wlt [Finite k] (v : (spec k).Inv p) {f : X ⟶ spec k}
    {I : Type} [Fintype I] (i : I) {s : I → X.Sec}
    (hf : Frame f s) (aff : IsAffine X.scm)
    {A : Box X} (ha : Adic p A) (hl : Lisse A) (hs : A.Single 0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (r : spec L ⟶ spec k)
      (Y : Land) (g : Y ⟶ spec L) (j : Y ⟶ X) (a : I → L) (b : L),
      a i = 1 ∧ j ≫ f = g ≫ r ∧ IsAffine Y.scm ∧
      Frame g (fun k : {k // k ≠ i} => j.res (s k)) ∧
      (∀ (S : Land) (t : S ⟶ spec L), Set.BijOn (· ≫ j)
        {y | y ≫ g = t}
        {x | x ≫ f = t ≫ r ∧ t.resSpec b + ∑ k, t.resSpec (a k) * x.res (s k) = 0}) ∧
      ∃ (V : Box (spec L))
        (u : twist (v.pull r) (-1) (K! g (pull j A)) ⟶ pull r (K! f A))
        (w : _ ⟶ V) (z : V ⟶ _),
        Adic p V ∧ V.Single (Fintype.card I) ∧
        Deg 2 u ∧ Deg 0 w ∧ Deg (-1) z ∧ LES u w z := by
  exact Wlt.wlt_main i v hf aff ha hl hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
