module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ChernSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Orientation

/-!
# First Chern class
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

namespace Box
open CategoryTheory Land

theorem exists_chern (p : Nat.Primes) : Nonempty (Chern p) := by
  exact Kummer.exists_chern_impl p

opaque chernPkg (p : Nat.Primes) : Chern p :=
  Classical.choice (exists_chern p)

variable {p : Nat.Primes} {X Y : Land}

/-- First Chern class of a line bundle; the value is a morphism from
`U` to the Tate twist, of degree two. -/
def cOne (v : X.Inv p) : X.Pic →+ (U p X ⟶ Tate v 1) :=
  (chernPkg p).map v

theorem deg_cOne (v : X.Inv p) (L) : Deg 2 (cOne v L) :=
  (chernPkg p).deg v L

theorem pb_cOne (v : X.Inv p) (f : Y ⟶ X) (L) :
    pb f (cOne v L) = cOne (v.pull f) (f.pic L) :=
  (chernPkg p).natural v f L

theorem cOne_div (v : X.Inv p) (L) (n : ℕ) (h : ∃ t, cOne v L = p.val ^ n • t) :
    ∃ M, L = p.val ^ n • M :=
  (chernPkg p).div v L n h


/-- Cohomology of a projective line over an algebraically closed field,
with coefficients in the Tate twist, has the expected basis. -/
theorem cOne_ruler {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    (v : (spec k).Inv p) {f : X ⟶ spec k} {x : X ⟶ ruler}
    (h : IsRuler f x) :
    Function.Bijective
      (fun q : (constant (spec k) ℤ ⟶ U p _) × (constant (spec k) ℤ ⟶ Tate v 1) =>
        (pb f q.1 ≫ cOne (v.pull f) (x.pic ruler.horizon)) + pb f q.2) :=
  (chernPkg p).orientation v h

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
