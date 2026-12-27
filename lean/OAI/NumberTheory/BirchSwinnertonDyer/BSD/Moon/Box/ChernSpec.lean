module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Zoom

/-!
# A first Chern class package
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

namespace Box
open CategoryTheory Land

/-- First Chern classes with their orientation property on rulers. -/
structure Chern (p : Nat.Primes) where
  map : ∀ {X : Land} (v : X.Inv p), X.Pic →+ (U p X ⟶ Tate v 1)
  deg : ∀ {X : Land} (v : X.Inv p) L, Deg 2 (map v L)
  natural : ∀ {X Y : Land} (v : X.Inv p) (f : Y ⟶ X) L,
    pb f (map v L) = map (v.pull f) (f.pic L)
  div : ∀ {X : Land} (v : X.Inv p) L (n : ℕ),
    (∃ t, map v L = p.val ^ n • t) → ∃ M, L = p.val ^ n • M
  orientation : ∀ {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    {X : Land} (v : (spec k).Inv p) {f : X ⟶ spec k} {x : X ⟶ ruler},
    IsRuler f x → Function.Bijective
      (fun q : (constant (spec k) ℤ ⟶ U p _) × (constant (spec k) ℤ ⟶ Tate v 1) =>
        (pb f q.1 ≫ map (v.pull f) (x.pic ruler.horizon)) + pb f q.2)

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
