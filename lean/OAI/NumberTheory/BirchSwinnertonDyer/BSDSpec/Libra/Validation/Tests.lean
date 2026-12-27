module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Feather

/-!
# Tests on validated spans

Matching predicates specialized to their page expansions.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
open CategoryTheory BSDSpec Laurent Ports


namespace Validation

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes} {K : Sky L} {d : Dial} {s : Scene M S}
  {A : Chronicle (d.look K).rig s.W} {I : Inventory M S C D s.W.V}
  {V W : M.Entries S} {X Y : Span C.R}
  (u : Validation d s I V X) (w : Validation d s I W Y)
  (e : Thermo.Entry (d.look K) s A I)

/-- Match arch expansions up to depth k, in the dyadic tower.
Project to zone U and insert column j. (Source with sole column i.) -/
def arch (i : (M.systemOf V).ι) (j : (M.systemOf W).ι) (U : Zone (s.W.ref s.arch))
    (k : ℕ) (hx : X.N ≤ 2*k) (hy : Y.N ≤ 2*k)
    (f : (X.hi hx).Map (Y.hi hy)) : Prop :=
  ∀ m : ℕ,
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    Color e d.test (d.fits K) d.hi V W i j U k p m
      (u.hi.exp hx s.arch p m) (f.red p m ≫ w.hi.exp hy s.arch p m)

/-- Expand exactly as the row v in the tower at p. -/
def fin (p : Nat.Primes)
    (v : Matrix (M.systemOf W).ι (M.systemOf V).ι ℤ)
    (n : ℕ) (hx : X.N ≤ n) (hy : Y.N ≤ n)
    (β : Tower p (X.hi hx) (Y.hi hy)) : Prop :=
  Tinted e V W d.test (d.fits K) d.hi p
    (u.hi.exp hx s.arch p) (w.hi.exp hy s.arch p) v β

end Validation
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
