module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiberProper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CD

/-!
Relative cohomological dimension for a ruler.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Land CategoryTheory

variable {p : Nat.Primes} {X Y : Land} {f : Y ⟶ X} {A : Box Y} {n : ℤ}

theorem R_le_isP (v : X.Inv p) (hf : IsP f)
    (hp : Primary p A) (ha : A.LE n) : (R f A).LE (n + 2) := by
  intro x
  obtain ⟨_,a,g,sq⟩ := hf.ft.pb x.asArrow
  have := (bc_isP v hf sq hp).isIso
  exact ((deg_bcMap sq.w A).le_iff₀ _).mpr
    (R_le_isP_ac (v.pull x.asArrow) (hf.bc sq) (hp.pull a) (ha.pull a)) (center x.color)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
