module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.CombinedSeeds
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Admissibility

/-! Generators and operations for the seed class. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open Nonstandard
open OAI.NumberTheory.Transcendence.Groups

variable [M : World]

section
local instance : Nonempty FI := ⟨.of Unit⟩

-- Compatible with Ix.sum, Ix.prod.
abbrev plusFI (n m : ★ FI) := ☆(FI.of (n.α ⊕ m.α))
abbrev prodFI (n m : ★ FI) := ☆(FI.of (n.α × m.α))
end

abbrev Sm (n : ★ FI) := ★(Smooth n.α)
abbrev Fl (n : ★ FI) := ★(SeedFamily n.α)

variable [Arith M] (S : Scale)

abbrev PhaseSection (n : ★ FI) := S.Visitor → Sm n

namespace PhaseSection

abbrev unit (n : ★ FI) : S.PhaseSection n :=
  fun _ => ☆(Smooth.unit n.α)

variable {S} {n m : ★ FI}

abbrev sum (x : S.PhaseSection n) (y : S.PhaseSection m) : S.PhaseSection (plusFI n m) :=
  fun v => ☆(Smooth.sum ⬡(x v) ⬡(y v))

abbrev tensor (x : S.PhaseSection n) (y : S.PhaseSection m) : S.PhaseSection (prodFI n m) :=
  fun v => ☆(Smooth.tensor ⬡(x v) ⬡(y v))

abbrev dual (x : S.PhaseSection n) : S.PhaseSection n :=
  fun v => ☆(Smooth.dual ⬡(x v))

end PhaseSection

structure Rooted {n} (f : Fl n) : Prop where
  «over» : S.Over ☆(f.E)
  ready : ∃ d : ★ ℕ, Standard d ∧ ☆(f.Ready d)
  pin (z : ★ ℂ) : ☆(f.Pin z) → z ∈ S.K

variable [Tangent.Current]

inductive SeedSection {n} (f : Fl n) (x : S.PhaseSection n) : Prop where
  | mk (a : ★(Arc f.B)) (pin : ∀ z : ★ ℂ, ☆(a.Pin z) → z ∈ S.K)
      (hit : ∀ v : S.Visitor,
        ☆(f.V.Hit a (⬡(v.p.aut)).toRingHom ⬡(v.phase.s) ⬡(v.phase.τ) ⬡(x v)))

inductive Powered : {n : ★ FI} → S.PhaseSection n → Prop
  | unit (n : ★ FI) (hn : Finite (★(n.α))) : Powered (PhaseSection.unit S n)
  | atom {n} {f : Fl n} {x y : S.PhaseSection n} :
      S.Rooted f → S.SeedSection f x → S.SeedSection f y → Powered (x.tensor y.dual)
  | sum {n m} {x : S.PhaseSection n} {y : S.PhaseSection m} :
      Powered x → Powered y → Powered (x.sum y)
  | tensor {n m} {x : S.PhaseSection n} {y : S.PhaseSection m} :
      Powered x → Powered y → Powered (x.tensor y)
  | dual {n} {x : S.PhaseSection n} : Powered x → Powered x.dual

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
