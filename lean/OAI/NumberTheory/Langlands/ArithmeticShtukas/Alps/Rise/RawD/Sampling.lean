module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Routes

/-!
# Sample frame in D
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {x : Rise l y (Σ _ : I, J)} {r : x.Forms t} {f : Face}

namespace Rise

abbrev RawD.sleigh (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (V : UFrame J)
    (f : Face) (H : (Σ _ : I, J) → ℝ) (α : x.Reads) :
    Sleigh U (x.engine s r) (rowIn J) Idle f where
  flat := rd.platform v (U.bindConst V) f H α
  seat i := RawD.platform (x := x.pre (rowIn J i)) (s := s)
    (r := x.form r (rowIn J i)) (fun j => rd ⟨i,j⟩) v V f (H ∘ rowIn J i) (α.pre (rowIn J i))

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
