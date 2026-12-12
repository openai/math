module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Limited
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-! Scale admissibility. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open Nonstandard

variable [M : World] [Arith M] (S : Scale)

abbrev X := S.δ * S.k ^ S.α

/-- Scale hypotheses. A sufficiently large absolute lower bound on
C will be given separately as needed. -/
structure Good : Prop where
  k : Huge S.k
  C : Limited S.C
  C_one : 1 ≤ S.C
  α : Limited S.α
  γ : Limited S.γ
  b₀ : Limited S.b₀
  b₁ : Limited S.b₁
  α_pos : 0 < st S.α
  αγ : st S.α < st S.γ
  γb : st S.γ < st S.b₀
  gap : (1 + st S.α) / 2 < st S.b₀
  floor : 7/10 < st S.b₀
  interval : st S.b₀ < st S.b₁
  upper : st S.b₁ < 1
  packet : Nonempty S.Packet
  finite : Finite S.Packet
  log : 1 + sLog S.k ≤ S.X
  i : cI ∈ S.K
  fix (p : S.Pick) : p.map cI = cI
  mem {x} : x ∈ S.K → fieldHas S.D x
  height {x} : x ∈ S.K → ☆(OAI.NumberTheory.Transcendence.Arith.height x) ≤ S.X
  bound {x} : x ∈ S.K → ∀ p : S.Pick, cnorm (p.map x) ≤ sExp (S.k ^ S.γ)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
