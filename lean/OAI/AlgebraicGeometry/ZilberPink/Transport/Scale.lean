module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Automorphisms
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays

/-!
Transport Scale: packet context and two sampling circles.
 Credits there and throughout (Nonstandard, etc.).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Nonstandard

variable [M : World] [Arith M]

structure Scale where
  I : ★ FI
  L : ★ (HodgeBounds.Leaf I.α)
  k : ★ ℝ
  α : ★ ℝ
  γ : ★ ℝ
  b₀ : ★ ℝ
  b₁ : ★ ℝ
  C : ★ ℝ
  K : Subfield (★ ℂ)

namespace Scale

variable (S : Scale)

abbrev Packet := ★((⬡(S.I)).α)
abbrev PacketPick (i : S.Packet) := ★(HodgeBounds.Pick (⬡(S.L)) i)

def Pick := Σ i : S.Packet, S.PacketPick i

abbrev δ := ☆((⬡(S.L)).δ)
abbrev D := ☆((⬡(S.L)).D)

def Over (E : ★(IntermediateField ℚ ℂ)) : Prop :=
  ☆(E ≤ (⬡(S.L)).D ∧
    ∀ i (p : HodgeBounds.Pick (⬡(S.L)) i), ∀ x : E, p.aut x = x)

abbrev rs (β : ★ ℝ) := sExp (-(S.k ^ β))
abbrev rw := sExp (-(S.C * S.k))

structure Phase (β : ★ ℝ) where
  s : ★ ℂ
  τ : ★ ℂ
  radius : cnorm s = S.rs β
  radius_q : cnorm ☆(MarkedSystems.Puiseux.q τ) = S.rw

structure Visitor where
  p : S.Pick
  β : ★ ℝ
  window : β ∈ Set.Icc S.b₀ S.b₁
  phase : S.Phase β

variable {S}

abbrev Phase.w {β} (x : S.Phase β) := ☆(MarkedSystems.Puiseux.q ⬡(x.τ))

abbrev Pick.aut (p : S.Pick) : ★(ℂ ≃+* ℂ) := ☆((⬡(p.2)).aut)

abbrev Pick.map (p : S.Pick) (x : ★ ℂ) := autApp p.aut x
abbrev Pick.σ [AutWorld M] (p : S.Pick) := asAut p.aut

end Scale
end OAI.AlgebraicGeometry.ZilberPink.Transport
