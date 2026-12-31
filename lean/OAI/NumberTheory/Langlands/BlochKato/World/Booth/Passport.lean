module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsAPI
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh
public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.World.Fires

/-!
# Descent from shadow-law booths with fires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)} [Fam.BasicAPI]

class Passport : Prop where
  descend {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h)
      [LMS.CompletionTheory.{0}] {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ}
      {ρ : ℕ → ℝ} (f : W.Fires h D ρ) (d : PosReal) :
    ((b.kit h).engine.repl d).Permit D ρ ∧ ((b.kit h).engine.repl d).AxisFresh

theorem Lit.descend [E.Valid] [Passport]
    {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h)
    [LMS.CompletionTheory.{0}] {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ}
    {ρ : ℕ → ℝ} (f : W.Fires h D ρ) (d : PosReal) :
    ((b.kit h).engine.repl d).Permit D ρ ∧ ((b.kit h).engine.repl d).AxisFresh :=
  Passport.descend l f d

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
