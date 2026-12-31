module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Offer

/-!
# Four templates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

inductive Move (R A : Type)
| plus (side : Side) (core : Bool) (a : R) (c h : A)
| square (core : Bool) (h l z r : R) (c : A)
| bridge (uc vc : Bool) (u : R) (c : A) (v r : R) (b : A)
| subsidy (u : R) (c : A) (v : R)

def Side.pitch : Side → ℝ → ℝ
| .low => Neg.neg
| .high => id

namespace Move

variable {P R A : Type} {i : Input P} (g : Layout i R A) (p : P)

def side : Move R A → Side
| .plus e .. => e
| _ => .low

def Available : Move R A → ℝ → Prop
| .plus _ m a .., x => g.Req a m x
| .square m h l z r _, x =>
    g.Req h m (g.q p - x) ∧ g.Req l true x ∧ g.Req z true (x + g.q p) ∧ g.Req r true x
| .bridge uc vc u _ v r _, x =>
    g.Req u uc x ∧ g.Req v vc (x + 2 * g.q p) ∧ g.Req r true (x + g.q p)
| .subsidy u _ v, x =>
    g.Req u true x ∧ g.Req v true (x + g.q p)

def Funded (req : Demand) (D : ℝ) : Move R A → Prop
| .plus e m a c h =>
    0 < i.w ∧ (g.band a).side = e ∧ (g.axis c).side = e ∧ (g.axis h).side = e.swap ∧
    ∀ x t, g.Valid a m x t → ∃ s y M N b,
      PlusAt req D (Real.exp (-(i.w * (x * g.s.X)))) (g.s.S x)
        t ((g.axis c).temp p) ((g.axis h).temp p) s y M N b
| .square m h l z r c =>
    i.w = 0 ∧ (g.band h).side = .high ∧ (g.band l).side = .low ∧
    (g.band z).side = .low ∧ (g.band r).side = .low ∧ r ≠ l ∧
    ∃ surcharge, ∀ x H L Z R₀,
      g.Valid h m (g.q p - x) H → g.Valid l true x L → g.Valid z true (x + g.q p) Z →
      g.Valid r true x R₀ →
        R₀.τ = ((g.axis c).temp p).τ ∧
        ∃ s y b, SquareAt req D surcharge (i.d p) (g.s.S (g.q p - x)) (g.s.S x) (g.s.S (x + g.q p))
          H L Z R₀ ((g.axis c).temp p) s y b

| .bridge uc vc u c v r b =>
    i.w = 0 ∧ (g.band u).side = .low ∧ (g.band v).side = .low ∧
    (g.band r).side = .low ∧ b ≠ c ∧ 0 ≤ req.charge ∧
    ∃ η > 0, ∃ β > 0, i.projects p η β ∧
    ∀ x U V R₀, g.Valid u uc x U → g.Valid v vc (x + 2 * g.q p) V →
      g.Valid r true (x + g.q p) R₀ →
        R₀.τ = ((g.axis b).temp p).τ ∧
        ∃ s y M f k j ε,
          BridgeAt req D η β (g.s.S x) (g.s.S (x + g.q p)) (g.s.S (x + 2 * g.q p))
            U ((g.axis c).temp p) V R₀ ((g.axis b).temp p) s y M f k j ε
| .subsidy u c v =>
    i.w = 0 ∧ (g.band u).side = .low ∧ (g.band v).side = .low ∧ 0 ≤ req.charge ∧
    ∀ x U V, g.Valid u true x U → g.Valid v true (x + g.q p) V →
      ∃ s M b, SubsidyAt req D (g.s.S x) (g.s.S (x + g.q p))
        U ((g.axis c).temp p) V s M b

end Move

end OAI.NumberTheory.Langlands.BlochKato.Test
