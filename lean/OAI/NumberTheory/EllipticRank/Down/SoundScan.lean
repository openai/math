module
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.EllipticRank.Down.Fluency

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Rolling
open NSA
set_option synthInstance.maxSize 4096

variable {z : Plates true} [Rooted z] (r : Rolling z)

/-- The ambient joint rank dominates the aggregate over a split
into three. -/
def SoundScan :=
  ∀ b : Span z, ∃ c d : Span z,
    z.unit = b.amount + c.amount + d.amount ∧
    ∀ (s : Slot), z.Live s → b.sheets.Live s →
     ∀ (p : HPrime), z.Has p →
      ∀ (I : NSA.Obj.{0}) [h : z.G.Small I]
        (t : I → Slot) (A : I → z.localMat p),
        Legal t → Legal A → (∀ i, t i ≤ s) →
        (∀ i, z.Flies s p .canon .canon (A i)) →
        (∀ e : Span z, ∀ i, (r.trial e).Flies s p .canon .canon (A i)) →
        let v (e : Span z) : z.G.R :=
          @Plates.fluency _ (r.trial e).toPlates s p I h t A
        v b + v c + v d ≤ z.fluency s p t A

end OAI.NumberTheory.RankCircuits.Square.Rolling
