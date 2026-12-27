module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Race
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Credit

/-! ## Geometry certificate theorem -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round

open P2 SharedCat Primary

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- With a suitable round and layout inputs, one has a geometric game
certificate. `Accept` must include (the standardized scores for) the
initial small witnesses. -/
theorem certificate
    {r : Round ι}
    {I : Ink ι} {g : Layout I X} {s : Showcase I}
    (hr : r.Ok) (hk : r.slack ≤ 1)
    (hg : g.Good r.W) (ht : r.tint = I.frac s.star)
    (qty : ∀ i, Showcase.qty ι r.N ≤ (s.low i).card)
    (inj : ∀ {c}, c ∈ s.star → ∀ i,
      Set.InjOn (fun l ↦ l c) (s.low i : Set (I.Paint i)))
    (diff : ∀ {c}, c ∈ s.star → ∀ i, ∀ l ∈ s.low i, s.high i c ≠ l c)
    {Accept : Stage r → Score X → Prop}
    (hA : ∀ (t : Stage r) (e : r.Band) (b j) (a : Blob I),
      s.Low a →
      a.B.x = r.nominal e + (r.center b j - 1/2) * t.ℓ →
      a.B.len = t.ℓ →
      a.B.h = t.h →
      a.k = (fun i : ι => (t.v i)⁻¹) →
      Accept t ((g.simplex a).scale t.σ⁻¹)) :
    r.Certificate Accept := by
  exact certificateImpl hr hk hg ht qty inj diff hA

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round
