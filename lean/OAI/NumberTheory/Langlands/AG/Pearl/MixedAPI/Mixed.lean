module

public import OAI.NumberTheory.Langlands.AG.Pearl.Calibration
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Calibration on mixed smooth spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable [Orientation k]

variable (k)

class MixedAPI : Prop where
  gold {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} [PerfectLocal p X] {d e : ℕ} (m : SmoothModel p X d)
      {f : Y ⟶ X} (h : BSmooth f e) {s : Set Y.Pt} (hs : IsClosed s) :
    Gold s

end Pearl
end OAI.NumberTheory.Langlands.AG
