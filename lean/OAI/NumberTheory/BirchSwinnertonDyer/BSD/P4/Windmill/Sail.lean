module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Vary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Voyage

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory
open P5.Delta P3.Paired Canister Filling Soundings _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Variation with crystalline price on actual shallow slots. -/
public theorem sail (s : Setting) (flow : s.Y.obj.Flow)
    (m : ∀ i, ((s.B.pair s.Y).R i).Mobile s.p)
    {h : ℕ} (height : ∀ i, ((m i).slot 0).height = h)
    (r : Radius s.p) (j : ℕ)
    (shift : Shift (s.B.pair s.Y) (r.high 0) (r.high (0+j)))
    (u : ℤ → ℝ) (hu : Poly degree u) :
    ∃ S : ℤ → ℝ, u ≤ S ∧ Poly degree S ∧
      (∀ i k, |k-i| ≤ 2 → S k ≤ 2 * S i) ∧
      ∀ c : Crown r j (Raft.slot (X := s.B.pair s.Y) ⟨m,0⟩) S,
        Nonempty (Vary s.p (std c.V.R)
          (c.V.blocks.d _) ((std c.V.R).total c.ref)
          (-((s.Y.obj.crys s.p).valuation * Real.log s.p))) := by
  exact destination s flow m height r j shift u hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill
