module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Muntz.Move

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {p : Ctrl u Seam} {η : ℝ}

theorem CompactBV.switch_pair (hp : CompactBV p) (hη : 0 < η) :
    ∃ t : SwitchPair (Ctrl u Seam), t.Fits p ∧
      (∀ b, SingleRate u (t.plus b) ∧ SingleRate u (t.minus b)) ∧
      (∀ i, mass t.total i ≤ η) ∧ Lin u (mass (P2.rev t.total) : Ctrl u ℝ) := by
  exact Muntz.switch_impl (p := p) hp hη

theorem CompactBV.allowance (hp : CompactBV p) (hη : 0 < η) :
    ∃ a b : Ctrl u ℝ, Allowance p a b ∧ (∀ i, a i ≤ η) ∧ Lin u b := by
  obtain ⟨t, ht, _, ha, hb⟩ := CompactBV.switch_pair (p := p) hp hη
  exact ⟨_, _, ⟨t, ht, rfl, rfl⟩, ha, hb⟩

/-- Single effective representative on an arbitrarily far right ray. -/
theorem CompactBV.right (hp : CompactBV p) (hη : 0 < η) (B : ℝ) :
    ∃ q : Ctrl u Seam, (∀ i, 0 ≤ q i ∧ NoColor (q i) ∧ q i - p i ∈ nulls Seam ∧
      (∀ z, q i z ≠ 0 → B < z.t) ∧ (q i).mu ≤ η) ∧ Lin u (fun i => (q i).nu) := by
  exact Muntz.right_impl (p := p) hp hη B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
