module

public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.Port.Apart

/-!
# Packing wires via tails
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open scoped Ac

theorem pack {W : Ac.{0}} [Tensor W] {r : W → ℝ}
    (h : Transverse.Tails r) (A : ℕ → W) (hA : ∀ i, r (A i) = 1) :
    ∃ X, r X = 1 ∧ ∃ p : ∀ i, Port (A i) X, Pairwise fun i j => (p i).Apart (p j) := by
  obtain ⟨B, hB, e⟩ := h A hA
  let c (i) : Port (A i ⊗ₒ B (i+1)) (B i) := .ofIso (e i).some.symm
  let q : ∀ i, Port (B i) (B 0) := Nat.rec (.refl _) fun i f =>
    (Port.inr ..).trans ((c i).trans f)
  let p i := (Port.inl ..).trans ((c i).trans (q i))
  have chain {i j} (h : i ≤ j) : (q j).Through (q i) := by
    induction j, h using Nat.le_induction with
    | base => exact .refl _
    | succ j _ ih => exact (Port.Through.trans ⟨_, Port.trans_assoc ..⟩ ih)
  have lt {i j} (h : i < j) : (p i).Apart (p j) := by
    have h' : (p j).Through (q j) := ⟨_, Port.trans_assoc ..⟩
    exact ((Port.Apart.both ..).post _).right (h'.trans (chain h))
  exact ⟨_, hB _, p, fun _ _ h => h.lt_or_gt.elim lt (fun e => (lt e).symm)⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct
