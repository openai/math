module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.OCRealization
import OAI.NumberTheory.Langlands.OC.RealizationRank
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Prescribing the rank in the scalar matrix seed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich

open CategoryTheory.Langlands

open Arith ScalarSeed

/-- We can prescribe the absolute rank of P in `ScalarSeed.Supports`.
In particular on separating arithmetics in `mixed:seed-prop`.
Thus each score rank (and total rank) is prescribed too by `Good.law`. -/
theorem prescribe {B : Base} [NeutralTensor B.R] (ord : B.Ordinary)
    {D m : ℕ} (supports : Supports B.R.N D m)
    {I : Type} [Finite I] (card : Nat.card I = D)
    {Γ : Type} [Fintype Γ] {c : Γ → ℕ} (hc : Sparse c)
    (w : Γ → Matrix I I ℚ) {r : ℝ} (hr : 0 < r) :
    ∃ (P : B.R.N) (F : NFlag m (Sb (copies I P))),
      len _ P = r ∧ Good c w F := by
  obtain ⟨P,F,h⟩ := supports _ card _ _ hc w
  have pos := div_pos hr h.pos
  obtain ⟨_,⟨z⟩⟩ := ord
  obtain ⟨_,hn,e⟩ := (z.good ⊥).neutral_all_ranks _ pos.le
  have sc := tLeft_scales hn.inN
  change len B.R.N hn.inN = r / len B.R.N P at e
  rw [e] at sc
  exact ⟨_, _, (sc.len_mul P).trans (div_mul_cancel₀ _ h.pos.ne'), h.array sc pos⟩

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
