module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Unpack


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe

/-- Locally recover each digit (with uniform denominator) using thin test actions
of the indicated slope range on the packed class. -/
theorem recover (R : Realization) [R.World] (A : Finset ℝ)
    {δ : ℝ} (hδ : 0 < δ) (m B : ℕ) :
    ∃ d : ℤ, d ≠ 0 ∧
      ∀ ⦃U : R.sat.C⦄ (x : Fin B → R.W.disc U),
        (∀ j, R.W.arch.ball m (R.W.incl (x j))) → ∀ j,
        Loc fun {V} (a : V ⟶ U) =>
          d • R.W.disc.res a (x j) ∈ AddSubgroup.closure
            { y | ∃ t : Test R A V, t.band.Thin δ ∧ 1/(m+1)^B ≤ t.band.slope.lo ∧
              t.nom (𝟙 V) (R.W.disc.res a (∑ k, ((m+1)^k.val) • x k)) = y } := by
  exact recover_impl R A hδ m B

/-- If the indicated thin tests transport X to Y and Y is saturated,
a pack in X has each digit in Y. -/
theorem packing_m (R : Realization) [R.World] (A : Finset ℝ)
    {δ : ℝ} (hδ : 0 < δ) (m B : ℕ)
    (X Y : Subobject R.W.disc)
    (sat : ∀ ⦃U : R.sat.C⦄ (z : R.W.disc U) (n : ℕ),
      0 < n → Y.part (n • z) → Y.part z)
    (sends : ∀ ⦃U : R.sat.C⦄ (t : Test R A U),
      t.band.Thin δ → 1/(m+1)^B ≤ t.band.slope.lo →
      ∀ z : R.W.disc U, X.part z → Y.part (t.nom (𝟙 U) z))
    {U : R.sat.C} (x : Fin B → R.W.disc U)
    (small : ∀ j, R.W.arch.ball m (R.W.incl (x j)))
    (packed : X.part (∑ j, ((m+1)^j.val) • x j)) :
    ∀ j, Y.part (x j) := by
  obtain ⟨d,h,read⟩ := recover R A hδ m B
  refine fun j => Y.part.of_loc ((read x small j).mono (fun {V} a k => ?_))
  have lift : d • R.W.disc.res a (x j) ∈ Y.isGroup_part.subgroup V := by
    refine ((AddSubgroup.closure_le _).mpr ?_) k
    rintro _ ⟨t,thin,l,rfl⟩
    exact sends t thin l _ (X.part.res a packed)
  apply sat _ _ (Int.natAbs_pos.mpr h)
  rcases le_total 0 d with p | p
  · rw [← natCast_zsmul, Int.natAbs_of_nonneg p]
    exact lift
  · rw [← natCast_zsmul, show (↑d.natAbs : ℤ) = -d by omega, neg_smul]
    exact Y.isGroup_part.neg lift

/-- If the indicated thin tests transport X to Y and Y is saturated,
a binary pack in X has each digit in Y. -/
theorem packing (R : Realization) [R.World] (A : Finset ℝ)
    {δ : ℝ} (hδ : 0 < δ) (B : ℕ)
    (X Y : Subobject R.W.disc)
    (sat : ∀ ⦃U : R.sat.C⦄ (z : R.W.disc U) (m : ℕ),
      0 < m → Y.part (m • z) → Y.part z)
    (sends : ∀ ⦃U : R.sat.C⦄ (t : Test R A U),
      t.band.Thin δ → (1/2)^B ≤ t.band.slope.lo →
      ∀ z : R.W.disc U, X.part z → Y.part (t.nom (𝟙 U) z))
    {U : R.sat.C} (x : Fin B → R.W.disc U)
    (small : ∀ j, R.W.arch.ball 1 (R.W.incl (x j)))
    (packed : X.part (∑ j, ((2:ℕ)^j.val) • x j)) :
    ∀ j, Y.part (x j) := by
  refine packing_m R A hδ 1 B X Y sat ?_ x (by simpa using small) packed
  intro _ t h lo
  refine sends t h ?_
  norm_num [div_pow] at lo ⊢
  exact lo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
