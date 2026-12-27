module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Summing strong estimates
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.Bound.Grading

variable {ι : Type*} {u : ι → ℝ} {J : ι → Type*}

theorem int_count {α : Type*} (z : α → ℤ) (hz : Function.Injective z) (n : ℕ) :
    Finite {j // (z j).natAbs ≤ n} ∧
      (Nat.card {j // (z j).natAbs ≤ n} : ℝ) ≤ 2 * n + 1 := by
  let s := Finset.Icc (-(n:ℤ)) n
  let f (j : {j // (z j).natAbs ≤ n}) : s :=
    ⟨z j, Finset.mem_Icc.mpr (by have := j.property; omega)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hz (congrArg Subtype.val h))
  refine ⟨Finite.of_injective _ hf,
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hf)).trans ?_⟩
  have : s.card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp [this]

/-- Index a sum via an injection into the integers. -/
def intEmbed (u : ι → ℝ) (z : ∀ i, J i → ℤ) (hz : ∀ i, Function.Injective (z i)) :
    Grading u J where
  deg i j := (z i j).natAbs
  finite i n := (int_count _ (hz i) n).1
  moderate := by
    refine Moderate.of_le' (f := fun p => 2 * p.2 + 1) (by growth_bound) ?_
    rintro ⟨i,n⟩
    rw [abs_of_nonneg (by positivity)]
    exact (int_count _ (hz i) n).2

@[simp] theorem intEmbed_deg (z : ∀ i, J i → ℤ) (hz) (i j) :
    (intEmbed u z hz).deg i j = (z i j).natAbs := rfl

end BSD.Bound.Grading

namespace BSD.P3.Vol.Strong

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [ShrinkRank C]
  {ι : Type*} {X Y : ι → C} {u w : ι → ℝ} {J : ι → Type*}
  {f : ∀ i, J i → (X i ⟶ Y i)}

variable {D : ∀ i, RankDeck (Y i)}

/-- Sums against the same output deck. -/
theorem sumSeries (G : Grading u J) (hd : LightCuts u D)
    (hf : Strong G.param (G.decay w) (fun x => D x.1) (fun x => f x.1 x.2)) :
    (∀ i, Summable (f i)) ∧ Strong u w D (fun i => ∑' j, f i j) := by
  have hs := Weight.summable (F := f) G hf.weight
  refine ⟨hs, hd, ?_⟩
  let G' := G.reindex (Prod.fst (β := ℝ))
  refine (Weight.tsum (F := fun p j => f p.1 j ≫ (D p.1).tail p.2) G' ?_).congr ?_
  · refine (hf.tails.reindex (fun x : Σ p : ι × ℝ, J p.1 =>
      (⟨x.1.1,x.2⟩,x.1.2))).of_le ?_
    intro x
    dsimp [G',Grading.decay]
    linarith
  · exact fun p => (BSD.tsum_comp (hs p.1) _).symm

theorem sum_nat {f : ∀ i, ℕ → (X i ⟶ Y i)}
    (hf : Strong (fun p : ι × ℕ => |u p.1| + ell p.2)
      (fun p => w p.1 - p.2) (fun p => D p.1) (fun p => f p.1 p.2)) :
    (∀ i, Summable (f i)) ∧ Strong u w D (fun i => ∑' j, f i j) := by
  refine sumSeries (Grading.nat u) ?_ (hf.reindex (fun x : Σ _ : ι, ℕ => (x.1,x.2)))
  exact (hf.light.reindex (fun i => (i,0))).mono (by dsimp only; growth_bound)

end BSD.P3.Vol.Strong

end OAI.NumberTheory.BirchSwinnertonDyer
