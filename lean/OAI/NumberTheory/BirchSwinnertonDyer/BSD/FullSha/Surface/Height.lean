module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SeedClose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth.VectorGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Canonical

/-!
# Height
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Surface

variable (X : Surface)

def ht (x : X.Pt) : ℝ :=
  Filter.limsup (fun n : ℕ =>
    (Pole.vecGrowth (X.coords ((2 ^ n : ℕ) • x))).width / 4^n)
    Filter.atTop

lemma ht_cmp : ∃ C : ℝ, ∀ (x : X.Pt) (z), X.Coords x z →
    |X.ht x - (Pole.vecGrowth z).width| ≤ C := by
  exact Seed.Height.ht_cmp X

lemma ht_nonneg (x : X.Pt) : 0 ≤ X.ht x := by
  exact Seed.Height.ht_nonneg X x

@[simp] lemma ht_act (σ : Gal X.K) (x : X.Pt) :
    X.ht (X.act σ x) = X.ht x := by
  exact Seed.Height.ht_act X σ x

lemma ht_add_sub (x y : X.Pt) : X.ht (x+y) + X.ht (x-y) = 2 * (X.ht x + X.ht y) := by
  exact Seed.Height.ht_add_sub X x y

@[simp] lemma ht_zero : X.ht 0 = 0 := by
  exact Seed.Height.ht_zero X

@[simp] lemma ht_neg (x : X.Pt) : X.ht (-x) = X.ht x := by
  exact Seed.Height.ht_neg X x

lemma ht_nsmul (x : X.Pt) (n : ℕ) : X.ht (n • x) = (n : ℝ)^2 * X.ht x := by
  exact Seed.Height.ht_nsmul X x n

lemma ht_zsmul (x : X.Pt) (n : ℤ) : X.ht (n • x) = (n : ℝ)^2 * X.ht x := by
  exact Seed.Height.ht_zsmul X x n

lemma ht_tors {x : X.Pt} {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) : X.ht x = 0 := by
  exact Seed.Height.ht_tors X hn hx

lemma ht_add_le (x y : X.Pt) : X.ht (x+y) ≤ 2 * (X.ht x + X.ht y) := by
  exact Seed.Height.ht_add_le X x y

lemma ht_sum {ι : Type} (s : Finset ι) (f : ι → X.Pt) :
    X.ht (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, X.ht (f i) := by
  exact Seed.Height.ht_sum X s f

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
