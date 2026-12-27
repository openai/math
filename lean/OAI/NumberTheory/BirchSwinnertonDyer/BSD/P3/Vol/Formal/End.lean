module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series

/-!
# Series endomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal

open CategoryTheory Filter Topology

variable {C : Type*} [Category C] [Preadditive C] {X : Formal C}

/-- Coefficient, itself typed as an endomorphism. -/
def coeff (f : End X) (n : ℕ) : End X.base := f n

theorem coeff_eq_apply (f : End X) (n : ℕ) :
    coeff f n = f n := rfl

theorem end_ext {f g : End X} (h : ∀ n, coeff f n = coeff g n) : f = g :=
  funext h

@[simp] theorem coeff_zero (n : ℕ) :
    coeff (0 : End X) n = 0 := rfl

theorem coeff_one (n : ℕ) :
    coeff (1 : End X) n = if n = 0 then 1 else 0 := rfl

@[simp] theorem coeff_neg (f : End X) (n : ℕ) :
    coeff (-f) n = -coeff f n := rfl

@[simp] theorem coeff_add (f g : End X) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n := rfl

@[simp] theorem coeff_sub (f g : End X) (n : ℕ) :
    coeff (f - g) n = coeff f n - coeff g n := rfl

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → End X) (n : ℕ) :
    coeff (∑ i ∈ s, f i) n = ∑ i ∈ s, coeff (f i) n :=
  sum_apply s f n

@[simp] theorem coeff_smul {R : Type*} [Semiring R] [Linear R C]
    (r : R) (f : End X) (n : ℕ) :
    coeff (r • f) n = r • coeff f n := rfl

theorem coeff_mul (f g : End X) (n : ℕ) :
    coeff (f * g) n = ∑ p ∈ Finset.antidiagonal n, coeff f p.1 * coeff g p.2 :=
  Finset.Nat.sum_antidiagonal_swap (f := fun p => coeff f p.1 * coeff g p.2) (n := n)

variable [CostCat C] {ι : Type*}

instance : UniformSpace (End X) :=
  (inferInstance : UniformSpace (X ⟶ X))

instance : CompleteSpace (End X) :=
  (inferInstance : CompleteSpace (X ⟶ X))

instance : IsUniformAddGroup (End X) :=
  (inferInstance : IsUniformAddGroup (X ⟶ X))

instance : T2Space (End X) :=
  (inferInstance : T2Space (X ⟶ X))

instance : ContinuousMul (End X) where
  continuous_mul := continuous_comp continuous_snd continuous_fst

instance : IsTopologicalRing (End X) where

instance {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    ContinuousSMul 𝕜 (End X) :=
  (inferInstance : ContinuousSMul 𝕜 (X ⟶ X))

theorem end_tendsto_iff {l : Filter ι} {f : ι → End X} {g : End X} :
    Tendsto f l (𝓝 g) ↔ ∀ n, Tendsto (fun i => coeff (f i) n) l (𝓝 (coeff g n)) :=
  tendsto_iff

theorem continuous_coeff (n : ℕ) :
    Continuous (fun f : End X => coeff f n) :=
  continuous_apply _

theorem end_hasSum_iff {f : ι → End X} {g : End X} :
    HasSum f g ↔ ∀ n, HasSum (fun i => coeff (f i) n) (coeff g n) :=
  hasSum_iff

theorem end_summable_iff {f : ι → End X} :
    Summable f ↔ ∀ n, Summable (fun i => coeff (f i) n) :=
  summable_iff

theorem coeff_tsum {f : ι → End X} (hf : Summable f) (n : ℕ) :
    coeff (∑' i, f i) n = ∑' i, coeff (f i) n :=
  tsum_apply hf n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
