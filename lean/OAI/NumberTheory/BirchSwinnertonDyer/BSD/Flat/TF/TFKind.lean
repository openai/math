module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat


namespace TF

variable {P Q K : Type}

section
variable [Field K]

/-- Tensor functional realizes the placement metric. -/
def Realizes [Dist P] (p : TF P K) : Prop :=
  ∀ x y, p.dist x y = Dist.dist x y

/-- Invariance under a map on placements -/
def Invariant (p : TF P K) (g : P → P) : Prop :=
  ∀ a : Ten P K, p (a.push g) = p a

/-- Positive homogeneity under given dilations -/
def Homogeneous (p : TF P K) (dil : ℝ → P → P) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ a : Ten P K, p.real (a.push (dil t)) = t * p.real a

/-- Residue field sufficiently large (used for copying estimate). -/
def Large (p : TF P K) : Prop :=
  ∃ s : ℕ → K, (∀ i, p.logVal (s i) ≤ 0) ∧
    (∀ i j, i ≠ j → p.logVal (s i - s j) = 0)

end

section
variable [NormedField K]

/-- Scalar values at temperature t (used for t>0) -/
def AtTemp (p : TF P K) (t : ℝ) : Prop :=
  ∀ x : K, x ≠ 0 → p.logVal x = (↑(Real.log ‖x‖ / t) : WithBot ℝ)

theorem AtTemp.le_iff {p : TF P K} {t : ℝ} (h : p.AtTemp t) (ht : 0 < t)
    {x : K} {c : ℝ} :
    p.logVal x ≤ ↑c ↔ ‖x‖ ≤ Real.exp (c*t) := by
  by_cases hx : x = 0
  · simp [hx, (Real.exp_pos _).le]
  · rw [h x hx, WithBot.coe_le_coe, div_le_iff₀ ht,
      Real.log_le_iff_le_exp (norm_pos_iff.mpr hx)]

theorem AtTemp.nonpos_iff {p : TF P K} {t : ℝ} (h : p.AtTemp t) (ht : 0 < t)
    {x : K} :
    p.logVal x ≤ 0 ↔ ‖x‖ ≤ 1 := by
  simpa using @AtTemp.le_iff _ _ _ _ _ h ht x 0

end

theorem large_of_triv [Field K] [Infinite K] {p : TF P K} (h : p.Triv) :
    p.Large := by
  unfold Large
  rw [h]
  refine ⟨Infinite.natEmbedding K,?_,fun i j e =>
    LogVal.trivial_of_ne (sub_ne_zero.mpr ((Infinite.natEmbedding K).injective.ne e))⟩
  intro i
  simp only [LogVal.trivial]
  split <;> simp

end TF

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
