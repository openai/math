module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation

/-!
# Interface to discrepancy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Filter Kernel
open Complex (I)

/-- Distance to the observation segment. -/
def rangeDist (Y R : ℝ) (z : ℂ) : ℝ :=
  Metric.infDist z ((fun t : ℝ => I*t) '' window Y R)

def SegmentPrior (T U : Target) (M : ℕ) (Y L R : ℝ) : Prop :=
  ∃ s ≤ R * exp L,
    HasSum (fun z => |T.m z - U.m z| / (1 + rangeDist Y R z)^M) s

def SegmentLaw : Prop :=
  ∀ T U : Target, ∀ᶠ R : ℝ in atTop,
    SegmentPrior T U 3 (3*R) (2*log (log R)) R

def ConeDual : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (T U : Target) (M : ℕ) (Y L R D h : ℝ)
    (_left : ∀ z, T.m z ≠ U.m z → z.re ≤ 0)
    (_prior : SegmentPrior T U M Y L R)
    (_L0 : 1 ≤ L)
    (_h0 : 10^8 * ((M : ℝ)+1) ≤ h)
    (_hi : h ≤ log R / 100)
    (_R0 : 1 ≤ R)
    (_room : 10^8 * ((M : ℝ)+1)*L ≤ h * min R D)
    (u : ι → ℝ) (_hu : ∀ i, u i ∈ Icc 0 h)
    (A : Mat ι)
    (_hA : ∀ i j, A i j = ∑ n ∈ Finset.Icc 1 ⌊exp (8*h)⌋₊,
      ((T.flux n : ℂ) - U.flux n) * Complex.exp (-I*Y*log n) *
      cone R h (log n - (6*h + u i - u j))),
    let d : ℝ := Fintype.card ι
    ∃ columns : ℂ → ι → ℂ, ∀ P : Mask ι, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ∃ φ : ℂ → ℝ, Test (box Y R D) (10^10*d*h/R) φ ∧
        (∀ z, P.kills (columns z) → φ z = 0) ∧
        (P.peek (ζ • A)).re ≤ (∑' z, (T.m z - U.m z)*φ z) + d

/-- Weighted grid variant: the gain allows seeing closer to
the left edge; a positive right bound also costs more on the test. -/
def GainDual : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (T U : Target) (M : ℕ) (Y L R D ℓ h θ a : ℝ)
    (_left : ∀ z, T.m z ≠ U.m z → z.re ≤ a)
    (_prior : SegmentPrior T U M Y L R)
    (_L0 : 1 ≤ L)
    (_h0 : 10^8 * ((M : ℝ)+1) ≤ h)
    (_hi : h ≤ ℓ)
    (_hiℓ : ℓ ≤ log R / 100)
    (_R0 : 1 ≤ R)
    (_room : 10^8 * ((M : ℝ)+1)*L ≤ h * min R (D-θ))
    (_θ0 : 0 ≤ θ)
    (_a0 : 0 ≤ a)
    (_cap : a + θ ≤ 1)
    (u : ι → ℝ) (_hu : ∀ i, u i ∈ Icc 0 ℓ)
    (f g : ι → ℂ) (_gain : ∀ i j, ‖f i * g j‖ ≤ exp ((6*ℓ + u i - u j - h)*θ))
    (A : Mat ι)
    (_hA : ∀ i j, A i j = f i * g j *
      ∑ n ∈ Finset.Icc 1 ⌊exp (8*ℓ)⌋₊,
        ((T.flux n : ℂ) - U.flux n) * Complex.exp (-I*Y*log n) *
        cone R h (log n - (6*ℓ + u i - u j))),
    let d : ℝ := Fintype.card ι
    ∃ columns : ℂ → ι → ℂ, ∀ P : Mask ι, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ∃ φ : ℂ → ℝ, Test (box Y R D) (10^10*d*ℓ*exp (8*ℓ*(a+θ))/R) φ ∧
        (∀ z, P.kills (columns z) → φ z = 0) ∧
        (P.peek (ζ • A)).re ≤ (∑' z, (T.m z - U.m z)*φ z) + d*exp (-5*L)

theorem GainDual.cone (G : GainDual) : ConeDual := by
  intro ι _ _ T U M Y L R D h left prior L0 h0 hi R0 room u hu A hA d
  obtain ⟨col,v⟩ := G T U M Y L R D h h 0 0 left prior L0 h0 le_rfl hi R0
    (by rwa [sub_zero]) le_rfl le_rfl (by norm_num) u hu (fun _ => 1) (fun _ => 1)
    (by simp) A (by simpa using hA)
  refine ⟨col, fun P ζ hζ => ?_⟩
  obtain ⟨φ,t,k,e⟩ := v P ζ hζ
  refine ⟨φ, by simpa using t, k, e.trans (add_le_add_right ?_ _)⟩
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
