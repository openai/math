module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Rank error rates

Smallness ideals on nonnegative functions. We allow extended values,
so one can take suprema over all sensors without prior knowledge of
uniform bounds. This also allows errors that are uncontrolled
(possibly infinite) on an initial range of parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound
open scoped ENNReal

namespace BSD.Log

/-- Abstract error rate. -/
structure ErrorRate (I : Type) where
  Small : (I → ℝ≥0∞) → Prop
  zero : Small 0
  le : ∀ {f g}, f ≤ g → Small g → Small f
  add : ∀ {f g}, Small f → Small g → Small (f+g)

namespace ErrorRate

variable {I J K : Type}

@[ext] lemma ext {ρ τ : ErrorRate I} (h : ∀ f, ρ.Small f ↔ τ.Small f) : ρ = τ := by
  have := funext fun f => propext (h f)
  cases ρ; cases τ; cases this; rfl

variable {ρ τ : ErrorRate I} {f g : I → ℝ≥0∞}

lemma Small.of_le (hg : ρ.Small g) (h : ∀ i, f i ≤ g i) : ρ.Small f := ρ.le h hg

lemma Small.add (hf : ρ.Small f) (hg : ρ.Small g) : ρ.Small (fun i => f i + g i) := ρ.add hf hg

instance : PartialOrder (ErrorRate I) where
  le ρ τ := ∀ ⦃f⦄, ρ.Small f → τ.Small f
  le_refl _ _ h := h
  le_trans _ _ _ h k _ hf := k (h hf)
  le_antisymm _ _ h k := ext (fun _ => ⟨fun a => h a, fun a => k a⟩)

lemma Small.mono (hf : ρ.Small f) (h : ρ ≤ τ) : τ.Small f := h hf

/-- Reindex the rate, taking a uniform bound over each fiber. -/
def pull (ρ : ErrorRate I) (r : J → I) : ErrorRate J where
  Small f := ∃ g, ρ.Small g ∧ ∀ j, f j ≤ g (r j)
  zero := ⟨_, ρ.zero, fun _ => le_rfl⟩
  le := by
    rintro _ _ le ⟨g, hg, h⟩
    exact ⟨_, hg, fun j => (le j).trans (h j)⟩
  add := by
    rintro _ _ ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨_, hg.add hg', fun j => add_le_add (h j) (h' j)⟩

lemma Small.comp (hf : ρ.Small f) (r : J → I) : (ρ.pull r).Small (fun j => f (r j)) :=
  ⟨_, hf, fun _ => le_rfl⟩

lemma Small.reindex (hf : ρ.Small f) (r : J → I) {σ} (le : ρ.pull r ≤ σ) :
    σ.Small (fun j => f (r j)) := le (hf.comp r)

lemma pull_le {σ : ErrorRate J} {r : J → I}
    (h : ∀ f, ρ.Small f → σ.Small (fun j => f (r j))) : ρ.pull r ≤ σ := by
  rintro _ ⟨g, hg, hg'⟩
  exact (h g hg).of_le hg'

lemma pull_mono (h : ρ ≤ τ) (r : J → I) : ρ.pull r ≤ τ.pull r :=
  pull_le fun _ hf => (hf.mono h).comp r

lemma pull_id : ρ.pull (fun i => i) = ρ :=
  le_antisymm (pull_le fun _ hf => hf) fun _ hf => hf.comp _

lemma pull_pull (r : J → I) (s : K → J) :
    (ρ.pull r).pull s = ρ.pull (fun k => r (s k)) := by
  apply le_antisymm
  · apply pull_le
    rintro f ⟨g, hg, h⟩
    exact ⟨_, hg, fun k => h (s k)⟩
  · exact pull_le fun _ hf => (hf.comp r).comp s

/-- Can multiply the error by the given factor without changing rate. -/
def Absorbs (ρ : ErrorRate I) (c : I → ℝ≥0∞) : Prop :=
  ∀ ⦃f⦄, ρ.Small f → ρ.Small (fun i => c i * f i)

lemma sum {n : I → Type} [∀ i, Fintype (n i)]
    (hc : ρ.Absorbs (fun i => Fintype.card (n i)))
    (x : ∀ i, n i → ℝ≥0∞)
    (h : (ρ.pull Sigma.fst).Small (fun ij : (Σ i, n i) => x ij.1 ij.2)) :
    ρ.Small (fun i => ∑ j, x i j) := by
  obtain ⟨g, hg, h⟩ := h
  refine (hc hg).of_le fun i => ?_
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h ⟨i, j⟩)

def near (u : I → ℝ) : ErrorRate I where
  Small f := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i ≤ ENNReal.ofReal (C * Real.exp (-u i))
  zero := ⟨0, le_rfl, fun _ => bot_le⟩
  le := by
    rintro _ _ le ⟨C, hC, h⟩
    exact ⟨_, hC, fun i => (le i).trans (h i)⟩

  add := by
    rintro _ _ ⟨C, hC, h⟩ ⟨D, hD, k⟩
    refine ⟨_, add_nonneg hC hD, fun i => ?_⟩
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (h i) (k i)

lemma pull_near (u : I → ℝ) (r : J → I) :
    (near u).pull r = near (fun j => u (r j)) := by
  apply le_antisymm
  · apply pull_le
    rintro _ ⟨C, hC, h⟩
    exact ⟨_, hC, fun j => h (r j)⟩
  · rintro _ ⟨C, hC, h⟩
    exact ⟨_, ⟨_, hC, fun _ => le_rfl⟩, h⟩

/-- Expanded error estimate. -/
def Decays (u r : I → ℝ) (f : I → ℝ≥0∞) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ i, C * max 1 |u i| ≤ r i →
    f i ≤ ENNReal.ofReal (Real.exp (-δ * r i))

variable {u r : I → ℝ}

lemma decays_of_bound {δ : ℝ} (hδ : 0 < δ) (A C : ℝ)
    (h : ∀ i, C * max 1 |u i| ≤ r i →
      f i ≤ ENNReal.ofReal (Real.exp (A * max 1 |u i| + -δ * r i))) :
    Decays u r f := by
  let D := max (max C (A/(δ/2))) 0
  refine ⟨δ/2, D, by positivity, le_max_right _ _, fun i hi => ?_⟩
  have hC : C ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hA : A ≤ D * (δ/2) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (le_max_left ..))
  have hu : 0 ≤ max 1 |u i| := by positivity
  refine (h i ((mul_le_mul_of_nonneg_right hC hu).trans hi)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hA hu, mul_le_mul_of_nonneg_left hi hδ.le]

def decay (u r : I → ℝ) : ErrorRate I where
  Small := Decays u r
  zero := ⟨1, 0, zero_lt_one, le_rfl, fun _ _ => bot_le⟩
  le := by
    rintro _ _ le ⟨δ, C, hδ, hC, h⟩
    exact ⟨_, _, hδ, hC, fun i hi => (le i).trans (h i hi)⟩
  add := by
    rintro _ _ ⟨δ, C, hδ, hC, h⟩ ⟨ε, D, hε, hD, k⟩
    refine decays_of_bound (lt_min hδ hε) 1 (max C D) (fun i hi => ?_)
    have hu : 1 ≤ max 1 |u i| := le_max_left ..
    have hC' : C * max 1 |u i| ≤ r i :=
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans hi
    have hD' : D * max 1 |u i| ≤ r i :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans hi
    have hr : 0 ≤ r i := (mul_nonneg hC (by positivity)).trans hC'
    refine (add_le_add (h i hC') (k i hD')).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_add, one_mul]
    have h2 : 2 ≤ Real.exp (max 1 |u i|) := by linarith [Real.add_one_le_exp (max 1 |u i|)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
    rw [two_mul]
    gcongr
    · exact min_le_left ..
    · exact min_le_right ..

lemma pull_decay (s : J → I) :
    (decay u r).pull s = decay (fun j => u (s j)) (fun j => r (s j)) := by
  apply le_antisymm
  · apply pull_le
    rintro _ ⟨δ, C, hδ, hC, h⟩
    exact ⟨_, _, hδ, hC, fun j => h (s j)⟩
  · rintro f ⟨δ, C, hδ, hC, h⟩
    refine ⟨fun i => if C * max 1 |u i| ≤ r i then ENNReal.ofReal (Real.exp (-δ * r i)) else ⊤,
      ⟨_, _, hδ, hC, fun i hi => by dsimp only; rw [_root_.ite_eq_left hi]⟩, fun j => ?_⟩
    dsimp only
    split
    · next hj => exact h j hj
    · exact le_top

lemma decay_absorbs {g : I → ℝ} (hg : ExpLin u g) :
    (decay u r).Absorbs (fun i => ENNReal.ofReal (g i)) := by
  rintro f ⟨δ, C, hδ, hC, h⟩
  obtain ⟨A, hA, k⟩ := hg.bound
  refine decays_of_bound hδ (A * 2) C (fun i hi => ?_)
  refine le_trans (mul_le_mul_right (h i hi) _) ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (by positivity)]
  gcongr
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ((k i).trans ?_)
  rw [Real.exp_le_exp, mul_assoc]
  gcongr
  rw [two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma decay_absorbs_nat {g : I → ℕ} (hg : ExpLin u (fun i => g i)) :
    (decay u r).Absorbs (fun i => g i) := by
  simpa using decay_absorbs (r := r) hg

lemma decay_mono {u' : I → ℝ} (hu : Lin u' u) :
    decay u r ≤ decay u' r := by
  obtain ⟨A, hA, k⟩ := hu
  rintro f ⟨δ, C, hδ, hC, h⟩
  refine ⟨δ, C * (1 + 2 * A), hδ, by positivity, fun i hi => h i (le_trans ?_ hi)⟩
  rw [mul_assoc]
  gcongr
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_max_left ..)
  · refine (k i).trans ?_
    have hk : 1 + |u' i| ≤ 2 * max 1 |u' i| := by
      rw [two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..)
    refine (mul_le_mul_of_nonneg_left hk hA).trans ?_
    linarith [show 0 ≤ max 1 |u' i| by positivity]

end ErrorRate

namespace Budget

variable {I : Type} (b : Budget I)

/-- Extra precision parameter. -/
def radius : I × ℕ → ℝ := fun z => scale (b.T z.1) * z.2

lemma bump_u_eq (z : I × ℕ) : b.bump.u z = b.u z.1 + b.radius z := bump_u b z.1 z.2

def error : ErrorRate (I × ℕ) :=
  ErrorRate.decay (fun z => b.u z.1) b.radius

lemma error_small_iff (f) :
    b.error.Small f ↔ ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z, C * b.u z.1 ≤ b.radius z →
      f z ≤ ENNReal.ofReal (Real.exp (-δ * b.radius z)) := by
  change ErrorRate.Decays _ _ _ ↔ _
  simp [ErrorRate.Decays, abs_of_pos (b.u_pos _), max_eq_right (b.one_le_u _)]

lemma near_bump_le_error : ErrorRate.near b.bump.u ≤ b.error := by
  rintro f ⟨C, hC, h⟩
  refine ErrorRate.decays_of_bound (show (0 : ℝ) < 1 from zero_lt_one) C 0 (fun z _ => ?_)
  refine (h z).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_nonneg _) (Real.exp_nonneg _)
  · exact le_trans (le_mul_of_one_le_right hC (le_max_left ..))
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  · apply Real.exp_le_exp.mpr
    rw [bump_u_eq]
    linarith [b.u_pos z.1]

end Budget

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
