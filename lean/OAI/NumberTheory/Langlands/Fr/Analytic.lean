module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Approx
public import OAI.NumberTheory.Langlands.Fr.Degree
public import OAI.NumberTheory.Langlands.Study.StudyWitt
import OAI.NumberTheory.Langlands.Study.StudyWittBasic

/-!
# Analytic trajectory criterion via Gauss regularity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fr


open Filter Set BLine Matrix ArithmeticShtukas Gauss

variable {p : ℕ} [Fact p.Prime]
  (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Uniform approximate regularity to each bracket depth. -/
def Approximates (f : K → R) : Prop :=
  ∀ d, ∀ᶠ n : ℕ in atTop, ∀ m, ∃ a : K → A, S.WRegOn V a ∧
    ∀ z, Match d m ((p : R)^n * f z) (a z)

/-- Analytic paths with common height. The family can be constant outside V. -/
structure Analytic {ι : Type} [Fintype ι] [DecidableEq ι] (M : K → ℝ → Fr p ι) : Prop where
  step : StepOn (fun u z => M z u) (Digit.slit p)
  val : ∀ u ∈ Digit.slit p, ∀ i j, Approximates S V (fun z => (M z u).val i j)
  inv : ∀ u ∈ Digit.slit p, ∀ i j, Approximates S V (fun z => ((M z u)⁻¹).val i j)
  ht : ∀ z z', height (M z) = height (M z')


variable {S V}

lemma approx_poly {a : K → A} (ha : S.WRegOn V a) (P : Polynomial A) :
    S.WRegOn V (fun z => P.eval (a z)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih₁ ih₂ =>
    simp_rw [Polynomial.eval_add]
    exact ih₁.add ih₂
  | monomial n x =>
    simp_rw [Polynomial.eval_monomial]
    exact (Study.wRegOn_const x).mul (ha.pow _)

lemma approximates_of_regular {Z : Type*} {e : ℕ → Z → A} {σ : K → Z}
    (he : ∀ n, S.WRegOn V (fun z => e n (σ z)))
    {f : Z → R} (hf : Gauss.Regular e f) :
    Approximates S V (fun z => f (σ z)) := by
  intro d
  obtain ⟨k, hk⟩ := hf d
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro m
  obtain ⟨j, P, h⟩ := hk m
  refine ⟨_, (Study.wRegOn_const ((p : A)^ℓ)).mul (approx_poly (he j) P), fun z => ?_⟩
  simpa only [map_pow, map_natCast, ← mul_assoc, ← pow_add, add_comm ℓ k] using
    (h (σ z)).times ((p : A)^ℓ)


variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma height_eq_of_red {f g : ℝ → Fr p ι} (h : ∀ u ∈ Digit.slit p,
    GeneralLinearGroup.map (Witt.Frame.red _ _) (f u) =
      GeneralLinearGroup.map (Witt.Frame.red _ _) (g u)) :
    height f = height g := by
  unfold height
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
  have hdet : Witt.Frame.red _ _ (f u).val.det = Witt.Frame.red _ _ (g u).val.det := by
    rw [RingHom.map_det, RingHom.map_det]
    exact congrArg (fun m => m.val.det) (h u hu)
  unfold deg ord
  rw [hdet]


/-- A trial with legal rational bounds, where we have regular approximants
on finitely many frequency cells. -/
structure Charts (S : Study K) (V : Set (BLine K)) (M : K → ℝ → Fr p ι)
    (g b : GL ι ℚ_[p]) (T : ℝ) : Prop where
  bounds : ∀ z, Bounds g b (M z) T
  ht : ∀ z z', height (M z) = height (M z')
  charts (m : ℕ) : ∃ C : ℝ → K → Matrix ι ι A,
    StepOn C (Digit.slit p) ∧
    ∀ u ∈ Digit.slit p, ∀ i j,
      S.WRegOn V (fun z => C u z i j) ∧
      ∀ z, Match (T * Real.exp (-u)) m (((rat g)⁻¹ * M z u).val i j) (C u z i j)

open LatticeModifications.Period

private def MatchAt (S : Study K) (V : Set (BLine K))
    (d : ℝ) (n : ℕ) (X : K → Fr p ι) : Prop :=
  ∀ i j m, ∃ a : K → A, S.WRegOn V a ∧
    ∀ z, Match d m ((p : R)^n * (X z).val i j) (a z)


private lemma eventually_matchAt {M : ℝ → K → Fr p ι} (h : StepOn M (Digit.slit p))
    (h' : ∀ u ∈ Digit.slit p, ∀ i j, Approximates S V (fun z => (M u z).val i j))
    (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Digit.slit p, MatchAt S V d n (M u) := by
  have : ∀ᶠ n : ℕ in atTop, ∀ X ∈ M '' Digit.slit p, MatchAt S V d n X := by
    rw [eventually_all_finite h.finite_image]
    rintro _ ⟨u, hu, rfl⟩
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => h' u hu i j d
  exact this.mono fun n hn u hu => hn _ (mem_image_of_mem _ hu)

private lemma rat_uniform_val (n : ℕ) : (rat (uniform p ι ^ n)).val = (p^n : ℕ) := by
  have : (rat (uniform p ι)).val = p := by
    change (RingHom.mapMatrix (algebraMap ℚ_[p] R)) _ = _
    rw [uniform_val, map_natCast]
  rw [map_pow, Units.val_pow_eq_pow_val, this, Nat.cast_pow]

private lemma rat_uniform_left (n : ℕ) (X : Fr p ι) (i j) :
    (rat (uniform p ι ^ n) * X).val i j = (p : R)^n * X.val i j := by
  rw [Units.val_mul, rat_uniform_val, ← nsmul_eq_mul, Matrix.smul_apply,
    nsmul_eq_mul, Nat.cast_pow]

private lemma rat_uniform_right (n : ℕ) (X : Fr p ι) (i j) :
    (X * rat (uniform p ι ^ n)).val i j = (p : R)^n * X.val i j := by
  rw [← rat_uniform_left]
  rw [Units.val_mul, Units.val_mul, rat_uniform_val, Nat.cast_commute]


lemma Analytic.charts {M : K → ℝ → Fr p ι} (h : Analytic S V M)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, Charts S V M (uniform p ι ^ n)⁻¹ (uniform p ι ^ n) T := by
  let d := T * Real.exp (Digit.logP p)
  have hd u (hu : u ∈ Digit.slit p) : T * Real.exp (-u) ≤ d :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le.mp hu.1.le)) hT
  filter_upwards [eventually_matchAt h.step h.val d,
    eventually_matchAt (h.step.map fun f z => (f z)⁻¹) h.inv d] with n h₁ h₂
  refine ⟨fun z => ?_, h.ht, fun m => ?_⟩
  · refine ⟨h.step.map (fun f => f z), ?_, ?_, ?_⟩
    · simpa only [mul_one] using (lat_uniform_pow (1 : GL ι ℚ_[p]) n).trans
        (le_lat_uniform_pow 1 n)
    · intro u hu i j
      obtain ⟨a, _, ha⟩ := h₂ _ hu i j 0
      rw [rat_uniform_right]
      exact ((ha z).weaken (hd _ hu)).int
    · intro u hu i j
      obtain ⟨a, _, ha⟩ := h₁ _ hu i j 0
      rw [map_inv, inv_inv, rat_uniform_left]
      exact ((ha z).weaken (hd _ hu)).int

  · have ha (X : K → Fr p ι) (i j) (hx : MatchAt S V d n X) :
        ∃ a : K → A, S.WRegOn V a ∧
          ∀ z, Match d m ((p : R)^n * (X z).val i j) (a z) := hx i j m
    choose! C hC hC' using ha
    refine ⟨_, h.step.map (fun X z => Matrix.of (fun i j => C X i j z)),
      fun u hu i j => ⟨hC _ i j (h₁ _ hu), fun z => ?_⟩⟩
    rw [map_inv, inv_inv, rat_uniform_left]
    exact (hC' _ i j (h₁ _ hu) z).weaken (hd _ hu)

end OAI.NumberTheory.Langlands.Fr
