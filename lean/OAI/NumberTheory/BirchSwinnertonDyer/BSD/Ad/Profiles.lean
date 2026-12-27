module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Moments
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost

/-!
# Shift profiles

Diagonals of scaled log shifts on a register.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat Filter Topology MeasureTheory
open scoped Classical

variable {A B : Slot}

abbrev Profile (A : Slot) := ∀ i, A i → ℝ

namespace Profile

def flat (t : ℝ) : Profile A := fun _ _ => t

@[simp] theorem flat_apply (t : ℝ) (i) (a : A i) : (flat t : Profile A) i a = t := rfl
@[simp] theorem flat_zero : (flat 0 : Profile A) = 0 := rfl

def map (g : ℝ → ℝ) (s : Profile A) : Profile A := fun i a => g (s i a)

@[simp] theorem map_apply (g : ℝ → ℝ) (s : Profile A) (i a) :
    map g s i a = g (s i a) := rfl

def avg (s : Profile A) (i : ℕ) := (∑ a, s i a) / A.dim i

theorem avg_mono {s t : Profile A} {i} (h : ∀ a, s i a ≤ t i a) :
    s.avg i ≤ t.avg i :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (A.dim_nonneg _)

@[simp] theorem avg_zero (i) : avg (0 : Profile A) i = 0 := by simp [avg]

@[simp] theorem avg_add (s t : Profile A) (i) : avg (s+t) i = avg s i + avg t i := by
  simp [avg, Finset.sum_add_distrib, add_div]

@[simp] theorem avg_smul (c : ℝ) (s : Profile A) (i) : avg (c • s) i = c * avg s i := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

variable [Live A]

@[simp] theorem avg_flat (t i) : avg (flat t : Profile A) i = t := by
  simp [avg, Shape.dim, Shape.card, Fintype.card_ne_zero]

def empirical (s : Profile A) (i : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(A.card i : ENNReal)⁻¹ • ∑ a, Measure.dirac (s i a), ⟨by
    simp [Shape.card, Measure.coe_finsetSum, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩⟩

theorem integrable_empirical (s : Profile A) (i) (f : ℝ → ℝ) :
    Integrable f (s.empirical i) := by
  unfold empirical
  apply Integrable.smul_measure
  · exact integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)
  · simp [Shape.card, Fintype.card_ne_zero]

theorem empirical_integral (s : Profile A) (i) (f : ℝ → ℝ) :
    ∫ x, f x ∂(s.empirical i) = (s.map f).avg i := by
  rw [empirical]
  simp [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    avg, Shape.dim, div_eq_inv_mul]

end Profile

variable [Live A]
namespace Place
open Profile
variable (p : Place)

/-- Profiles with bounded second moments. -/
def RMS (s : Profile A) := ∃ B : ℝ, ∀ᶠ i in p.u, avg (s ^ 2) i ≤ B

/-- Limiting distribution (well-behaved given RMS). -/
def spectrum (s : Profile A) : ProbabilityMeasure ℝ :=
  letI : Nonempty (ProbabilityMeasure ℝ) := ⟨s.empirical 0⟩
  limUnder p.u s.empirical

variable {p} {s t : Profile A}
namespace RMS

omit [Live A] in
theorem of_tendsto {B} (h : Tendsto (avg (s ^ 2)) p.u (𝓝 B)) : p.RMS s := by
  obtain ⟨c, hc⟩ := exists_gt B
  exact ⟨c, (h.eventually (gt_mem_nhds hc)).mono fun _ hi => hi.le⟩

theorem flat (a : ℝ) : p.RMS (flat a : Profile A) :=
  ⟨a ^ 2, Eventually.of_forall fun _ => (avg_flat (A:=A) (a ^ 2) _).le⟩

theorem zero : p.RMS (0 : Profile A) := flat 0

section
omit [Live A]

theorem smul (h : p.RMS s) (c : ℝ) : p.RMS (c • s) := by
  obtain ⟨B, h⟩ := h
  refine ⟨c ^ 2 * B, h.mono fun i hi => ?_⟩
  rw [show (c • s) ^ 2 = c ^ 2 • s ^ 2 by ext; simp [mul_pow], avg_smul]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

theorem neg (h : p.RMS s) : p.RMS (-s) := by simpa using h.smul (-1)

theorem smaller (h : p.RMS s) (k : ∀ᶠ i in p.u, ∀ a, |t i a| ≤ |s i a|) : p.RMS t := by
  obtain ⟨B, h⟩ := h
  refine ⟨_, (k.and h).mono fun i ⟨hi, hb⟩ => le_trans (avg_mono ?_) hb⟩
  exact fun a => sq_le_sq.mpr (hi a)

theorem abs (h : p.RMS s) : p.RMS |s| :=
  h.smaller (Eventually.of_forall fun i a => (abs_abs (s i a)).le)

theorem add (h : p.RMS s) (k : p.RMS t) : p.RMS (s + t) := by
  obtain ⟨B, h⟩ := h
  obtain ⟨C, k⟩ := k
  refine ⟨2 * (B + C), (h.and k).mono fun i ⟨hi, ki⟩ => ?_⟩
  refine le_trans (b:=avg ((2 : ℝ) • (s ^ 2 + t ^ 2)) i) (avg_mono (fun a => ?_)) ?_
  · simp
    nlinarith only [sq_nonneg (s i a - t i a)]
  · rw [avg_smul, avg_add]
    gcongr

theorem sub (h : p.RMS s) (k : p.RMS t) : p.RMS (s - t) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem sup (h : p.RMS s) (k : p.RMS t) : p.RMS (s ⊔ t) := by
  refine (h.abs.add k.abs).smaller (Eventually.of_forall fun i a => ?_)
  change |max (s i a) (t i a)| ≤ |(|s i a| + |t i a|)|
  grind

theorem inf (h : p.RMS s) (k : p.RMS t) : p.RMS (s ⊓ t) := by
  simpa [neg_sup] using (h.neg.sup k.neg).neg

end

theorem bounded (b : ℝ) (h : ∀ᶠ i in p.u, ∀ a, |s i a| ≤ b) : p.RMS s :=
  (flat b).smaller (h.mono fun _ hi a => (hi a).trans (le_abs_self _))

theorem compact (B : ℝ) :
    IsCompact (momentBall (fun x : ℝ => x ^ 2) B) := by
  refine isCompact_momentBall (continuous_id.pow 2) (fun _ => sq_nonneg _) (fun r => ?_) _
  exact (isCompact_Icc (a:= -√r) (b:=√r)).of_isClosed_subset
    (isClosed_le (continuous_id.pow 2) continuous_const)
    (fun _ hx => abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hx)))

theorem ball (h : p.RMS s) :
    ∃ B : ℝ, ∀ᶠ i in p.u, s.empirical i ∈ momentBall (fun x => x ^ 2) B := by
  obtain ⟨B, h⟩ := h
  exact ⟨B, h.mono fun i hi => ⟨s.integrable_empirical .., by rw [empirical_integral]; exact hi⟩⟩

theorem tendsto (h : p.RMS s) : Tendsto s.empirical p.u (𝓝 (p.spectrum s)) := by
  obtain ⟨B, h⟩ := h.ball
  obtain ⟨μ, -, hμ⟩ := (compact B).ultrafilter_le_nhds (p.u.map s.empirical)
    (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨μ, hμ⟩

theorem spectrum_sq (h : p.RMS s) :
    Integrable (fun x : ℝ => x ^ 2) (p.spectrum s) := by
  obtain ⟨B, hB⟩ := h.ball
  exact (moment_closed (continuous_id.pow 2) (fun x => sq_nonneg x) h.tendsto hB).1

theorem spectrum_sq_le {B} (h : Tendsto (avg (s ^ 2)) p.u (𝓝 B)) :
    ∫ x, x ^ 2 ∂(p.spectrum s) ≤ B :=
  (moment_closed_lim (continuous_id.pow 2) (fun x => sq_nonneg x) (of_tendsto h).tendsto
    (Eventually.of_forall fun _ => integrable_empirical ..)
    (h.congr fun i => (empirical_integral s i (· ^ 2)).symm)).2

theorem limits (h : p.RMS s) {f : ℝ → ℝ} (hf : Mild (· ^ 2) f) :
    Tendsto (s.map f).avg p.u (𝓝 (∫ x, f x ∂(p.spectrum s))) := by
  obtain ⟨B, hB⟩ := h.ball
  exact (hf.tendsto (continuous_id.pow 2) (fun x => sq_nonneg x) h.tendsto hB).congr
    (fun _ => empirical_integral ..)

private theorem mild_id : Mild (fun x : ℝ => x ^ 2) id :=
  Mild.square continuous_id 0 1 (by simp)

theorem spectrum_int (h : p.RMS s) :
    Integrable (fun x : ℝ => x) (p.spectrum s) :=
  mild_id.integrable h.spectrum_sq

theorem mean (h : p.RMS s) :
    Tendsto s.avg p.u (𝓝 (∫ x, x ∂(p.spectrum s))) := h.limits mild_id

theorem call (h : p.RMS s) (t : ℝ) :
    Tendsto (s.map (fun x => (x-t)⁺)).avg p.u
      (𝓝 (∫ x, (x-t)⁺ ∂(p.spectrum s))) := h.limits (Mild.call t)

end RMS

theorem spectrum_sq_eq {C} (h4 : p.RMS (s ^ 2))
    (h : Tendsto (avg (s ^ 2)) p.u (𝓝 C)) :
    ∫ x, x ^ 2 ∂(p.spectrum s) = C := by
  obtain ⟨B, h4⟩ := h4
  have hb : ∀ᶠ i in p.u, s.empirical i ∈ momentBall (fun x => (x ^ 2) ^ 2) B :=
    h4.mono fun _ hi => ⟨integrable_empirical .., by rw [empirical_integral]; exact hi⟩
  have hm : Mild (fun x : ℝ => (x ^ 2) ^ 2) (· ^ 2) :=
    Mild.square (continuous_id.pow 2) 0 1 (by simp)
  exact tendsto_nhds_unique (hm.tendsto ((continuous_id.pow 2).pow 2)
    (fun _ => sq_nonneg _) (RMS.of_tendsto h).tendsto hb)
    (h.congr fun i => (empirical_integral s i (· ^ 2)).symm)

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
