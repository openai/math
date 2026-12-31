module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-!
# Chime price identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED TimeGroup _root_.MeasureTheory
open scoped NNReal
variable {K d : Type}

namespace Chime

variable [Fintype d] [Group K] (χ : Chime K d)

omit [Group K] in
private lemma cross_neg_right' (u v : d → ℂ) (g : K) :
    χ.cross u (-v) g = -χ.cross u v g := by simp [cross]

private lemma wt_smul_real (t : ℝ) (u : d → ℂ) : χ.wt (t • u) = t^2 * χ.wt u := by
  have h : χ.cross (t • u) (t • u) 1 = ↑(t^2) * χ.cross u u 1 := by
    simp only [cross,Pi.smul_apply, Complex.real_smul,map_mul,Complex.conj_ofReal,
      Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [wt, h,Complex.re_ofReal_mul,wt]

private lemma wt_neg' (v) : χ.wt (-v) = χ.wt v := by
  simpa using χ.wt_smul_real (-1) v

lemma weight_neg (v) : χ.weight (-v) = χ.weight v := by
  simp only [weight]
  rw [show GaussRat.toComplex ∘ (-v) = -(GaussRat.toComplex ∘ v) by ext; simp, χ.wt_neg']

lemma weight_nsmul (n : ℕ) (u : d → GaussRat) :
    χ.weight (n • u) = (n:ℝ)^2 * χ.weight u := by
  rw [weight,weight, ← wt_smul_real]
  congr 1
  rw [Nat.cast_smul_eq_nsmul]
  funext i
  simp

variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K]

lemma charge_smul (f : Profile K) (t : ℝ≥0) (u v) :
    χ.charge (t • f) u v = t * χ.charge f u v := by
  rw [charge, charge, ← integral_const_mul]
  simp [mul_assoc]

variable {χ}

lemma Sound.charge_nonneg (h : χ.Sound) (f : Profile K) (u v) : 0 ≤ χ.charge f u v :=
  integral_nonneg fun _ => mul_nonneg (f.nonneg _) (h.pair_nonneg _ _ _)

lemma Sound.integrable_charge (h : χ.Sound) (f : Profile K) (u v) :
    Integrable (fun z => f z * χ.pair u v z) (kappa K) :=
  f.integrable_smul_continuous (h.continuous_pair _ _)

lemma Sound.charge_le (h : χ.Sound) {f : Profile K} {u v} {b : ℝ}
    (ha : ∀ z, 0 < f z → χ.pair u v z ≤ b) : χ.charge f u v ≤ f.mass * b := by
  rw [Profile.mass, ← integral_mul_const]
  apply integral_mono (h.integrable_charge ..) (f.integrable.mul_const b)
  intro z
  rcases (f.nonneg z).eq_or_lt with he | he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (ha z he) he.le

lemma Sound.charge_parallelogram (h : χ.Sound) (f : Profile K) (u v) :
    χ.charge f u v + χ.charge f u (-v) =
      2 * (f.moment * χ.wt u + f.mass * χ.wt v) := by
  rw [charge,charge, ← integral_add (h.integrable_charge ..) (h.integrable_charge ..),
    Profile.moment, Profile.mass, ← integral_mul_const, ← integral_mul_const]
  have i : Integrable (fun z => scale z * f z) (kappa K) := by
    simpa only [smul_eq_mul,mul_comm] using f.integrable_smul_continuous continuous_scale
  unfold scale at i
  rw [← integral_add (i.mul_const _) (f.integrable.mul_const _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair, wt_neg',cross_neg_right',Complex.neg_re,scale]
  ring

end Chime

variable [TopologicalSpace K] [MeasurableSpace K] {f : Profile K}

lemma Narrow.smul (h : Narrow f) (s : ℝ≥0) : Narrow (s • f) := by
  obtain ⟨L,hL,b,h⟩ := h
  refine ⟨_,hL,b,fun z hz => h z ?_⟩
  exact (f.nonneg z).lt_of_ne (fun e => by simp [← e] at hz)

end OAI.NumberTheory.Langlands.BlochKato.TP
