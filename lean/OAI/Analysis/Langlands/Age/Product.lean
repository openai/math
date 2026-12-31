module

public import OAI.Analysis.Langlands.Age.Pitch
public import OAI.Analysis.Langlands.Age.Tuned.TunedLie
public import OAI.NumberTheory.Langlands.CorrInput

/-! # Multiplying by compact functions -/

public section

open MeasureTheory

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma regular_pitch_corr {f : ℝ → ℝ} (hf : IsCorrInput f) (hm : Measurable f)
    (hc : ∀ᵐ x, ContinuousAt f x) :
    Regular (fun z : TimeGroup G => f z.1.toAdd) where
  measurable := hm.comp pitch_preserving.measurable
  ae_cont := (pitch_preserving.quasiMeasurePreserving.ae hc).mono fun _ h =>
    h.comp (f := fun z : TimeGroup G => z.1.toAdd) continuous_fst.toAdd.continuousAt
  bound := by
    obtain ⟨B,hB,h⟩ := hf.bounded
    obtain ⟨R,hR⟩ := hf.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    refine ⟨B * Real.exp R, by positivity, fun z => ?_⟩
    set x := z.1.toAdd
    by_cases hz : f x = 0
    · rw [hz, abs_zero]
      positivity
    refine (show |f x| ≤ B from h x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_right hB.le
    have : |x| ≤ R := by simpa using hR (subset_tsupport _ hz)
    exact Real.one_le_exp (by linarith)

  modulus P := by
    obtain ⟨B,hB,h⟩ := hf.shift
    refine ⟨B * |speed P|, by positivity, fun t a s _ => ?_⟩
    simp_rw [pitch_shift]
    rw [int_mp (f := fun x => ‖f (x + speed P * t) - f x‖) pitch_preserving (by fun_prop), mul_assoc, ← abs_mul]
    exact h _

variable {F : TimeGroup G → ℝ} {l : G → ℝ}

lemma Regular.mul_label (hf : Regular F) (hl : Continuous l)
    (hm : ∀ P : Multiplicative ℝ →ₜ* G, ∃ C : ℝ, 0 ≤ C ∧ ∀ g h (t : ℝ),
      dist (l (g * P (.ofAdd t) * h)) (l (g*h)) ≤ C * |t|) :
    Regular (fun z => F z * l z.2) := by
  obtain ⟨D,hD,h⟩ : ∃ D, 0 ≤ D ∧ ∀ x, |l x| ≤ D :=
    let l' : C(G,ℝ) := ⟨l,hl⟩
    ⟨‖l'‖, norm_nonneg _, l'.norm_coe_le_norm⟩
  have cl : Continuous (fun z : TimeGroup G => l z.2) := hl.comp continuous_snd
  refine ⟨hf.measurable.mul cl.measurable, hf.ae_cont.mono (fun _ h => h.mul cl.continuousAt), ?_, ?_⟩
  · obtain ⟨C,hC,hb⟩ := hf.bound
    refine ⟨D*C, by positivity, fun z => ?_⟩
    rw [mul_comm (F z), abs_mul, mul_assoc]
    exact mul_le_mul (h _) (hb _) (abs_nonneg _) hD

  · intro P
    obtain ⟨B,hB,hb⟩ := hf.modulus P
    obtain ⟨C,hC,hc⟩ := hm ((ContinuousMonoidHom.snd ..).comp P)
    refine ⟨D*B + (∫ z, ‖F z‖ ∂kappa G)*C, by positivity, fun t a s ht => ?_⟩
    rw [add_mul, mul_assoc D, mul_assoc _ C]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (hb t a s ht) hD) _)
    rw [← integral_const_mul, ← integral_mul_const]
    have i := (int_delta hf.integrable P t a s).const_mul D
    have j := hf.integrable.norm.mul_const (C * |t|)
    rw [← integral_add i j]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (i.add j) (ae_of_all _ fun z => ?_)
    dsimp
    rw [← sub_add_sub_cancel (F _ * _) (F z * l (shift P t a s z).2),
      ← sub_mul, ← mul_sub]
    simp only [← Real.norm_eq_abs]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, mul_comm D, ← dist_eq_norm_sub (l _) _]
    refine add_le_add (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    cases s
    · simpa [shift, mul_assoc] using hc a.2 (a.2⁻¹ * z.2) t
    · simpa [shift, mul_assoc] using hc (z.2 * a.2) a.2⁻¹ t

end

lemma Regular.mul_tuned {G : Type} [Group G] [TopologicalSpace G]
    [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
    {F : TimeGroup G → ℝ} {l : G → ℝ} (hf : Regular F) (hl : Tuned l) :
    Regular (fun z => F z * l z.2) :=
  hf.mul_label hl.continuous hl.param_bound

end OAI.Analysis.Langlands.Age

