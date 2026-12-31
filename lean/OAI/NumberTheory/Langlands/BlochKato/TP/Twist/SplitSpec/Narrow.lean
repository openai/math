module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Vanishes.Slack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.SplitSpec.Setup

/-!
# Dials of vanishing slack
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Filter Topology

variable {μ : Type}

namespace SplitSpec
variable (s : SplitSpec μ)

/-- Choose dial parameters with k=n, l=exp(-n), d sufficiently small. -/
lemma narrow :
    ∃ D : ℕ → Setting, (∀ n, s.Thin (D n)) ∧
      Vanishes atTop (fun n => s.budget (D n)) := by
  let w (n : ℕ) : Weights :=
    ⟨Real.exp (-(n : ℝ)), n, (Real.exp_pos _).le, Nat.cast_nonneg _,
      by rw [add_comm]; exact Real.add_one_le_exp _⟩
  have chooseD (n) : ∃ D : Setting, s.Thin D ∧ D.w = w n ∧
      (D.d : ℝ) * (D.w.k + 1) ≤ (w n).l := by
    have hk := add_pos_of_nonneg_of_pos (w n).k_nonneg one_pos
    obtain ⟨d, hd, h⟩ := exists_rat_btwn (lt_min
      (div_pos (Rat.cast_pos (K := ℝ) |>.mpr s.step_pos) (by norm_num : (0 : ℝ)<4))
      (div_pos (show 0 < (w n).l from Real.exp_pos _) hk))
    exact ⟨⟨d, Rat.cast_pos.mp hd, w n⟩,
      ((lt_div_iff₀' (by norm_num)).mp (lt_min_iff.mp h).1).le, rfl,
      ((lt_div_iff₀ hk).mp (lt_min_iff.mp h).2).le⟩
  choose D ht he hb using chooseD
  refine ⟨D, ht, ?_⟩
  have hk n : 0 ≤ ((D n).d : ℝ) * (D n).w.k :=
    mul_nonneg (Rat.cast_nonneg.mpr (D n).hn) (D n).w.k_nonneg
  have hd n : 0 ≤ ((D n).d : ℝ) := Rat.cast_nonneg.mpr (D n).hn
  have tl : Tendsto (fun n => (w n).l) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have td : Tendsto (fun n => ((D n).d : ℝ)) atTop (𝓝 0) :=
    squeeze_zero hd (fun n => by linarith only [hb n, hk n]) tl
  have tk : Tendsto (fun n => ((D n).d : ℝ) * (D n).w.k) atTop (𝓝 0) :=
    squeeze_zero hk (fun n => by linarith only [hb n, hd n]) tl
  have tl' : Tendsto (fun n => (D n).w.l) atTop (𝓝 0) :=
    tl.congr fun n => by rw [he]
  have cheap (R : Rate μ) : Vanishes atTop (fun n => (D n).cheap R s.spanMax) := by
    refine ⟨.of_forall (fun n => (D n).cheap_nonneg R s.span_nonneg), ⟨_, ?_, fun _ => rfl⟩, ?_⟩
    · simpa using ((tl'.const_mul s.spanMax).add tk).add (td.mul_const R.height)
    · intro j
      have k : Tendsto (fun n => ((D n).d : ℝ) * R.wide j) atTop (𝓝 0) := by
        simpa using td.mul_const (R.wide j)
      exact k.prodMk_nhds tendsto_const_nhds
  exact ((cheap _).add ((cheap _).add (cheap _))).add (cheap _)

end SplitSpec
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
