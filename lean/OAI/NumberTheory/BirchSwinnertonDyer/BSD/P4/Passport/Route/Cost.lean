module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Rungs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Words

/-!
# Cost estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open Common TruncPath
open scoped Analytic

variable (D : Desk) (L : Gauge (Loop D.src))

lemma frame_cost (i j : D.ι) :
    Slow L.size (fun x => ‖(D.frame x).mat i j‖) := by
  let f := ((D.basis ℤ).coord j).comp (comp (D.basis ℤ i))
  simp_rw [D.frame_display, D.display_apply]
  exact slow_arc_int L f


structure Cost (K b C : ℝ) : Prop where
  small (q : ℕ) (g : Loop D.src) : L.size g ≤ b^(q+1) →
    ∀ i j, |((D.frame g).mat i j : ℝ)| ≤ Real.exp (C*(q+1))
  fit (q : ℕ) (w d c : ℝ) : 0 < w → 0 ≤ d → 0 ≤ c →
    ∃ η : ℝ, 0 < η ∧ 2 / 4^q ≤ η ∧
      3*K*w + 2*max (d+2*c) 0 < 4^q * η * w / K ∧
      3*η ≤ C*(1+(d+c)/w)/4^q

lemma cost {K b : ℝ} (hK : 1 ≤ K) (hb : 2 ≤ b) : ∃ C, 1 ≤ C ∧ Cost D L K b C := by
  have : 0 < K := by linarith
  have : 0 < b := by linarith
  obtain ⟨n,hn⟩ := Slow.uniform (fun i : D.ι × D.ι => frame_cost D L i.1 i.2)
  let C := max (Real.log (b^n)) (3*(5*K^2))
  have hc : 3*(5*K^2) ≤ C := le_max_right _ _
  have hk : 1 ≤ 5*K^2 := by nlinarith
  refine ⟨C,by linarith,?_,?_⟩
  · intro q g hg i j
    rw [← Int.norm_eq_abs]
    have hb' : max 2 (L.size g) ≤ b^(q+1) :=
      max_le (hb.trans (le_self_pow₀ (by linarith) (by omega))) hg
    calc
      _ ≤ _ := hn (i,j) g
      _ ≤ (b^(q+1))^n := by gcongr
      _ ≤ _ := by
        rw [← pow_mul, mul_comm (q+1), pow_mul, mul_comm C,
          ← Nat.cast_add_one, Real.exp_nat_mul]
        gcongr
        exact (Real.log_le_iff_le_exp (by positivity)).mp (le_max_left _ _)
  · intro q w d c hw hd hc'
    have hb' : 2 ≤ 5*K^2 := by nlinarith
    refine ⟨(5*K^2)*(1+(d+c)/w)/4^q, by positivity, ?_, ?_, ?_⟩
    · gcongr
      nlinarith [show 0 ≤ (d+c)/w by positivity]
    · rw [max_eq_left (by linarith)]
      calc
        _ < 5*K*w + 5*K*(d+c) := by nlinarith
        _ = _ := by field_simp
    · rw [← mul_div_assoc, ← mul_assoc]
      gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
