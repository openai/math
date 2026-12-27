module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.Bound

theorem Poly.absorb_ell {ι : Type*} {u v : ι → ℝ}
    (hv : Poly (fun i => |u i| + ell (v i)) v) : Poly u v := by
  obtain ⟨p,hp⟩ := hv
  obtain ⟨b,hb⟩ := Growth.ell_absorb_scaled 0 p (show (0:ℝ)<1/2 by norm_num)
  refine ⟨b+b, fun i => ?_⟩
  specialize hp i
  rw [abs_of_nonneg (a := |u i| + ell (v i)) (by positivity)] at hp
  have := hb le_rfl hp
  simp at this
  simpa using (show |v i| ≤ b (|u i|) + b (|u i|) by linarith)

end BSD.Bound

namespace BSD.P3.Vol

private theorem rank_gain_threshold (P p : Growth) :
    ∃ Q : Growth, ∀ {x v : ℝ}, 0 ≤ x → 0 ≤ v →
      v ≤ p (x + 2 + ell (v + P (x+1+v))) →
        v + P (x+1+v) ≤ Q x := by
  let I := { i : ℝ × ℝ // 0 ≤ i.2 ∧
    i.2 ≤ p (i.1 + 2 + ell (i.2 + P (i.1+1+i.2))) }
  let x : I → ℝ := fun i => i.val.1
  let v : I → ℝ := fun i => i.val.2
  have hv : Poly x v := by
    apply Poly.absorb_ell
    apply Poly.of_le' (f := fun i => p (x i + 2 + ell (v i + P (x i+1+v i))))
    · growth_bound
    · intro i
      rw [abs_of_nonneg i.property.1]
      exact i.property.2
  obtain ⟨Q,hQ⟩ : Poly x (fun i => v i + P (x i+1+v i)) := by growth_bound
  refine ⟨Q, fun {x' v'} hx hv h => ?_⟩
  specialize hQ ⟨(x',v'), hv, h⟩
  rw [abs_of_nonneg hx] at hQ
  exact (le_abs_self _).trans hQ

private theorem rank_gain_pay {s d h : ℝ} (hs : 1 ≤ s) (hd : 0 ≤ d) :
    ENNReal.ofReal (Real.exp (-(s * (h + 2 + ell d)))) *
      ENNReal.ofReal (1 + s * d) ≤
      ENNReal.ofReal (Real.exp (-(s * (h + 1)))) := by
  have h1 : 1 + s * d ≤ Real.exp s * Real.exp (ell d) := by
    rw [exp_ell, abs_of_nonneg hd, mul_add, mul_one]
    have := Real.add_one_le_exp s
    gcongr <;> linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [le_mul_of_one_le_left (ell_nonneg d) hs]

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i}
    {u v T w : ι → ℝ} {F : ∀ i, X i ⟶ Y i} {r : ι → ℝ≥0∞}

/-- Low-rank gain at variable scale. The first condition on `r` is
the shrink-cost property of rank; one can also use any upper bound.
The second condition says that the rank has to be small whenever `v`
crosses a polynomial threshold. -/
theorem ScaledWeight.rank_gain
    (hf : ScaledWeight (fun i => |u i| + |v i|) T w F)
    (hr : ∀ i t δ, 0 ≤ δ → ocost (F i) t ≤ ocost (F i) (t+δ) + r i * ENNReal.ofReal (1+δ))
    (p : Growth) (h : ∀ i k, 1 ≤ k → p (|u i| + k) < |v i| →
      r i ≤ ENNReal.ofReal (Real.exp (-(scale (T i) * k)))) :
    ScaledWeight u T (fun i => w i - scale (T i) * |v i|) F := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := rank_gain_threshold P p
  refine ⟨Q, fun i k hk => ?_⟩
  specialize hP i (k+1) (by linarith)
  dsimp only at hP ⊢
  rw [abs_of_nonneg (by positivity), add_right_comm, ← add_assoc _ k] at hP
  let d := |v i| + P (|u i| + k + 1 + |v i|)
  have hd : 0 ≤ d := by positivity
  rcases le_or_gt |v i| (p (|u i| + k + 2 + ell d)) with hv | hv
  · have hk0 := zero_le_one.trans hk
    have hq := mul_le_mul_of_nonneg_left (hQ (by positivity) (by positivity) hv) (scale_pos (T i)).le
    refine (ocost_mono _ (by linarith)).trans (hP.trans ?_)
    gcongr; linarith
  · refine (hr i _ (scale (T i) * d) (by positivity)).trans
      (le_trans (add_le_add ((ocost_mono _ ?_).trans hP) ?_) (add_allowance (one_le_scale _)))
    · unfold d
      linarith [show 0 ≤ scale (T i) * Q (|u i| + k) by positivity]
    · rw [add_assoc _ k, add_assoc (|u i|)] at hv
      exact (mul_le_mul_left (h i _ (by linarith [ell_nonneg d]) hv) _).trans
        (rank_gain_pay (one_le_scale _) hd)

theorem Weight.rank_gain
    (hf : Weight (fun i => |u i| + |v i|) w F)
    (hr : ∀ i t δ, 0 ≤ δ → ocost (F i) t ≤ ocost (F i) (t+δ) + r i * ENNReal.ofReal (1+δ))
    (p : Growth) (h : ∀ i k, 1 ≤ k → p (|u i| + k) < |v i| →
      r i ≤ ENNReal.ofReal (Real.exp (-k))) :
    Weight u (fun i => w i - |v i|) F := by
  simpa using ScaledWeight.rank_gain hf hr p (by simpa)

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
