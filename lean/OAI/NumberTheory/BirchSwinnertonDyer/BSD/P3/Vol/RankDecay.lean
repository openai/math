module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum

/-!
# Upgrading weights by rank shrinking
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real Filter BSD.Bound
open scoped ENNReal Topology

namespace BSD.P3.Vol

variable {ι C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {X Y : ι → C} {v T w : ι → ℝ}

private theorem half_exp (Q : Growth) : ∃ A, ∀ x : ℝ, A ≤ x → Q x ≤ exp (x / 2) := by
  rw [←eventually_atTop]
  obtain ⟨n,h⟩ := Q.power
  have t := (tendsto_exp_div_pow_atTop n).comp
    ((tendsto_id (α := ℝ) (x:=atTop)).atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_ge_atTop 2,t.eventually (eventually_ge_atTop (4 ^ n))] with x hx k
  have h0 : 0 < x := by linarith
  change 4^n ≤ exp (x/2) / (x/2)^n at k
  rw [le_div_iff₀ (by positivity), ← mul_pow] at k
  exact (h x h0.le).trans ((pow_le_pow_left₀ (by positivity) (by linarith) n).trans k)


/-- Exponentially small rank allows removing an auxiliary parameter from a
weight bound. The hypothesis may itself be applied after decreasing the weights
by an arbitrary polynomial at padded budget. -/
theorem ScaledWeight.unpad_rank {a : ι → ℝ} {F : ∀ i, X i ⟶ Y i}
    (h : ScaledWeight (fun i => |v i| + |a i|) T w F)
    (low : ∀ i, CostShrink (F i) (exp (-(scale (T i) * |a i|)))) :
    ScaledWeight v T w F := by
  obtain ⟨P,h⟩ := h
  let Q := Growth.id * P.comp (2 * Growth.id) + 1
  obtain ⟨A,k⟩ := half_exp Q
  let B := Growth.const A + 2 * (Growth.id + 1)
  refine ⟨P.comp (Growth.id + B),fun i t ht => ?_⟩
  rcases le_total (|a i|) (B (|v i|+t)) with sm|lg
  · refine (ocost_mono _ ?_).trans (h i t ht)
    rw [Growth.comp_apply,Growth.add_apply,Growth.id_apply,
      abs_of_nonneg (by positivity : 0 ≤ |v i| + |a i|)]
    gcongr 3
    linarith [le_max_right (0:ℝ) (|v i|+t)]
  have large : |A| + 2 * (|v i| + t + 1) ≤ |a i| := by
    have ht0 := zero_le_one.trans ht
    simpa [B, max_eq_right (show 0 ≤ |v i|+t by positivity)] using lg
  let x := scale (T i) * |a i|
  let d := scale (T i) * P (|v i| + |a i| + (t+1))
  have hd : 0 ≤ d := by unfold d; positivity
  have hx : |a i| ≤ x := le_mul_of_one_le_left (abs_nonneg _) (one_le_scale _)
  have b1 : 2 * (|v i| + t + 1) ≤ |a i| :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans large
  have ha : 1 ≤ |a i| := by linarith [abs_nonneg (v i)]
  have hs : scale (T i) ≤ x := le_mul_of_one_le_right (scale_pos _).le ha
  have ax : A ≤ x := by linarith [le_abs_self A, abs_nonneg (v i)]
  have bound : d + 1 ≤ exp (x/2) := by
    refine le_trans ?_ (k x ax)
    have hx' : 0 ≤ x := (abs_nonneg _).trans hx
    simp only [Q,Growth.add_apply,Growth.mul_apply,Growth.one_apply,Growth.comp_apply,
      Growth.id_apply,Growth.two_apply,max_eq_right hx']
    unfold d
    gcongr
    linarith
  specialize h i (t+1) (by linarith)
  rw [abs_of_nonneg (by positivity : 0 ≤ |v i| + |a i|)] at h
  have g := (low i).shrink (w i + d) d
  rw [add_sub_cancel_right, abs_of_nonneg hd] at g
  refine (ocost_mono _ (le_add_of_nonneg_right (by positivity))).trans (g.trans ?_)
  refine (add_le_add h (ENNReal.ofReal_le_ofReal ?_)).trans (add_allowance (one_le_scale _))
  refine (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans ?_
  have t2 : 2*(t+1) ≤ |a i| := by linarith [abs_nonneg (v i)]
  rw [←exp_add,exp_le_exp]
  unfold x
  linarith only [mul_le_mul_of_nonneg_left t2 (scale_pos (T i)).le]

theorem ScaledWeight.tsum_rank
    {F : ∀ i, ℕ → (X i ⟶ Y i)}
    (h : ScaledWeight (fun p : ι × ℕ => |v p.1| + p.2) (fun p => T p.1) (fun p => w p.1)
      (fun p => F p.1 p.2))
    (low : ∀ i j, CostShrink (F i j) (exp (-(scale (T i) * j)))) :
    (∀ i, Summable (F i)) ∧ ScaledWeight v T w (fun i => ∑' j, F i j) := by
  let s (p : ι × ℕ) := |v p.1| + p.2
  have hj : Poly s (fun p => p.2) :=
    (Poly.refl s).of_le' (by simp [s])
  have h' : ScaledWeight (fun p : ι × ℕ => v p.1) (fun p => T p.1)
      (fun p => w p.1 - p.2) (fun p => F p.1 p.2) := by
    refine .unpad_rank (a := fun p => p.2) ?_ (by simpa using fun p : ι × ℕ => low p.1 p.2)
    simp only [Nat.abs_cast]
    exact h.of_le_add hj (fun p => by simp)
  let G := Grading.nat v
  have g : ScaledWeight (G.paramScaled T) (fun p => T p.1) (G.decay w)
      (fun p => F p.1 p.2) := by
    refine (h'.reindex (fun p : Σ _ : ι, ℕ => (p.1,p.2))).mono ?_
    exact (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (by positivity)
  exact ⟨summable G g,tsum G g⟩

/-- Rank completeness of controlled sequences. -/
theorem ScaledWeight.exists_limit_rank
    (rk : ∀ i, (X i ⟶ Y i) → ℝ) (hr : ∀ i f, IsCostRank f (rk i f))
    {F : ∀ i, ℕ → (X i ⟶ Y i)}
    (h : ScaledWeight (fun p : ι × ℕ => |v p.1| + p.2) (fun p => T p.1) (fun p => w p.1)
      (fun p => F p.1 p.2))
    (low : ∀ i j, rk i (F i (j+1) - F i j) ≤ exp (-scale (T i) * j)) :
    ∃ G : ∀ i, X i ⟶ Y i, ScaledWeight v T w G ∧
      (∀ i, Tendsto (F i) atTop (𝓝 (G i))) ∧
      ∀ i, Tendsto (fun n => rk i (F i n - G i)) atTop (𝓝 0) := by
  have h0 : ScaledWeight v T w (fun i => F i 0) :=
    (h.reindex (fun i => (i,0))).mono (by simpa using (Poly.refl v).abs)
  let s (p : ι × ℕ) := |v p.1| + p.2
  have hn : Poly s (fun p => |v p.1| + ((p.2+1:ℕ) : ℝ)) :=
    ((Poly.refl s).add (Poly.const _ 1)).congr (by simp [s,add_assoc])
  let d i j := F i (j+1) - F i j
  obtain ⟨sum,b⟩ := tsum_rank (F:=d)
    (((h.reindex (fun p : ι × ℕ => (p.1,p.2+1))).mono hn).sub h)
    (fun i j => (hr i _).toCostShrink.mono (by simpa using low i j))
  have lim i : Tendsto (F i) atTop (𝓝 ((∑' j, d i j) + F i 0)) := by
    simpa only [d,Finset.sum_range_sub,sub_add_cancel] using
      (sum i).hasSum.tendsto_sum_nat.add_const (F i 0)
  refine ⟨_, b.add h0, lim, fun i => IsCostRank.rank_tendsto (hr i) (lim i) ?_ (low i)⟩
  exact Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos (scale_pos _)) fun _ => le_rfl

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
