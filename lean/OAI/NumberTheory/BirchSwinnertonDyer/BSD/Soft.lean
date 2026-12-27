module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.Bound

/-- An extra logarithm in a size parameter costs arbitrarily little. -/
theorem Growth.absorb_log_add (P : Growth) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Growth, ∀ x : ℝ, 0 ≤ x → ∀ d, P (x + ell d) ≤ Q x + ε * |d| := by
  obtain ⟨Q,h⟩ := P.ell_absorb_scaled Growth.id hε
  refine ⟨Q, fun x hx d => ?_⟩
  have ha : ell d ≤ Growth.id (x + ell d) :=
    (le_add_of_nonneg_left hx).trans (le_max_right ..)
  have H := h le_rfl ha
  rw [div_one,one_mul,one_mul] at H
  exact (le_add_of_nonneg_right (ell_nonneg _)).trans H

variable {ι : Type*} {u d g : ι → ℝ}

theorem Poly.absorb_log (hg : Poly (fun i => |u i| + ell (d i)) g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Growth, ∀ i, |g i| ≤ Q |u i| + ε * |d i| := by
  obtain ⟨P,hP⟩ := hg
  obtain ⟨Q,hQ⟩ := P.absorb_log_add hε
  refine ⟨Q, fun i => (hP i).trans ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact hQ _ (abs_nonneg _) _

theorem Poly.delog (hd : Poly (fun i => |u i| + ell (d i)) d) :
    Poly u d := by
  obtain ⟨Q,hQ⟩ := hd.absorb_log (ε := 1/2) (by norm_num)
  refine ⟨2 * Q, fun i => ?_⟩
  rw [Growth.mul_apply, Growth.two_apply]
  linarith [hQ i]

end BSD.Bound

namespace BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {ι : Type*} {X Y : ι → C}

structure Soft (u w : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  weight : Weight u w f
  bound : ∃ P : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
    ocost (f i) (w i - t) ≤ ENNReal.ofReal (P (|u i|+t))

namespace Soft

variable {u v w w' : ι → ℝ} {f f' : ∀ i, X i ⟶ Y i}

theorem reindex (hf : Soft u w f) {κ : Type*} (r : κ → ι) :
    Soft (fun j => u (r j)) (fun j => w (r j)) (fun j => f (r j)) where
  weight := hf.weight.reindex r
  bound := by obtain ⟨_,h⟩ := hf.bound; exact ⟨_, fun j => h (r j)⟩

theorem congr (hf : Soft u w f) (h : ∀ i, f i = f' i) : Soft u w f' :=
  funext h ▸ hf

theorem mono (hf : Soft u w f) (hu : Poly v u) : Soft v w f where
  weight := hf.weight.mono hu
  bound := by
    obtain ⟨P,hP⟩ := hf.bound
    obtain ⟨Q,hQ⟩ := hu
    refine ⟨P.comp (Q + Growth.id), fun i t ht => (hP i t ht).trans
      (ENNReal.ofReal_le_ofReal (P.mono ?_))⟩
    exact add_le_add ((hQ i).trans (Q.mono (by simp [ht])))
      (le_trans (by simp) (le_max_right ..))

theorem of_ocost_le (hf : Soft u w f)
    {D : Type*} [Category D] [Preadditive D] [CostCat D]
    {X' Y' : ι → D} {g : ∀ i, X' i ⟶ Y' i}
    (h : ∀ i t, ocost (g i) t ≤ ocost (f i) t) : Soft u w g where
  weight := hf.weight.of_ocost_le h
  bound := by
    obtain ⟨P,hP⟩ := hf.bound
    exact ⟨P, fun i t ht => (h i _).trans (hP i t ht)⟩

theorem of_le_add (hf : Soft u w f) {p : ι → ℝ} (hp : Poly u p)
    (h : ∀ i, w i ≤ w' i + p i) : Soft u w' f where
  weight := hf.weight.of_le_add hp h
  bound := by
    obtain ⟨P,hP⟩ := hf.bound
    obtain ⟨Q,hQ⟩ := hp
    refine ⟨P.comp (Growth.id + Q), fun i t ht => ?_⟩
    let c := Q (|u i|+t)
    have hc : p i ≤ c := le_trans (le_abs_self _) ((hQ i).trans (Q.mono (by simp [ht])))
    rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (by positivity),
      add_assoc]
    exact (ocost_mono _ (show w i - (t+c) ≤ _ by linarith [h i])).trans
      (hP i (t+c) (add_nonneg ht (Q.nonneg _)))

theorem of_le (hf : Soft u w f) (h : ∀ i, w i ≤ w' i) : Soft u w' f :=
  hf.of_le_add (Poly.const _ 0) (by simpa using h)

/-- Rapid decay of costs in an extra index. If the log-radius
weight includes allowance for decay along `d`, then omitting that
decay from the radius gives a bound smaller than any inverse
polynomial in `d`. As usual we can also allow the logarithmic size
of `d` in the input parameter.

Used to deduce costs summed over lanes, with polynomial growth
globally and rapid decay in a sector. -/
theorem profile {d : ι → ℝ}
    (hf : Soft (fun i => |u i|+ell (d i)) (fun i => w i-|d i|) f) (q : Growth) :
    ∃ P : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
      ocost (f i) (w i - t) * ENNReal.ofReal (q |d i|) ≤
        ENNReal.ofReal (P (|u i|+t)) := by
  obtain ⟨P,hP⟩ := weight_iff.mp hf.weight
  obtain ⟨Q,hQ⟩ := hf.bound
  have he : Stretched u (fun i => |d i|) (fun i => ocost (f i) (w i - |d i| / 2)) := by
    apply Stretched.unpad
    refine ⟨2 * P.comp (Growth.id + Growth.id), fun i h hh hu hd =>
      (ocost_mono _ ?_).trans (hP i h hh)⟩
    simp only [ell_abs] at hu
    rw [Growth.mul_apply, Growth.two_apply, Growth.comp_apply, Growth.add_apply,
      Growth.id_apply,max_eq_right (zero_le_one.trans hh)] at hd
    linarith only [hd, P.mono (add_le_add_left hu h)]
  obtain ⟨_,_,R,hR⟩ := stretched_iff.mp (he.mul_poly (a := fun i => q |d i|) (by growth_bound))
  let S := 2 * Growth.id + R
  refine ⟨1 + Q.comp (Growth.id + S) * q.comp S, fun i t ht => ?_⟩
  let x := |u i|+t
  have hx : 0 ≤ x := by unfold x; positivity
  rw [Growth.add_apply, Growth.one_apply, Growth.mul_apply, Growth.comp_apply, Growth.comp_apply,
    Growth.add_apply, Growth.id_apply, max_eq_right hx]
  change _ ≤ ENNReal.ofReal (1 + Q (x + S x) * q (S x))
  by_cases hi : 2*t + R |u i| ≤ |d i|
  · have ht' : t ≤ |d i| / 2 := by linarith [R.nonneg |u i|]
    refine (mul_le_mul_left (ocost_mono _ (sub_le_sub le_rfl ht')) _).trans
      ((hR i (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · have hd : |d i| ≤ S x := by
      rw [show S x = 2*x + R x by simp [S,hx]]
      refine (not_le.mp hi).le.trans ?_
      unfold x
      gcongr <;> simp [ht]
    have hm : ocost (f i) (w i - t) ≤ ENNReal.ofReal (Q (x + S x)) := by
      refine (ocost_mono _ (show w i - |d i| - t ≤ _ by simp)).trans
        ((hQ i t ht).trans (ENNReal.ofReal_le_ofReal (Q.mono ?_)))
      rw [abs_of_nonneg (by positivity), add_right_comm]
      exact add_le_add le_rfl ((ell_le _).trans hd)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' hm (ENNReal.ofReal_le_ofReal (q.mono hd))

end Soft
end BSD.P3.Vol

namespace BSD.Bound

open Filter

/-- Polynomial penalty for summing over ℤ. -/
noncomputable def intFee : Growth :=
  (Growth.id + 1) * (Growth.id + 2) * 2

theorem intFee_eq {x : ℝ} (hx : 0 ≤ x) :
    intFee x = (x+1)*(x+2)*2 := by simp [intFee,hx]

theorem intFee_pos (x : ℝ) : 0 < intFee x := by
  simp only [intFee, Growth.add_apply,Growth.mul_apply,Growth.one_apply,Growth.two_apply]
  positivity

private theorem hasSum_nat_intFee :
    HasSum (fun n : ℕ => (intFee n)⁻¹) (1/2) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (by intros; positivity) _).2 ?_
  let a := fun n : ℕ => (1/((n:ℝ)+1)) / 2
  have h (n : ℕ) : (intFee n)⁻¹ = a n - a (n+1) := by
    unfold a
    rw [intFee_eq (by positivity)]
    push_cast
    field_simp
    ring
  simp only [h,Finset.sum_range_sub']
  have ha : Tendsto a atTop (nhds 0) := by
    unfold a
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have h0 : a 0 = 1/2 := by simp [a]
  simpa [h0] using tendsto_const_nhds (x := a 0) |>.sub ha

theorem hasSum_intFee : HasSum (fun n : ℤ => (intFee |(n:ℝ)|)⁻¹) (3/4) := by
  rw [show (3/4:ℝ) = 1/2+1/4 by norm_num]
  refine HasSum.of_nat_of_neg_add_one (by simpa using hasSum_nat_intFee) ?_
  have h : HasSum (fun n : ℕ => (intFee ↑(n+1))⁻¹) (1/4) := by
    refine (hasSum_nat_add_iff (f := fun n => (intFee n)⁻¹) 1).2 ?_
    rw [show 1/4 + ∑ i ∈ Finset.range 1, (intFee i)⁻¹ = 1/2 by norm_num [intFee]]
    exact hasSum_nat_intFee
  refine h.congr_fun fun n => ?_
  push_cast
  rw [abs_neg,abs_of_nonneg (by positivity)]

theorem tsum_le_of_intFee {f : ℤ → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∀ n, f n * ENNReal.ofReal (intFee |(n:ℝ)|) ≤ M) :
    ∑' n, f n ≤ M := by
  calc
    _ ≤ ∑' n : ℤ, M * ENNReal.ofReal ((intFee |(n:ℝ)|)⁻¹) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      refine le_trans ?_ (mul_le_mul_left (h n) _)
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (intFee_pos _).ne', ENNReal.ofReal_one, mul_one]
    _ ≤ M := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
        (by intros; positivity) hasSum_intFee.summable, hasSum_intFee.tsum_eq]
      exact mul_le_of_le_one_right bot_le (ENNReal.ofReal_le_one.mpr (by norm_num))

end BSD.Bound

namespace BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {ι : Type*} {X Y : ℤ × ι → C}
  {f : ∀ i, X i ⟶ Y i} {u d w : ι → ℝ}

/-- Profile estimate summed over lanes. -/
theorem Soft.profile_int
    (hf : Soft (fun i => |u i.2| + ell (|d i.2| + |(i.1:ℝ)|))
      (fun i => w i.2 - |d i.2| - |(i.1:ℝ)|) f)
    (q m : Growth) :
    ∃ P : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,i)) (w i - t) * ENNReal.ofReal (m |(n:ℝ)|)) *
          ENNReal.ofReal (q |d i|) ≤
        ENNReal.ofReal (P (|u i|+t)) := by
  let D (i : ℤ × ι) := |d i.2| + |(i.1:ℝ)|
  have hD (i) : 0 ≤ D i := by unfold D; positivity
  obtain ⟨P,hP⟩ := Soft.profile (u := fun i => u i.2) (d := D)
    (w := fun i => w i.2)
    (hf.of_le fun i => by rw [abs_of_nonneg (hD i),sub_sub]) (m * q * intFee)
  refine ⟨P, fun i t ht => ?_⟩
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_of_intFee fun n => ?_
  rw [mul_assoc _ (ENNReal.ofReal (m _)), ← ENNReal.ofReal_mul (by positivity),
    mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) (hP (n,i) t ht)
  rw [Growth.mul_apply,Growth.mul_apply, abs_of_nonneg (hD _)]
  unfold D
  gcongr <;> simp

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
