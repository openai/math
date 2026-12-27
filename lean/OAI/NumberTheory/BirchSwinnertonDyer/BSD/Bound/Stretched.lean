module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually

/-!
# Stretched exponential decay

Uniform decay as a coordinate `w` tends to positive infinity past
polynomial thresholds in a base parameter `u`. One can harmlessly
grant a logarithmic budget `ell w` as well, and losses moderate in
these budgets. Stable under taking tail sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Filter
open scoped ENNReal Topology

variable {I J : Type*}

/-- Uniform stretched exponential decay with polynomial threshold.
Use `w` positive in the region where decay is required. -/
def Stretched (u w : I → ℝ) (f : I → ℝ≥0∞) : Prop :=
  ∃ Q : Growth, ∀ i t, 1 ≤ t → |u i| ≤ t → Q t ≤ w i →
    f i ≤ ENNReal.ofReal (Real.exp (-t))

namespace Stretched

variable {u v w z : I → ℝ} {f g : I → ℝ≥0∞}

theorem zero (u w : I → ℝ) : Stretched u w (fun _ ↦ 0) :=
  ⟨0, fun _ _ _ _ _ ↦ bot_le⟩

theorem exp (u w : I → ℝ) :
    Stretched u w (fun i ↦ ENNReal.ofReal (Real.exp (-w i))) :=
  ⟨Growth.id, fun _ _ _ _ ht ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg ((le_max_right _ _).trans ht)))⟩

theorem reindex (hf : Stretched u w f) (r : J → I) :
    Stretched (fun j ↦ u (r j)) (fun j ↦ w (r j)) (fun j ↦ f (r j)) :=
  hf.imp fun _ h j ↦ h (r j)

theorem of_le (hf : Stretched u w f) (h : ∀ i, g i ≤ f i) :
    Stretched u w g :=
  hf.imp fun _ hf i t ht hu hw ↦ (h i).trans (hf i t ht hu hw)

theorem of_le_of_large (hf : Stretched u w f) (Q : Growth)
    (h : ∀ i, Q |u i| ≤ w i → g i ≤ f i) :
    Stretched u w g := by
  obtain ⟨R, hf⟩ := hf
  refine ⟨Q + R, fun i t ht hu hw ↦ ?_⟩
  rw [Growth.add_apply] at hw
  exact (h i ((Q.mono hu).trans ((le_add_of_nonneg_right (R.nonneg _)).trans hw))).trans
    (hf i t ht hu ((le_add_of_nonneg_left (Q.nonneg _)).trans hw))

theorem lower (hf : Stretched u w f) (hz : ∀ i, z i ≤ w i) :
    Stretched u z f :=
  hf.imp fun _ h i t ht hu hw ↦ h i t ht hu (hw.trans (hz i))

theorem mono (hf : Stretched u w f) (hu : Poly v u) :
    Stretched v w f := by
  obtain ⟨Q, hf⟩ := hf
  obtain ⟨R, hu⟩ := hu
  refine ⟨Q.comp (Growth.id + R), fun i t ht hv hw ↦ ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (zero_le_one.trans ht)]
    at hw
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (by positivity)
  refine (hf i _ (ht.trans ht') ?_ hw).trans ?_
  · exact (hu i).trans ((R.mono hv).trans (le_add_of_nonneg_left (zero_le_one.trans ht)))
  · gcongr

/-- One may enlarge the decay coordinate polynomially (in positive
part), allowing dependence also on the base. -/
theorem lower_poly (hf : Stretched u w f) (Q : Growth)
    (hz : ∀ i, z i ≤ Q (|u i| + max 0 (w i))) :
    Stretched u z f := by
  obtain ⟨R, hf⟩ := hf
  refine ⟨Q.comp (Growth.id + R) + 1, fun i t ht hu hw ↦ hf i t ht hu ?_⟩
  by_contra! l
  have l' := max_le (R.nonneg _) l.le
  have le := Q.mono (add_le_add hu l')
  rw [Growth.add_apply, Growth.comp_apply, Growth.add_apply, Growth.id_apply,
    max_eq_right (zero_le_one.trans ht), Growth.one_apply] at hw
  linarith [hz i]

theorem sup (hf : Stretched u w f) (hg : Stretched u w g) :
    Stretched u w (fun i ↦ f i ⊔ g i) := by
  obtain ⟨Q, hf⟩ := hf
  obtain ⟨R, hg⟩ := hg
  refine ⟨Q+R, fun i t ht hu hw ↦ ?_⟩
  rw [Growth.add_apply] at hw
  exact sup_le (hf i t ht hu ((le_add_of_nonneg_right (R.nonneg _)).trans hw))
    (hg i t ht hu ((le_add_of_nonneg_left (Q.nonneg _)).trans hw))

theorem mul_base (hf : Stretched u w f) {a : I → ℝ}
    (ha : Moderate u a) :
    Stretched u w (fun i ↦ f i * ENNReal.ofReal (a i)) := by
  obtain ⟨Q, hf⟩ := hf
  obtain ⟨R, ha⟩ := ha.bound
  refine ⟨Q.comp (Growth.id + R), fun i t ht hu hw ↦ ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (zero_le_one.trans ht)]
    at hw
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (by positivity)
  have a_le : a i ≤ Real.exp (R t) :=
    (le_abs_self _).trans ((ha i).trans (Real.exp_le_exp.mpr (R.mono hu)))
  refine (mul_le_mul' (hf i _ (ht.trans ht') (hu.trans ht') hw)
    (ENNReal.ofReal_le_ofReal a_le)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -(t + R t) + R t = -t by ring]

theorem mul_const (hf : Stretched u w f) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Stretched u w (fun i ↦ f i * c) := by
  simpa [hc] using hf.mul_base (Moderate.const _ c.toReal)

theorem add (hf : Stretched u w f) (hg : Stretched u w g) :
    Stretched u w (fun i ↦ f i + g i) := by
  refine ((hf.sup hg).mul_const 2 (by simp)).of_le (fun i ↦ ?_)
  rw [mul_two]
  exact add_le_add le_sup_left le_sup_right

theorem mul (hf : Stretched u w f) (hg : Stretched u w g) :
    Stretched u w (fun i ↦ f i * g i) := by
  obtain ⟨R, hg⟩ := hg
  refine hf.of_le_of_large (R.comp (Growth.id + 1)) (fun i hw ↦ ?_)
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, Growth.one_apply,
      max_eq_right (abs_nonneg _)] at hw
  have ht : 1 ≤ |u i| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  apply mul_le_of_le_one_right' _
  refine (hg i _ ht (le_add_of_nonneg_right zero_le_one) hw).trans ?_
  rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
  exact zero_le_one.trans ht

end Stretched

/-- A polynomial threshold with a logarithmic allowance can be
replaced by a polynomial threshold without that allowance. -/
theorem Growth.threshold (Q : Growth) :
    ∃ R : Growth, ∀ t : ℝ, 0 ≤ t → ∀ x, R t ≤ x → Q (t + ell x) ≤ x := by
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    ((((Poly.refl ell).add (Poly.refl ell)).growth Q).eventually_lt_mul tendsto_id zero_lt_one)
  refine ⟨Growth.const C + Q.comp (Growth.id + Growth.id), fun t ht x hx ↦ ?_⟩
  rw [Growth.add_apply, Growth.const_apply, Growth.comp_apply, Growth.add_apply,
    Growth.id_apply, max_eq_right ht] at hx
  rcases le_total (ell x) t with h | h
  · exact (Q.mono (add_le_add le_rfl h)).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hx)
  · have xC : C ≤ x := (le_abs_self _).trans ((le_add_of_nonneg_right (Q.nonneg _)).trans hx)
    have k := hC x xC
    rw [one_mul] at k
    exact (Q.mono (add_le_add h le_rfl)).trans ((le_abs_self _).trans k.le)

namespace Stretched

variable {u w : I → ℝ} {f : I → ℝ≥0∞}

theorem pad (hf : Stretched u w f) :
    Stretched (fun i ↦ |u i| + ell (w i)) w f :=
  hf.mono ((Poly.refl _).of_le' (fun i ↦ by
    exact le_add_of_nonneg_right (by positivity)))

theorem unpad (hf : Stretched (fun i ↦ |u i| + ell (w i)) w f) :
    Stretched u w f := by
  obtain ⟨Q, hf⟩ := hf
  obtain ⟨R, hR⟩ := Q.threshold
  refine ⟨R, fun i t ht hu hw ↦ ?_⟩
  have ht' : t ≤ t + ell (w i) := le_add_of_nonneg_right (by positivity)
  refine (hf i _ (ht.trans ht') ?_ (hR _ (zero_le_one.trans ht) _ hw)).trans ?_
  · rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + ell (w i))]
    exact add_le_add hu le_rfl
  · gcongr

theorem mul_moderate (hf : Stretched u w f) {a : I → ℝ}
    (ha : Moderate (fun i ↦ |u i| + ell (w i)) a) :
    Stretched u w (fun i ↦ f i * ENNReal.ofReal (a i)) :=
  (hf.pad.mul_base ha).unpad

theorem mul_poly (hf : Stretched u w f) {a : I → ℝ}
    (ha : Poly (fun i ↦ |u i| + |w i|) a) :
    Stretched u w (fun i ↦ f i * ENNReal.ofReal (a i)) := by
  obtain ⟨Q, ha⟩ := ha
  let v (i : I) := |u i| + ell (w i)
  have hu : Moderate v u :=
    (Moderate.refl v).of_le' fun _ ↦ le_add_of_nonneg_right (ell_nonneg _)
  have hw : Moderate v w := (Poly.refl v).of_le' (fun i ↦ by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _))
  exact hf.mul_moderate ((((hu.abs.add hw.abs).abs).growth Q).of_le' ha)

theorem tendsto {J : Type*} {l : Filter J} (hf : Stretched u w f)
    {r : J → I}
    (h : ∀ Q : Growth, ∀ᶠ j in l, Q |u (r j)| ≤ w (r j)) :
    Tendsto (fun j ↦ f (r j)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro b hb
  have lim := ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  rw [ENNReal.ofReal_zero] at lim
  obtain ⟨t, ht, hb⟩ := ((eventually_ge_atTop 1).and (lim.eventually (ge_mem_nhds hb))).exists
  obtain ⟨Q, hf⟩ := hf
  filter_upwards [h (Q.comp (Growth.id + Growth.const t))] with j hj
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right (abs_nonneg _),
    Growth.const_apply, abs_of_nonneg (zero_le_one.trans ht)] at hj
  have ht' : t ≤ |u (r j)| + t := le_add_of_nonneg_left (by positivity)
  refine (hf _ _ (ht.trans ht') (by linarith) hj).trans (le_trans ?_ hb)
  gcongr

private theorem invtsum :
    ∑' n : ℕ, (ENNReal.ofReal (((n:ℝ) + 1) * (n+2)))⁻¹ ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le (fun N ↦ ?_)
  have h : ∑ n ∈ Finset.range N, (((n:ℝ) + 1) * (n+2))⁻¹ = 1 - ((N:ℝ)+1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_assoc (N:ℝ) 1 1]
      norm_num
      field_simp
      ring
  have he (n : ℕ) := ENNReal.ofReal_inv_of_pos (by positivity : 0 < ((n:ℝ) + 1) * (n+2))
  simp_rw [← he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), h,
    ENNReal.ofReal_le_one]
  exact sub_le_self _ (by positivity)

theorem tsum_nat {g : I × ℕ → ℝ≥0∞}
    (hg : Stretched (fun p ↦ u p.1) (fun p ↦ max (w p.1) (p.2:ℝ)) g) :
    Stretched u w (fun i ↦ ∑' n, g (i,n)) := by
  let a (n : ℕ) := ((n:ℝ) + 1) * (n+2)
  let v (p : I × ℕ) := |u p.1| + |max (w p.1) (p.2:ℝ)|
  have hn : Poly v (fun p ↦ p.2) := (Poly.refl v).of_le' (fun p ↦ by
    rw [Nat.abs_cast]
    exact le_add_of_nonneg_of_le (abs_nonneg _) ((le_max_right _ _).trans (le_abs_self _)))
  have ha : Poly v (fun p ↦ a p.2) :=
    (hn.add (Poly.const _ _)).mul (hn.add (Poly.const _ _))
  obtain ⟨Q, hQ⟩ := hg.mul_poly ha
  refine ⟨Q, fun i t ht hu hw ↦ ?_⟩
  calc
    _ ≤ ∑' n, ENNReal.ofReal (Real.exp (-t)) * (ENNReal.ofReal (a n))⁻¹ := by
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr (by positivity))
        (.inr ENNReal.ofReal_ne_top)]
      exact hQ (i,n) t ht hu (le_max_of_le_left hw)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_of_le_one_right' invtsum

end Stretched

abbrev StretchedSeq (u : I → ℝ) (f : I × ℕ → ℝ≥0∞) :=
  Stretched (fun p ↦ u p.1) (fun p ↦ p.2) f

namespace Stretched

variable {u : I → ℝ} {f : I × ℕ → ℝ≥0∞}

theorem tail (hf : StretchedSeq u f) :
    StretchedSeq u (fun p ↦ ∑' n, f (p.1, p.2 + n)) := by
  refine tsum_nat (g := fun p : (I × ℕ) × ℕ ↦ f (p.1.1, p.1.2 + p.2)) ?_
  exact (hf.reindex (fun p : (I × ℕ) × ℕ ↦ (p.1.1, p.1.2 + p.2))).lower (by intro; simp)

theorem tendsto_atTop (hf : StretchedSeq u f) (i : I) :
    Tendsto (fun n ↦ f (i,n)) atTop (𝓝 0) :=
  hf.tendsto (fun Q ↦ tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Q |u i|)))

theorem tsum_ne_top (hf : StretchedSeq u f) (i : I) (h : ∀ n, f (i,n) ≠ ⊤) :
    ∑' n, f (i,n) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := ((hf.tail.tendsto_atTop i).eventually
    (gt_mem_nhds ENNReal.zero_lt_top)).exists
  intro ht
  have htop (m : ℕ) : ∑' n, f (i,m+n) = ⊤ := by
    induction m with
    | zero => simpa
    | succ m ih =>
      simpa [Nat.add_assoc, add_comm 1] using ENNReal.tsum_add_one_eq_top ih (h _)
  exact hN.ne (htop _)

theorem summable {g : I × ℕ → ℝ}
    (hg : StretchedSeq u (fun p ↦ ENNReal.ofReal (g p)))
    (i : I) (h : ∀ n, 0 ≤ g (i,n)) : Summable (fun n ↦ g (i,n)) :=
  (ENNReal.summable_toReal (hg.tsum_ne_top i (fun _ ↦ ENNReal.ofReal_ne_top))).congr
    (fun n ↦ ENNReal.toReal_ofReal (h n))

end Stretched

/-- Equivalence with stretched exponential decay as usually written. -/
theorem stretched_iff {u w : I → ℝ} {f : I → ℝ≥0∞} :
    Stretched u w f ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ Q : Growth, ∀ i, Q |u i| ≤ w i →
      f i ≤ ENNReal.ofReal (Real.exp (-(w i ^ δ))) := by
  constructor
  · rintro ⟨Q, h⟩
    obtain ⟨n, hn⟩ := Q.power
    have pos : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
    refine ⟨_, inv_pos.mpr pos, (3^n + Growth.id) ^ (n+1), fun i hi ↦ ?_⟩
    rw [Growth.pow_apply, Growth.add_apply, Growth.pow_apply, Growth.ofNat_apply,
      Growth.id_apply, max_eq_right (abs_nonneg _)] at hi
    let t := w i ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)
    have hw : 0 ≤ w i := le_trans (by positivity) hi
    have le : 3^n + |u i| ≤ t := by
      apply (Real.le_rpow_inv_iff_of_pos (by positivity) hw pos).mpr
      simpa only [Real.rpow_natCast] using hi
    have ht : 3^n ≤ t := le_trans (le_add_of_nonneg_right (abs_nonneg _)) le
    have t1 : 1 ≤ t := le_trans (one_le_pow₀ (by norm_num)) ht
    refine h i t t1 ((le_add_of_nonneg_left (by positivity)).trans le) ?_
    calc
      _ ≤ (2+t)^n := hn _ (zero_le_one.trans t1)
      _ ≤ (3*t)^n := by gcongr; linarith
      _ ≤ t^(n+1) := by rw [mul_pow, pow_succ']; gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast hw, inv_mul_cancel₀ pos.ne', Real.rpow_one]
  · rintro ⟨δ, hδ, Q, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨Q + Growth.id ^ n, fun i t ht hu hi ↦ ?_⟩
    have t0 := zero_le_one.trans ht
    rw [Growth.add_apply, Growth.pow_apply, Growth.id_apply, max_eq_right t0] at hi
    have a : Q |u i| ≤ w i :=
      (Q.mono hu).trans ((le_add_of_nonneg_right (by positivity)).trans hi)
    have b : t^n ≤ w i := (le_add_of_nonneg_left (Q.nonneg _)).trans hi
    apply (h i a).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc
      _ ≤ t ^ ((n:ℝ) * δ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht ((div_le_iff₀ hδ).mp hn.le)
      _ ≤ _ := by rw [Real.rpow_natCast_mul t0]; gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
