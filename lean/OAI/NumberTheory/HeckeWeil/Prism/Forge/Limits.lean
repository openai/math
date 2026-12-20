module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Analytic step: volume as renormalized hub asymptote. -/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

lemma falls {f : ℝ → ℝ} (h : ∀ x y {t : ℝ}, t ∈ Set.Icc 0 1 →
    f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y)
    (c : ℝ) (b : ∀ᶠ x in atTop, f x ≤ c) : Antitone f := by
  intro x y hxy
  obtain rfl | l := hxy.eq_or_lt
  · exact le_rfl
  let t z := (y - x) / (z - x)
  have lim : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right
    _ (-x) tendsto_id)
  have lim' : Tendsto (fun z => (1 - t z) * f x + t z * c) atTop (𝓝 (f x)) := by
    simpa using ((lim.const_sub 1).mul_const (f x)).add (lim.mul_const c)
  refine ge_of_tendsto lim' ?_
  filter_upwards [eventually_gt_atTop y, b] with z l' bz
  have pos : 0 < z - x := sub_pos.mpr (l.trans l')
  have ht : t z ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (by linarith) pos.le, (div_le_iff₀ pos).mpr (by linarith)⟩
  have e : (1 - t z) * x + t z * z = y := by dsimp [t]; field_simp; ring
  exact (e ▸ h x z ht).trans (by gcongr)

lemma ray_deriv {f : ℝ → ℝ} {d} (h : HasDerivAt f d 0) :
    Tendsto (fun t : ℝ => t * (f t⁻¹ - f 0)) atTop (𝓝 d) := by
  simpa [Function.comp_def] using h.tendsto_slope_zero.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))

/-- Centered for row scores w. -/
def massFee (P : Price Site T) (F : Packet K R) (m w : R → ℝ) (J : ℝ) : ℝ :=
  F.fee P J (fun i => J * Real.log (m i) + w i) - ∑ᶠ i, m i * w i

variable [Finite R] [Nonempty R] [Quiet T] [SaleAPI] [Price.ScoreRules] [WidthAPI]

lemma spool_limit (hm : Gibbs m) (w : R → ℝ) :
    Tendsto (massFee P (spool K R) m w) atTop (𝓝 0) := by
  cases nonempty_fintype R
  let f t := ∑ i, m i * Real.exp (t * w i)
  have hf : HasDerivAt f (∑ i, m i * w i) 0 := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)).exp.const_mul (m i)
  have z : f 0 = 1 := by simp [f, hm.sum]
  have lim := (ray_deriv (hf.log (by simp [z]))).sub_const (∑ i, m i * w i)
  simp only [z, Real.log_one, sub_zero, div_one, sub_self] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [massFee, fee_spool ht, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by
    rw [add_div, mul_div_cancel_left₀ _ ht.ne', Real.exp_add, Real.exp_log (hm.pos i),
      inv_mul_eq_div]

lemma massFee_bound (h : F.Stock T) (hm : Gibbs m) :
    ∃ C, ∀ (P : Price Site T) w, ∀ᶠ J in atTop, |massFee P F m w J| ≤ C := by
  obtain ⟨a, ha⟩ := cash_bound h spool_stock
  obtain ⟨b, hb⟩ := cash_bound spool_stock h
  refine ⟨max a b + 1, fun P w => ?_⟩
  filter_upwards [(spool_limit (P := P) hm w).eventually
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))]
    with J ⟨j₁, j₂⟩
  have xa := fee_cash h spool_stock (ha P) J (fun i => J * Real.log (m i) + w i)
  have xb := fee_cash spool_stock h (hb P) J (fun i => J * Real.log (m i) + w i)
  unfold massFee at *
  exact abs_le.mpr ⟨by linarith [le_max_right a b], by linarith [le_max_left a b]⟩

lemma massFee_chord (h : F.Stock T)
    (J L : ℝ) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u v w : R → ℝ}
    (e : ∀ i, w i = (1 - t) * u i + t * v i) :
    massFee P F m w ((1 - t) * J + t * L) ≤
      (1 - t) * massFee P F m u J + t * massFee P F m v L := by
  have e' := fee_chord (P := P) (Moves.const F) ht h h h J L
    (w := fun i => ((1 - t) * J + t * L) * Real.log (m i) + w i)
    (u := fun i => J * Real.log (m i) + u i)
    (v := fun i => L * Real.log (m i) + v i) (fun i => by rw [e]; ring)
  have avg : ∑ᶠ i, m i * w i = (1 - t) * (∑ᶠ i, m i * u i) + t * (∑ᶠ i, m i * v i) := by
    cases nonempty_fintype R
    simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
  unfold massFee
  linarith

lemma falls_massFee (h : F.Stock T) (hm : Gibbs m) (w : R → ℝ) :
    Antitone (massFee P F m w) := by
  obtain ⟨C, hC⟩ := massFee_bound h hm
  exact falls (fun _ _ _ ht => massFee_chord h _ _ ht (fun _ => by ring))
    C ((hC P w).mono (fun _ h => (le_abs_self _).trans h))

lemma massFee_limit (h : F.Stock T) (hm : Gibbs m) (w : R → ℝ) :
    Tendsto (massFee P F m w) atTop (𝓝 (F.book P m)) := by
  obtain ⟨C, hC⟩ := massFee_bound h hm
  let f w := ⨅ J, massFee P F m w J
  have lim w : Tendsto (massFee P F m w) atTop (𝓝 (f w)) := by
    have a := falls_massFee (P := P) h hm w
    refine tendsto_atTop_ciInf a ⟨-C, ?_⟩
    rintro _ ⟨J, rfl⟩
    obtain ⟨L, hL, l⟩ := ((hC P w).and (eventually_ge_atTop J)).exists
    exact (abs_le.mp hL).1.trans (a l)
  have fw u v : f u ≤ f v := by
    let w (t : ℝ) := fun i => (1 - t) * v i + t * u i
    have a : Antitone (fun t => f (w t)) := by
      refine falls ?_ C (Eventually.of_forall fun t => le_of_tendsto (lim (w t))
        ((hC P _).mono fun _ h => (abs_le.mp h).2))
      intro x y t ht
      refine le_of_tendsto_of_tendsto' (lim _)
        (((lim _).const_mul _).add ((lim _).const_mul _)) fun J => ?_
      simpa only [show (1 - t) * J + t * J = J by ring] using
        massFee_chord (P := P) (m := m) h J J ht (u := w x) (v := w y)
          (w := w ((1 - t) * x + t * y)) (fun _ => by dsimp [w]; ring)
    simpa [w] using a zero_le_one
  have e : F.book P m = f 0 := by
    rw [book, ← (lim 0).limUnder_eq]
    congr 1
    funext
    simp [massFee, normFee]
  rw [e, (fw 0 w).antisymm (fw w 0)]
  exact lim _

lemma book_score (h : F.Stock T) (hm : Gibbs m) (w : R → ℝ) :
    Tendsto (fun J => F.fee P J fun i => J * Real.log (m i) + w i)
      atTop (𝓝 (F.book P m + ∑ᶠ i, m i * w i)) := by
  refine ((massFee_limit h hm w).add_const _).congr fun _ => sub_add_cancel _ _

lemma book_limit (h : F.Stock T) (hm : Gibbs m) :
    Tendsto (F.normFee P m) atTop (𝓝 (F.book P m)) := by
  unfold normFee
  simpa using book_score (P := P) h hm 0

lemma book_le (h : F.Stock T) (hm : Gibbs m) (J) :
    F.book P m ≤ F.normFee P m J := by
  apply le_of_tendsto (massFee_limit h hm 0)
  filter_upwards [eventually_ge_atTop J] with L l
  exact (falls_massFee h hm _ l).trans_eq (by simp [massFee, normFee])

lemma book_bounded (h : F.Stock T) (hm : Gibbs m) :
    OAI.NumberTheory.HeckeWeil.T.Bounded (fun P : Price Site T => F.book P m) := by
  obtain ⟨C, hC⟩ := massFee_bound h hm
  exact ⟨C, fun P => le_of_tendsto (massFee_limit h hm 0).abs (hC P 0)⟩

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
