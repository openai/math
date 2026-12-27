module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Any bounded interval from one-sided limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {M : ℂ}
variable {a b : ℝ} {J : Set ℝ}

def saving (Z : ℝ) := 1 / U Z (maxBeta Z)

lemma u_two {Z : ℝ} (h : 0 ≤ Z) : 2 ≤ U Z (maxBeta Z) := by
  unfold U P maxBeta
  linarith [min_le_left (Z/2) 1]

lemma saving_pos {Z : ℝ} (h : 0 ≤ Z) : 0 < saving Z :=
  one_div_pos.mpr (by linarith [u_two h])

lemma saving_half {Z : ℝ} (h : 0 ≤ Z) : saving Z ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (u_two h)

private lemma lower_segment (g : GoodQ q) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ t ∈ Icc a b, ‖disc q c M (Icc a t) 1‖ ≤ D)
    (s : Set ℝ) (hs : IsLowerSet s) :
    ‖disc q c M (Icc a b ∩ s) 1‖ ≤ D := by
  let I := Icc a b ∩ s
  change ‖disc q c M I 1‖ ≤ D
  rcases I.eq_empty_or_nonempty with h | h
  · rwa [h, disc_empty, norm_zero]
  have := h.to_subtype
  have ord : I.OrdConnected := ordConnected_Icc.inter hs.ordConnected
  let J (t : I) := Icc a (t : ℝ)
  have sub (t : I) : J t ⊆ I := fun _ hu =>
    ⟨⟨hu.1, hu.2.trans t.property.1.2⟩, hs hu.2 t.property.2⟩
  have union : ⋃ t, J t = I :=
    Subset.antisymm (iUnion_subset sub) (fun u hu =>
      mem_iUnion.mpr ⟨⟨u,hu⟩,hu.1.1,le_rfl⟩)
  apply le_of_tendsto (f := fun t => ‖disc q c M (J t) 1‖) (x := atTop) _ (.of_forall
    (fun t => H t t.property.1))
  unfold disc
  apply Tendsto.norm
  apply Tendsto.sub
  · have hc : Clip I a b := ⟨ord, inter_subset_left⟩
    have eventually : ∀ᶠ t in atTop, ∀ v ∈ {v | log (q v) ∈ I}, log (q v) ∈ J t :=
      (hc.finite_pre g).eventually_all.mpr (fun v hv =>
        (eventually_ge_atTop (⟨_,hv⟩ : I)).mono (fun t ht => ⟨hv.1.1,ht⟩))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually] with t ht
    exact finsum_mem_congr (show {v | log (q v) ∈ I} = {v | log (q v) ∈ J t} from
      Subset.antisymm (fun v => ht v) (fun _ h => sub t h)) (fun _ _ => rfl)
  · apply Tendsto.const_mul
    simp only [Pi.one_apply, mul_one]
    have hi : IntegrableOn (fun x => (exp x : ℂ)) (⋃ t, J t) := by
      rw [union]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set inter_subset_left
    simpa only [union] using tendsto_setIntegral_of_monotone (s := J)
      (fun _ => measurableSet_Icc) (fun t u h => Icc_subset_Icc_right h) hi

private lemma full_segment (g : GoodQ q) {D : ℝ} (hD : 0 ≤ D)
    (H : ∀ t ∈ Icc a b, ‖disc q c M (Icc a t) 1‖ ≤ D) (h : Clip J a b) :
    ‖disc q c M J 1‖ ≤ 2 * D := by
  let s : Set ℝ := lowerClosure J
  let u : Set ℝ := upperClosure J
  let t := s ∩ uᶜ
  have hs : IsLowerSet s := LowerSet.lower _
  have ht : IsLowerSet t := hs.inter (UpperSet.upper _).compl
  have ms := hs.ordConnected.measurableSet
  have mt := ht.ordConnected.measurableSet
  have i : IntegrableOn (1 : ℝ → ℂ) (Icc a b) :=
    Continuous.integrableOn_Icc continuous_const
  have eq : J.indicator 1 = (fun x => s.indicator 1 x - t.indicator (1 : ℝ → ℂ) x) := by
    rw [show J = u ∩ s from h.ord.upperClosure_inter_lowerClosure.symm]
    ext1 x; by_cases hs : x ∈ s <;> by_cases hu : x ∈ u <;> simp [hs,hu,t,indicator]
  rw [← inter_eq_self_of_subset_right h.sub, ← disc_indicator h.ms, eq,
    Clip.icc.disc_sub g (i.indicator ms) (i.indicator mt), disc_indicator ms, disc_indicator mt,
    two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (lower_segment g hD H s hs) (lower_segment g hD H t ht))

lemma mass_icc (h : a ≤ b) :
    (∫ t in Icc a b, exp t) = exp b - exp a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h, integral_exp]

lemma intervals_raw (g : GoodQ q) {Z : ℝ} (r : Rate (aggregate q c) 0 0 M Z)
    {η : ℝ} (hη : η < saving Z) :
    ∃ C > (0 : ℝ), ∀ b J, Clip J (log 2) b →
      ‖disc q c M J 1‖ ≤ C * exp ((1-η)*b) := by
  obtain ⟨D,d,p⟩ := r.sharp.point _ (sub_pos.mpr hη)
  have he : 0 ≤ 1 - η := by linarith [saving_half r.Z_nonneg]
  refine ⟨2 * (D + ‖M * 2‖), by positivity, fun b J h => ?_⟩
  rw [mul_assoc]
  refine full_segment g (by positivity) ?_ h
  intro t ht
  have eq : disc q c M (Icc (log 2) t) 1 = S (aggregate q c) 0 M (exp t) + M * 2 := by
    have s : {v | log (q v) ∈ Icc (log 2) t} = {v | (q v : ℝ) ≤ exp t} := by
      ext v; simp [log_floor g, log_le_iff_le_exp (q_pos g v)]
    rw [disc,g.S,s]
    simp only [Pi.one_apply, mul_one, integral_complex_ofReal, mass_icc ht.1,
      exp_log (show (0:ℝ)<2 by norm_num), zero_add, rpow_one, div_one]
    push_cast
    ring
  rw [eq, add_mul]
  refine (norm_add_le ..).trans (add_le_add ((p _ ((log_le_iff_le_exp (by norm_num)).mp ht.1)).trans ?_)
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg he (logFloor.le.trans (ht.1.trans ht.2))))))
  rw [← exp_mul, show 0+1-1/U Z (maxBeta Z) + (saving Z - η) = 1-η by unfold saving; ring,
    mul_comm t]
  gcongr; exact ht.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
