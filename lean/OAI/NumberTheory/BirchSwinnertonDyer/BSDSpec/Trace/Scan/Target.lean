module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Average accuracy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums Filter
open scoped Topology ComplexConjugate
open Recognition Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {p : Set ι} {z : ℂ}
variable {γ η x y Z : ℝ} {I : Set ℝ}
/-- Accuracy on prefixes and short intervals. -/
structure OnTarget (q : ι → ℕ) (p : Set ι) (γ : ℝ) (c : ι → ℂ) (z : ℂ) : Prop
    extends Wide q p γ where
  initial : Tendsto (fun x => average c (sample q p (Iic x))) atTop (𝓝 z)
  error (η δ : ℝ) : 0 < η → η < δ → δ < γ →
    ∃ C > (0:ℝ), ∀ᶠ x in atTop, ∀ y I, Window η x y I →
      ‖average c (sample q p I) - z‖ ≤ C * x ^ (η - δ)

lemma average_add (c c' : ι → ℂ) {s : Set ι} (h : s.Finite) :
    average (fun v => c v + c' v) s = average c s + average c' s := by
  rw [average, finsum_mem_add_distrib h, add_div]; rfl

lemma average_shift (c : ι → ℂ) (z : ℂ) {s : Set ι} (h : s.Finite) (hs : 0 < s.ncard) :
    ‖average c s - z‖ = ‖∑ᶠ v ∈ s, (c v - z)‖ / s.ncard := by
  rw [average, finsum_mem_sub_distrib _ _ h, finsum_mem_eq_finite_toFinset_sum (fun _ => z) h,
    Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ h,
    div_sub' (show (s.ncard : ℂ) ≠ 0 by exact_mod_cast hs.ne'),
    norm_div, Complex.norm_natCast]

namespace OnTarget

lemma centered (h : Wide q p (saving Z))
    (r : Rate (aggregate q (p.indicator (fun v => c v - z))) 0 0 0 Z) :
    OnTarget q p (saving Z) c z where
  toWide := h
  initial := by
    obtain ⟨η,hη,d⟩ := exists_between h.pos
    obtain ⟨C,hC,bd⟩ := intervals_unweight h.good r d
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun x => C / log 2 * x ^ (-η/2)) ?_ (fades _ (by linarith))
    filter_upwards [eventually_ge_atTop 2, h.present, h.many (show 1-η/2 < 1 by linarith)]
      with x hx hp hm
    have px : 0 < x := by linarith
    have b := bd (log 2) le_rfl (log x) _ Clip.icc
    have mov (v) : log (q v) ∈ Icc (log 2) (log x) ↔ (q v : ℝ) ∈ Iic x := by
      rw [mem_Icc, log_le_log_iff (q_pos h.good v) px, and_iff_right (log_floor h.good v)]
      rfl
    rw [sample_move mov, mul_comm (1-η), ← Real.rpow_def_of_pos px] at b
    rw [average_shift _ _ (sample_finite h.good bddAbove_Iic) hp,
      div_le_iff₀ (by positivity)]
    refine b.trans ?_
    rw [mul_div_right_comm, show 1-η = -η/2 + (1-η/2) by ring,
      Real.rpow_add px, ← mul_assoc]
    have := logFloor
    gcongr
  error η δ hη d hd := by
    obtain ⟨C,hC,bd⟩ := intervals_unweight h.good r hd
    obtain ⟨a,ha,b,_,e⟩ := h.size η hη (d.trans hd)
    refine ⟨C * 2^(1-δ) / a, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 2, h.present_short hη (d.trans hd), e] with x hx hp he y I w
    have px : 0 < x := by linarith
    have l := log_le_log (by norm_num) hx
    have lx := logFloor.trans_le l
    have u := bd _ l _ _ (clipWindow w px)
    have mov (v) : log (q v) ∈ exp ⁻¹' I ↔ (q v : ℝ) ∈ I := by
      rw [mem_preimage, exp_log (q_pos h.good v)]
    rw [sample_move mov, fee_exp px] at u
    rw [average_shift _ _ (sample_finite h.good (bddWindow w)) (hp y I w),
      div_le_iff₀ (Nat.cast_pos.mpr (hp y I w))]
    refine u.trans ?_
    calc
      _ = C * 2^(1-δ) / a * x^(η-δ) * (a * (x^(1-η) / log x)) := by
        rw [show x^(1-δ) = x^(η-δ) * x^(1-η) by rw [← Real.rpow_add px]; ring_nf]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_trans (by gcongr; exact w.1) (he y I w).1) (by positivity)

lemma of_rate {r : ℝ} (g : GoodQ q) (hr : 0 < r)
    (hrate : Rate (aggregate q (p.indicator 1)) 0 0 r Z)
    (hc : Rate (aggregate q (p.indicator c)) 0 0 (z*r) Z) :
    OnTarget q p (saving Z) c z := by
  apply centered (wide g hr hrate)
  have rz : Rate (aggregate q (p.indicator (fun _ => -z))) 0 0 (-z*r) Z := by
    refine hrate.smul_aggregate (-z) (.of_forall fun v => ?_)
    by_cases hv : v ∈ p <;> simp [hv]
  have eq : z*r + -z*r = 0 := by ring
  exact eq ▸ g.rate_add hc rz (.of_forall fun v => by
    by_cases hv : v ∈ p <;> simp [hv, sub_eq_add_neg])

variable {c' : ι → ℂ} {z' : ℂ}

lemma add (h : OnTarget q p γ c z) (h' : OnTarget q p γ c' z') :
    OnTarget q p γ (fun v => c v + c' v) (z+z') where
  toWide := h.toWide
  initial := (h.initial.add h'.initial).congr
    (fun _ => (average_add _ _ (sample_finite h.good bddAbove_Iic)).symm)
  error η δ hη d hd := by
    obtain ⟨C,hC,e⟩ := h.error η δ hη d hd
    obtain ⟨C',hC',e'⟩ := h'.error η δ hη d hd
    refine ⟨C+C', by positivity, ?_⟩
    filter_upwards [e,e'] with x he he' y I w
    rw [average_add _ _ (sample_finite h.good (bddWindow w)), add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (he y I w) (he' y I w))

lemma neg (h : OnTarget q p γ c z) : OnTarget q p γ (fun v => -c v) (-z) := by
  have eq (s) : average (fun v => -c v) s = -average c s := by
    rw [show (fun v => -c v) = (fun v => -1 * c v) by ext1; rw [neg_one_mul],
      average, average, ← mul_finsum_mem, neg_one_mul, neg_div]
  refine ⟨h.toWide,h.initial.neg.congr (fun _ => (eq _).symm),fun η δ hη d hd => ?_⟩
  simpa only [eq, ← neg_sub', norm_neg] using h.error η δ hη d hd

private lemma faint (h : Wide q p γ) (hc : Tendsto c cofinite (𝓝 0)) :
    Tendsto (fun x => average c (sample q p (Iic x))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,d⟩ := exists_between hε
  have tail : ∀ᶠ v in cofinite, ‖c v‖ ≤ δ := by
    simpa using hc.norm.eventually (ge_mem_nhds (by simpa using hδ))
  let A := (eventually_cofinite.mp tail).toFinset
  let C := ∑ v ∈ A, ‖c v‖
  filter_upwards [h.present, h.grows.eventually (eventually_gt_atTop (C/(ε-δ)))]
    with x hp hx
  have fin := sample_finite (p := p) h.good (bddAbove_Iic (a := x))
  rw [dist_zero_right, average, norm_div, Complex.norm_natCast,
    div_lt_iff₀ (Nat.cast_pos.mpr hp), finsum_mem_eq_finite_toFinset_sum _ fin]
  set S := fin.toFinset
  classical
  calc
    _ ≤ ∑ v ∈ S, ‖c v‖ := norm_sum_le ..
    _ = (∑ v ∈ S \ A, ‖c v‖) + (∑ v ∈ S ∩ A, ‖c v‖) :=
      by
        rw [show S \ A = S \ (S ∩ A) by ext; simp,
          Finset.sum_sdiff Finset.inter_subset_left]
    _ ≤ (∑ _v ∈ S \ A, δ) + C :=
      add_le_add (Finset.sum_le_sum (fun v hv => by
        by_contra hn
        exact (Finset.mem_sdiff.mp hv).2 ((eventually_cofinite.mp tail).mem_toFinset.mpr hn)))
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity))
    _ ≤ (sample q p (Iic x)).ncard * δ + C := by
      rw [Finset.sum_const,nsmul_eq_mul,ncard_eq_toFinset_card _ fin]
      gcongr
      exact Finset.sdiff_subset
    _ < _ := by linarith [(div_lt_iff₀ (sub_pos.mpr d)).mp hx]

private lemma of_small (h : Wide q p γ) (d : γ ≤ 1/2)
    {C : ℝ} (hc : 0 < C) (e : ∀ v, ‖c v‖ ≤ C * (q v : ℝ)^(-(1/2:ℝ))) :
    OnTarget q p γ c 0 where
  toWide := h
  initial := by
    have tq : Tendsto (fun v => (q v : ℝ)) cofinite atTop :=
      tendsto_atTop.mpr (fun a => eventually_cofinite.mpr ((q_finite h.good a).subset
        (fun _ h => le_of_not_ge h)))
    exact faint h (squeeze_zero_norm e ((fades C (by norm_num)).comp tq))
  error η δ hη ed hd := by
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_ge_atTop 1,h.present_short hη (ed.trans hd)] with x hx hp y I w
    have fin := sample_finite (p := p) h.good (bddWindow w)
    rw [sub_zero, average, norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (hp y I w)),
      finsum_mem_eq_finite_toFinset_sum _ fin, ncard_eq_toFinset_card _ fin,
      mul_comm (_ * _), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun v hv => (e v).trans ?_))
    have l := (boundWindow w (fin.mem_toFinset.mp hv).2).1
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by linarith) l
      (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))) hc.le

lemma close (h : OnTarget q p γ c z) (d : γ ≤ 1/2)
    {C : ℝ} (hc : 0 < C) (e : ∀ v, ‖c' v - c v‖ ≤ C * (q v : ℝ)^(-(1/2:ℝ))) :
    OnTarget q p γ c' z := by
  simpa using h.add (of_small h.toWide d hc (c := fun v => c' v - c v) e)

lemma near (h : OnTarget q p γ c z) (hη : 0 < η) (he : η < γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y I, Window η x y I → ‖average c (sample q p I) - z‖ < ε := by
  obtain ⟨δ,d,hd⟩ := exists_between he
  obtain ⟨C,_,e⟩ := h.error η δ hη d hd
  filter_upwards [e, (fades C (sub_neg.mpr d)).eventually (gt_mem_nhds hε)] with x hx ht y I w
  exact (hx y I w).trans_lt ht

lemma score (h : OnTarget q p γ c z) (hz : ∃ n : ℤ, z = n) : Score q p γ c z where
  positive := h.pos
  finite _ := sample_finite h.good bddAbove_Iic
  target_integer := hz
  initial := h.initial
  size := h.size
  error η ε hη he hε := by
    obtain ⟨δ,d,hd⟩ := exists_between (max_lt he (sub_lt_self γ hε))
    obtain ⟨d₁,d₂⟩ := max_lt_iff.mp d
    obtain ⟨C,hC,e⟩ := h.error η δ hη d₁ hd
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop 1,e] with x hx hw y I w
    exact (hw y I w).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC.le)
  rounds η hη he := by
    obtain ⟨m,rfl⟩ := hz
    filter_upwards [h.near hη he (show (0:ℝ) < 1/2 by norm_num)] with x hx y I w n
    have h₁ := hx y I w
    refine ⟨fun h₂ => ?_,fun eq => eq ▸ h₁⟩
    have lt : ‖(m : ℂ) - n‖ < 1 := by
      rw [norm_sub_rev] at h₁
      exact (norm_sub_le_norm_sub_add_norm_sub (m : ℂ) (average c (sample q p I)) _).trans_lt (by
        linarith)
    rw [← Int.cast_sub, Complex.norm_intCast] at lt
    have hmn : |m-n| < 1 := by exact_mod_cast lt
    rw [abs_lt] at hmn
    rw [show m = n by omega]

end OnTarget

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
