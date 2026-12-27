module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Music.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core
import OAI.NumberTheory.BirchSwinnertonDyer.Variation
import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Polarizing prime sums on finite-dimensional balls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate

variable {I : Type} [Fintype I] (X : I → Voice)

def duet (U V : Voice) : Table :=
  fun p => tones U.D p 1 * conj (tones V.D p 1) / q p

def chord (u v : I → ℂ) : Table :=
  fun p => truth X u p * conj (truth X v p)

lemma chord_expand (u v : I → ℂ) (p) :
    chord X u v p = ∑ i, ∑ j, u i * conj (v j) * duet (X i) (X j) p := by
  rw [chord, truth, truth, map_div₀, div_mul_div_comm,
    Complex.conj_ofReal, ← Complex.ofReal_mul, mul_self_sqrt (q_pos p).le, Complex.ofReal_natCast,
    tone, tone, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_div, map_mul, duet]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma chord_patch (u v : I → ℂ) :
    chord X (patch X u) (patch X v) = chord X u v := by
  funext p; simp [chord, truth, tone_patch]

namespace Ticket

variable {R a b m : ℝ} {g : ℝ → ℝ} {ε : ℝ}

lemma duet_run (t : Ticket a b g m) (U V : Voice) :
    Tendsto (fun R => run R a b g (duet U V)) atTop (𝓝 ((multiplicity U V : ℂ) * m)) := by
  obtain ⟨_, h⟩ := Trace.Moment.projected_rate _ _ _ _ _ _ U.av V.av U.idem V.idem U.proj V.proj
  exact t.runs h

lemma inner (u v : I → ℂ) :
    run R a b g (chord X u v) - pairing X u v * m = ∑ i, ∑ j, u i * conj (v j) *
      (run R a b g (duet (X i) (X j)) - multiplicity (X i) (X j) * (m : ℂ)) := by
  rw [run, pairing]
  simp_rw [chord_expand, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [run, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · simp_rw [mul_assoc]

lemma chord_run (t : Ticket a b g m) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u v, ‖run R a b g (chord X u v) - pairing X u v * m‖ ≤
      ε * h X u * h X v := by
  obtain ⟨C, c, bd⟩ := patch_bound X
  have near (i j : I) := Metric.tendsto_nhds.mp (t.duet_run (X i) (X j)) (ε / C^2) (by positivity)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (near i)] with R r u v
  rw [← chord_patch, ← pairing_patch_left X u, ← pairing_patch_right X _ v, inner]
  simp only [dist_eq_norm] at r
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ i, ∑ j, ‖patch X u i‖ * ‖patch X v j‖ * (ε/C^2) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (r i j).le (by positivity)
    _ ≤ (C * h X u) * (C * h X v) * (ε/C^2) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (bd u) (bd v) (by positivity) (mul_nonneg c.le (h_nonneg ..))) (by positivity)
    _ = _ := by field_simp

end Ticket

lemma paired_accuracy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u v, ‖paired R (truth X u) (truth X v) - pairing X u v‖ ≤
      ε * h X u * h X v := by
  filter_upwards [panel.chord_run X hε, L_tendsto.eventually (eventually_gt_atTop 0)] with R hr hl u v
  specialize hr u v
  rw [panel_eq hl, Complex.ofReal_one, mul_one] at hr
  exact hr

def dynamic (R : ℝ) (g : ℝ → ℝ) (u : I → ℂ) : ℝ :=
  ∑ p ∈ tray R 4 8, toll R p * g (pitch R p) * ‖truth X u p‖ ^ 2

lemma Ticket.dynamic_accuracy {g : ℝ → ℝ} {m ε : ℝ}
    (t : Ticket 4 8 g m) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u, |dynamic X R g u - h X u ^ 2 * m| ≤ ε * h X u ^ 2 := by
  filter_upwards [t.chord_run X hε] with R hr u
  specialize hr u u
  have e : run R 4 8 g (chord X u u) = dynamic X R g u := by
    simp [run, chord, dynamic, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, pairing_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, norm_eq_abs, mul_assoc, ← sq] at hr
  exact hr

open MeasureTheory

lemma flat : Ticket 4 8 (fun _ => 1) 24 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · exact (VariationBound.const _ _).bv
  · simp only [mul_one, integral_id]
    norm_num

def tent (x : ℝ) : ℝ := max (1 - |x-6|) 0

lemma peaked : Ticket 4 8 tent 6 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : VariationBound (fun x => x) (Icc (4:ℝ) 8) (8-4) :=
      MonotoneOn.variationBound (fun _ _ _ _ => id) (by norm_num)
        (fun _ h => h.1) (fun _ h => h.2)
    exact (((VariationBound.const _ _).sub
      (h.sub (VariationBound.const 6 _)).abs).sup (VariationBound.const _ _)).bv
  have T : Continuous tent := by unfold tent; fun_prop
  let f := fun x => x * tent x
  have h : Continuous f := continuous_id.mul T
  have eg (x : ℝ) : f x + f (12-x) = 12 * tent x := by
    unfold f tent
    rw [show 12-x-6 = -(x-6) by ring, abs_neg]
    ring
  have e := intervalIntegral.integral_comp_sub_left (a:=4) (b:=6) f 12
  norm_num only at e
  change (∫ x in (4:ℝ)..8, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable _ 6) (h.intervalIntegrable _ _), ← e,
    ← intervalIntegral.integral_add (h.intervalIntegrable _ _)
      ((show Continuous (fun x => f (12-x)) from h.comp
        (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  simp_rw [eg]
  have lo : EqOn tent (fun _ => 0) (uIcc 4 5) := by
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    exact max_eq_right (by linarith [hx.2, neg_le_abs (x-6)])
  have hi : EqOn tent (fun x => x-5) (uIcc 5 6) := by
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    rw [tent, abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
    ring
  rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (T.intervalIntegrable _ 5) (T.intervalIntegrable _ _),
    intervalIntegral.integral_congr lo, intervalIntegral.integral_congr hi,
    intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
  norm_num

end BSDSpec.Sonar.Trim.Center.Music

/-!
# Uniform square mass at proper powers
-/

namespace BSDSpec.Sonar.Trim.Center.Music

open Abelian Choir Filter Set Real
open scoped Topology ComplexConjugate

abbrev Site := FinitePrime ℚ
abbrev Cable := Site × ℕ

open BSD.Sonar

lemma prime_size (p : Site) : size q (p, 0) = q p := pow_one _

lemma size_pos (i : Cable) : 0 < (size q i : ℝ) := by
  rw [size, Nat.cast_pow]
  exact pow_pos (q_pos _) _

lemma size_inj : Function.Injective (size (q (K:=ℚ))) := by
  obtain ⟨e, h⟩ := rational_primes
  let τ := e.prodCongr (Equiv.refl ℕ)
  have he : size (q (K:=ℚ)) =
      Subtype.val ∘ Nat.Primes.prodNatEquiv ∘ τ.symm := by
    funext i
    obtain ⟨j, rfl⟩ := τ.surjective i
    dsimp only [Function.comp_apply]
    rw [size, τ.symm_apply_apply]
    change q (e j.1) ^ _ = _
    rw [h]
    rfl
  rw [he]
  exact Subtype.val_injective.comp (Nat.Primes.prodNatEquiv.injective.comp τ.symm.injective)

lemma q_inj : Function.Injective (q (K:=ℚ)) :=
  fun p p' h => Prod.mk.inj (size_inj (by rwa [prime_size p, prime_size p'])) |>.1

lemma range_q {n : ℕ} : n ∈ range (q (K:=ℚ)) ↔ n.Prime := by
  obtain ⟨e, h⟩ := rational_primes
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective p
    exact (h k).symm ▸ k.2
  · exact fun hn => ⟨_, h ⟨n, hn⟩⟩

lemma q_prime (p : Site) : (q p).Prime := range_q.mp ⟨_, rfl⟩

private def rent (p : Site) := (log (q p))^2 / (q p : ℝ)^2

private lemma rent_nonneg (p) : 0 ≤ rent p := by unfold rent; positivity

private lemma rent_summable : Summable rent := by
  have hs := (BSD.Sonar.band ℚ).summable_q (σ := 1.5) (by norm_num)
  refine (hs.mul_left 16).of_nonneg_of_le rent_nonneg fun p => ?_
  rw [rent, div_le_iff₀ (pow_pos (q_pos p) 2), mul_assoc, ← rpow_natCast (q p),
    ← rpow_add (q_pos p),
    rpow_def_of_pos (q_pos p)]
  set x := log (q p)
  have px : 0 < x := log_pos p
  calc
    _ ≤ (4 * exp (x/4)) ^ 2 :=
      pow_le_pow_left₀ px.le (by linarith [add_one_le_exp (x/4)]) 2
    _ = _ := by
      rw [mul_pow, sq (exp _), ← exp_add]
      ring_nf

/-- Bounding weights for proper powers. -/
@[no_expose] def feeAt (i : Cable) : ℝ :=
  2 * (rent i.1 * (1/2)^i.2)

lemma fee_nonneg (i) : 0 ≤ feeAt i := by
  have := rent_nonneg i.1
  unfold feeAt
  positivity

lemma fee_summable : Summable feeAt :=
  (rent_summable.mul_of_nonneg
    (summable_geometric_two) rent_nonneg
    (fun _ => pow_nonneg (by norm_num) _)).mul_left 2

lemma fee_leases (i : Cable) (hi : ¬ (size q i).Prime) :
    (log (q i.1))^2 / size q i ≤ feeAt i := by
  obtain ⟨p, _|k⟩ := i
  · exact (hi (prime_size p ▸ q_prime p)).elim
  have e : (size q (p, k+1) : ℝ) = (q p : ℝ)^2 * (q p : ℝ)^k := by
    simp [size, pow_add]; ring
  rw [e, ← div_div, div_eq_mul_inv _ ((q p : ℝ)^k)]
  calc
    _ ≤ rent p * ((2:ℝ)^k)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (q_two p) k)) (rent_nonneg p)
    _ = feeAt (p, k+1) := by simp [feeAt, pow_succ]; ring

variable {I : Type} [Fintype I] (X : I → Voice)

lemma tone_bound :
    ∃ C > (0 : ℝ), ∀ a (i : Cable),
      ‖tone X a i.1 (i.2+1)‖ ≤ C * h X a * sqrt (size q i) := by
  obtain ⟨B, hB, h⟩ := patch_bound X
  let d (j) : ℝ := ↑(2*(X j).A.dim)
  obtain ⟨D, bd⟩ := (finite_range d).bddAbove
  refine ⟨(1+|D|)*B, by positivity, fun a i => ?_⟩
  rw [← tone_patch, tone, mul_assoc (1+|D|), mul_comm (1+|D|), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h a) (by positivity))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, sqrt_size]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (((X j).av.wellTuned_proj (X j).idem (X j).proj i.1).norm_jet _).trans
    (mul_le_mul_of_nonneg_right ((show d j ≤ D from bd ⟨_, rfl⟩).trans
      (by linarith [le_abs_self D])) (by positivity))

lemma proper_bound :
    ∃ C > (0 : ℝ), ∀ a (i : Cable), ¬ (size q i).Prime →
      ‖atom q (tone X a) i‖ ^ 2 ≤ C * (h X a)^2 * feeAt i := by
  obtain ⟨C, c, b⟩ := tone_bound X
  refine ⟨C^2, by positivity, fun a i hi => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee_leases i hi) (by positivity))
  rw [atom, norm_div, norm_mul, norm_neg, Complex.norm_real, norm_of_nonneg (log_pos _).le,
    Complex.norm_natCast, div_pow, mul_pow]
  have hp := size_pos i
  calc
    _ ≤ _ * (C * h X a * sqrt (size q i))^2 / _ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (b a i) _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [mul_pow, sq_sqrt hp.le]; field_simp

def broadcast (a : I → ℂ) : ℕ → ℂ :=
  Function.extend (size q) (atom q (tone X a)) (fun _ => 0)

lemma broadcast_size (a) (i : Cable) :
    broadcast X a (size q i) = atom q (tone X a) i :=
  size_inj.extend_apply ..

lemma broadcast_out (a) {n} (hn : n ∉ range (size (q (K:=ℚ)))) :
    broadcast X a n = 0 :=
  Function.extend_apply' _ (fun _ => 0) n hn

lemma broadcast_q (a) (p : Site) :
    broadcast X a (q p) =
      ↑(-log (q p) / sqrt (q p)) * truth X a p := by
  rw [← prime_size, broadcast_size, atom, prime_size, truth]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Nat.zero_add]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, mul_self_sqrt (q_pos p).le, Complex.ofReal_natCast]

lemma broadcast_proper :
    ∃ D ≥ (0 : ℝ), ∀ a (s : Finset ℕ), (∀ n ∈ s, ¬ n.Prime) →
      ∑ n ∈ s, ‖broadcast X a n‖ ^ 2 ≤ D * (h X a)^2 := by
  obtain ⟨C, c, b⟩ := proper_bound X
  refine ⟨C*(∑' i, feeAt i), mul_nonneg c.le (tsum_nonneg fee_nonneg), fun a s hs => ?_⟩
  rw [mul_right_comm, ← Finset.sum_preimage _ s size_inj.injOn _ (by
    intro n _ hn; rw [broadcast_out X a hn]; simp)]
  simp_rw [broadcast_size]
  refine le_trans (Finset.sum_le_sum fun i hi => b a i (hs _ (Finset.mem_preimage.mp hi))) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fee_summable.sum_le_tsum _ fun i _ => fee_nonneg i)
    (by positivity)

end BSDSpec.Sonar.Trim.Center.Music

end OAI.NumberTheory.BirchSwinnertonDyer
