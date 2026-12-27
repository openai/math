module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Page
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar Common Recovery.Contour
open Complex

variable [EC.HalfPlane] {A : Points ℚ} {E : EC ℚ} {m : ℂ → ℝ}

private lemma net (h : A.IsAV) (hg : gammaDegree A = 1) (hm : Marks A.euler m)
    (he : Completion A E.conductor E.page.G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ), 1 ≤ N → ∀ (y : ℝ), |y| ≤ Real.exp (2*N) →
      ∀ t : Finset ℝ, (∀ x ∈ t, |x-y| ≤ 1) → ∑ x ∈ t, |m (I*x)| ≤ C*N := by
  let M := ∑' i, ‖atom q (tones A.euler) i‖ * Real.exp (-1 * time q i)
  have st := page_sheet h he hm (marks_conj h h.isEuler hm)
  let b := Real.log E.conductor / 2 + Real.log 21 + M + 13
  refine ⟨2*(|b|+2), by positivity, ?_⟩
  intro N hN y hy t ht
  have z : 1/2 < ((1 : ℝ) + I*y).re := by norm_num
  obtain ⟨sum,le⟩ := st.density (N := E.conductor) y 1 (by norm_num) (M := M) (by
    rw [page_echo hg he z]
    have r := (radio h h.isEuler hm).toCarrier
    refine ((played h.wellTuned).derivative r _ z).norm_le_of_bounded
      (r.summable_atom (σ := 1) (by norm_num)).hasSum ?_
    intro i
    simp [norm_exp])
  have low := sum.sum_le_tsum t (fun i _ => mul_nonneg (st.nonneg _) (by positivity))
  have hi : Real.log (20+|y|) ≤ Real.log 21 + 2*N := calc
    _ ≤ Real.log (21*Real.exp (2*N)) := Real.log_le_log (by positivity)
      (by linarith [Real.add_one_le_exp (2*N)])
    _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  calc
    _ ≤ 2 * ∑ x ∈ t, m (I*x) * (1 / (1^2+(x-y)^2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [abs_of_nonneg (st.nonneg x)]
      field_simp
      have sq : (x-y)^2 ≤ 1 := by nlinarith [sq_abs (x-y), ht x hx, abs_nonneg (x-y)]
      nlinarith [st.nonneg x]
    _ ≤ 2*(b + 2*N) := by unfold b; linarith only [low,hi,(abs_le.mp le).2]
    _ ≤ _ := by nlinarith only [hN,abs_nonneg b,le_abs_self b]

open scoped Classical in
lemma trawl (h : A.IsAV) (hd : A.dim = 1) (hm : Marks A.euler m)
    (hl : ∀ z, m z ≠ 0 → z.re ≤ 0) : Cut.Bay m 1 0 := by
  obtain ⟨E,rfl⟩ := exists_curve h hd
  have hg : gammaDegree E.spec = 1 := by simp [gammaDegree, hd]
  obtain ⟨C,hC,le⟩ := net h hg hm (completion_page E)
  refine ⟨C+1, by positivity, ?_⟩
  intro N hN j s hs hs'
  rw [Real.rpow_one]
  simp only [Real.rpow_zero] at hs'
  rcases s.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · rw [Finset.sum_empty]; positivity
  let t := s.filter fun z => z.re = 0
  have line (z) (hz : z ∈ t) : I * (z.im:ℂ) = z := by
    apply Complex.ext <;> simp [(Finset.mem_filter.mp hz).2]
  have low : ∑ z ∈ t, |m z| ≤ C*N := by
    have l := le N hN w.im (hs w hw).2 (t.image im) (by
      simp only [Finset.mem_image, forall_exists_index, and_imp]
      rintro _ z hz rfl
      exact hs' z (Finset.mem_filter.mp hz).1 w hw)
    have inj : Set.LeftInvOn (fun x : ℝ => I*x) im t := fun _ => line _
    rw [Finset.sum_image inj.injOn] at l
    exact (Finset.sum_congr rfl fun z hz => by rw [line z hz]).le.trans l
  have high : ∑ z ∈ s with ¬z.re = 0, |m z| ≤ 1 := calc
    _ ≤ ∑ z ∈ s with ¬z.re = 0, if z = -(j : ℂ) then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hz,z0⟩ := Finset.mem_filter.mp hz
      rw [mark_off h (reflects_elliptic h hd) hm hl z0, hg]
      split
      · next he =>
        obtain ⟨n,rfl⟩ := he
        have p := (hs _ hz).1
        rw [neg_re, add_re, one_re, natCast_re, abs_neg, abs_of_nonneg (by positivity),
          Set.mem_Ico] at p
        have : n+1 = j := by
          have : j ≤ n+1 ∧ n+1 < j+1 := by exact_mod_cast p
          omega
        simp [← this]
      · simp; split <;> norm_num
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split <;> norm_num
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z => z.re = 0)]
  exact (add_le_add low high).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
