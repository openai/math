module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Duration
public import OAI.NumberTheory.Langlands.BlochKato.TP.Far

/-!
# Pixel: far pitch split

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Studio


variable {F G : Profile K} {v : Place ℚ} {c d h k : ℝ}

lemma dual_pos {z : TimeGroup K} (u : 0 < F.dual z) : 0 < F z⁻¹ := by
  rwa [Profile.dual_apply,div_pos_iff_of_pos_right (scale_pos _)] at u

lemma scale_dual_le {a b : TimeGroup K} (h : scale a ≤ scale b) :
    scale a * F.dual b ≤ F b⁻¹ := by
  rw [Profile.dual_apply, ← mul_div_assoc]
  exact (div_le_iff₀' (scale_pos b)).mpr (mul_le_mul_of_nonneg_right h (F.nonneg _))

private lemma Resonant.of_grid {m t : ℝ} (g : t ∈ grid v.period)
    (s : |m-t| ≤ 1/2) : Resonant m v := by
  rcases v.period_nonneg.eq_or_lt with h|h
  · exact .inl h.symm
  rw [grid_pos h] at g
  obtain ⟨n,rfl⟩ := g
  exact .inr ⟨n,s⟩

private lemma Resonant.bound {m : ℝ} (e : 2 ≤ m) (r : Resonant m v) :
    v.period ≤ 2*m := by
  rcases v.period_nonneg.eq_or_lt with p|p
  · linarith
  obtain ⟨n,s⟩ := r.resolve_left p.ne'
  rw [abs_le] at s
  have hp : 0 < n*v.period := by linarith [s.2]
  have := grid_dist p (by rw [grid_pos p]; exact ⟨n,rfl⟩) hp.ne'
  rw [abs_of_pos hp] at this
  linarith [s.1]


section
variable (f : Span F (c-1/4) (c+1/4) h) (g : Span G (d-1/4) (d+1/4) k)
include f g

private lemma near {a z} (u : 0 < F.dual a) (w : 0 < G.dual (a*z)) :
    |c-d-z.1.toAdd| ≤ 1/2 := by
  obtain ⟨fl,fu⟩ := f.support _ (dual_pos u)
  obtain ⟨gl,gu⟩ := g.support _ (dual_pos w)
  simp at fl fu gl gu
  rw [abs_le]
  constructor <;> linarith

private lemma far_dry (e : 2 ≤ c-d) : Dry F.dual G.dual := by
  intro a u w
  have := (abs_le.mp (near f g (z := 1) u (by simpa))).2
  change c-d-0 ≤ _ at this
  linarith


variable [ContactMarginal K]

private lemma far_bill {t : Pin} (e : 2 ≤ c-d)
    (p : ∀ x : PinPoint, Resonant (c-d) x.rational → 20 * (c-d) * max h k ≤ t x) :
    PairBill F.dual G.dual t := by
  intro x
  by_cases r : Resonant (c-d) x.rational
  swap
  · refine (SealAt.miss (fun a z hz u w => r ?_)).shield
    exact Resonant.of_grid (x.hasPeriod.mem_grid ⟨z,hz⟩)
      (near f g (pos_of_mul_pos_right u (by simp)) (pos_of_mul_pos_right w (by simp)))
  have n : 0 ≤ max h k := f.height.trans (le_max_left ..)
  have cost : 2*(1 + x.rational.period)*(2 * max h k) ≤ 20 * (c-d) * max h k := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [r.bound e]) n
  refine (ShieldAt.far (b := c-d-1/2) (by linarith) (by norm_num) (by positivity)
    ?_).increase (cost.trans (p x.pinPoint r))
  intro a z _ u w
  obtain ⟨s,b⟩ := abs_le.mp (near f g (pos_of_mul_pos_right u (by simp))
    (pos_of_mul_pos_right w (by simp)))
  refine ⟨⟨by linarith,by linarith⟩,?_⟩

  have le : scale a ≤ scale (a*z) := by
    rw [scale_mul]
    exact le_mul_of_one_le_right (scale_pos a).le (one_le_exp (by linarith))
  change scale a * max (2 * F.dual a) (2 * G.dual (a*z)) ≤ _
  rw [← mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_max_of_nonneg _ _ (scale_pos a).le]
  exact max_le_max ((scale_dual_le le_rfl).trans (f.upper _))
    ((scale_dual_le le).trans (g.upper _))

end

lemma wind [ContactMarginal K] {i j : ℕ} {p q : Seam K} {t : Pin} (ij : i ≠ j)
    (fp : Span p (c-1/4) (c+1/4) h) (gq : Span q (d-1/4) (d+1/4) k)
    (e : 2 ≤ c-d) (n : 0 ≤ t)
    (z : ∀ x : PinPoint, Resonant (c-d) x.rational → 20 * (c-d) * max h k ≤ t x) :
    Eligible (seam i j p) (seam i j q) (mark i (Pole.pin K t)) := by
  obtain ⟨_,f,h⟩ := fp.print
  obtain ⟨_,g,k⟩ := gq.print
  rw [← p.seam_flip,← q.seam_flip]
  exact eligible_bill ij.symm f.dual g.dual (far_dry h k e) n (far_bill h k e z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
