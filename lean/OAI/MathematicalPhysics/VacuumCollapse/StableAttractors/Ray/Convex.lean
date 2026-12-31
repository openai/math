module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Support

-- internal

/-!
# Quantitative strict convexity of null Hamiltonian

`future_iff_support`: the closed causal unit ball of spatial velocities is characterized by
support inequalities with offset `ham`. `ham_gap`: two-sided quadratic separation of the
Hamiltonian on the direction sphere from its supporting hyperplane. Constants uniform under
a mere `temporalSize` bound, by transfer from the dominance estimates in `Symbol`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

variable {n : ℕ} {g : Mat (n+1)} {v p : X n}

open Mat -- internal

lemma ham_support (hg : Temporal g) (hv : Future g dtCov (X.cons 1 v)) (p : X n) :
    p ⬝ᵥ v ≤ ham g 0 p := /-impl-/ by
  simpa only [X.tail_cons, X.cons_zero, mul_one] using tail_support hg p hv

lemma future_iff_support (hg : Temporal g) :
    Future g dtCov (X.cons 1 v) ↔ ∀ p, p ⬝ᵥ v ≤ ham g 0 p := /-impl-/ by
  refine ⟨ham_support hg, fun h => ⟨?_, by simp⟩⟩
  let w := v + g.shift
  let p := g.slice.mv w
  have b : p ⬝ᵥ w ≤ g.lapse * energy g 0 p := by
    simp only [w, dotProduct_add, ← le_sub_iff_add_le, dotProduct_comm p g.shift]
    exact h p
  have e := energy_sq (radicand_nonneg hg le_rfl p)
  rw [radicand, bil_eq_dot, add_zero] at e
  rw [show g.slice.inv.mv p = w from inv_mv_mv hg.slice_posDef.det w] at e
  rw [hg.bil, X.cons_zero, X.tail_cons, one_smul, bil_eq_dot, dotProduct_comm]
  change -(g.lapse^2)*1*1 + p ⬝ᵥ w ≤ 0
  linear_combination e + 2*b + sq_nonneg (energy g 0 p - g.lapse)

lemma ham_support_eq (hg : Temporal g) (hv : Future g dtCov (X.cons 1 v))
    (hp : p ≠ 0) :
    p ⬝ᵥ v = ham g 0 p ↔ v = speed g 0 p := /-impl-/ by
  have hr := (radicand_zero_pos hg).mpr hp
  refine ⟨fun h => ?_, by rintro rfl; rw [dot_speed hg hr, mul_zero, sub_zero]⟩
  have l := lightlike_vel hg hp
  obtain ⟨a, _, eq⟩ := hg.bil_eq_zero l.future hv l.ne (by
    rw [bil_test hg, X.tail_cons, X.cons_zero, h, mul_one, sub_self])
  have e : 1 = a * vel g 0 p 0 := congrFun eq 0
  rw [speed, clock_eq hg, ← eq_inv_of_mul_eq_one_left e.symm]
  simpa using congrArg X.tail eq

lemma ham_gap (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Mat (n+1), Temporal g → temporalSize g ≤ M →
      ∀ p q : X n, len p = 1 → len q = 1 →
        let r := ham g 0 p - fderiv ℝ (ham g 0) q p
        C⁻¹ * dist p q ^ 2 ≤ r ∧ r ≤ C * dist p q ^ 2 := /-impl-/ by
  apply Ev.const_iff.mp
  obtain ⟨C, hC, hC1⟩ := Gauge.Dom.exists_big Gauge.ordinary
  have hpos : Ev (0 < C) := by evt [hC1] with h; exact zero_lt_one.trans_le h
  refine Ev.exists_iff.mpr ⟨C, hpos.and ?_⟩
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro g hg hs p q hp hq
  have a : Gauge.ordinary.Adm g := ⟨hg, .of_temporalSize_le hs⟩
  obtain ⟨b, d⟩ := a.ham_gap (hp.and hq)
  evt [hg, hq, hpos, b.factor_big hC, d.factor_big hC] with hg hq hc hb hd
  have hr := (radicand_zero_pos hg).mpr (len_pos.mp (by rw [hq]; norm_num))
  have f : Future g dtCov (X.cons 1 (speed g 0 q)) := by
    rw [cons_speed hg hr]; exact (future_vel hg le_rfl q).smul (clock_pos hg hr).le
  have wn : 0 ≤ ham g 0 p - speed g 0 q ⬝ᵥ p :=
    sub_nonneg.mpr (by rw [dotProduct_comm]; exact ham_support hg f p)
  rw [speed_is_gradient hg hr]
  rw [inv_mul_le_iff₀ hc]
  simp only [Real.norm_eq_abs, abs_of_nonneg wn, abs_of_nonneg (sq_nonneg (dist p q)),
    abs_of_pos hc] at hb hd
  exact ⟨hd, hb⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
