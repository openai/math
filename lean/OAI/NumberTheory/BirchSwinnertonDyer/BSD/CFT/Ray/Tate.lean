module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GlobalWave

/-! Analytic continuation for finite-order Hecke characters. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter MeasureTheory Common
open scoped ComplexConjugate

namespace Ray

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Tate continuation with growth after pole clearing. -/
public theorem continuation (m : Ray K) : ∃ f, m.Continued f := by
  borelize (Classes K)
  let ν := Measure.haar (G:=Classes K)
  obtain ⟨T,c,p,h,_,v⟩ := Global.theta ν m
  let d (z : ℂ) := (z * (z-1)) ^ m.pole
  have rr : ∃ r : ℝ, (m.χ = 1 → 0 < r) ∧ (m.χ ≠ 1 → r = 0) ∧
      ∀ s : ℂ, 1 < s.re → d s * T.value s = d s * T.entire s + r := by
    by_cases e : m.χ = 1
    · obtain ⟨r,u,g⟩ := T.value_trivial (h.trans e)
      refine ⟨_,fun _ => u, fun n => (n e).elim, fun s hs => ?_⟩
      have nz : s * (s-1) ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hs)
        (sub_ne_zero.mpr (by rintro rfl; simp at hs))
      unfold d pole; rw [_root_.ite_eq_left e,pow_one,g s hs,mul_add,mul_div_cancel₀ _ nz]
    · exact ⟨0,fun j => (e j).elim, fun _ => rfl,
        fun s hs => by rw [T.value_nontrivial (by rwa [h]) s hs]; simp⟩
  obtain ⟨r,rt,rz,re⟩ := rr
  let f z := (c : ℂ)⁻¹ * (d z * T.entire z + r)
  have right (s : ℂ) (hs : 1 < s.re) : f s = d s * m.completed s := by
    unfold f
    rw [← re s hs,v s hs,mul_left_comm (d s),inv_mul_cancel_left₀ (by exact_mod_cast p.ne')]
  have triv (j : m.χ = 1) : T.ε = 1 := T.ε_triv (h.trans j)
  have fe (z) : T.ε * conj (f (1-conj z)) = f z := by
    have rs : T.ε * r = (r:ℂ) := by
      by_cases e : m.χ = 1
      · rw [triv e,one_mul]
      · simp [rz e]
    have ds : conj (d (1-conj z)) = d z := by
      simp [d]; ring
    unfold f
    rw [map_mul,map_inv₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,ds,
      mul_left_comm,mul_add T.ε,mul_left_comm T.ε,T.entire_fe,rs]
  refine ⟨f,right,?_,?_,?_,
    T.ε⁻¹, by rw [norm_inv,T.norm_ε,inv_one], fun j => by rw [triv j,inv_one],?_⟩
  · intro j
    simp [f,d,pole,j,p.ne', (rt j).ne']
  · unfold f d
    have := T.diff_entire
    fun_prop
  · obtain ⟨a,g⟩ := T.bound_entire
    let b := max 1 a
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have hci : 0 < ‖(c : ℂ)⁻¹‖ := by simp [p.ne']
    refine ⟨‖(c : ℂ)⁻¹‖ * (b + ‖(r : ℂ)‖), by positivity, fun z hz => ?_⟩
    have hd : ‖d z‖ ≤ (1 + ‖z‖)^2 := by
      unfold d pole
      split
      · rw [pow_one, norm_mul, sq]
        gcongr
        · linarith
        · exact (norm_sub_le ..).trans (by rw [norm_one, add_comm])
      · rw [pow_zero, norm_one]
        exact one_le_pow₀ (by linarith [norm_nonneg z])
    unfold f
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (norm_nonneg _)
    rw [norm_mul, add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by
      linarith [norm_nonneg z])))
    rw [mul_comm]
    exact mul_le_mul ((g z hz.1 hz.2).trans (le_max_right ..)) hd (norm_nonneg _) hb.le
  · intro z
    exact (eq_inv_mul_iff_mul_eq₀ (norm_pos_iff.mp (by rw [T.norm_ε]; simp))).mpr (fe z)

end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
