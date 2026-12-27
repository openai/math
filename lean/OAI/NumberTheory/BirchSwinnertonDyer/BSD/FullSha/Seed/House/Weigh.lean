module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.HouseAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth.VectorGrowth

/-!
# Size estimates above the line
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


namespace Seed

open Pole Pole.VectorGrowth

namespace House

variable {ι : Type} [Fintype ι]

lemma width {C : ℝ} {v : ι → Qbar} (hv : v ≠ 0) (h : ∀ i, House C (v i)) :
    (vecGrowth v).width ≤ C := by
  simpa [isPin_H.pin_eq] using width_le_width (vecGrowth_le hv h)

lemma eigen {M : ι → ι → Qbar} {C : ℝ} (h : ∀ i j, House C (M i j))
    {v : ι → Qbar} (hv : v ≠ 0) {x : Qbar}
    (he : ∀ i, x * v i = ∑ j, M i j * v j) :
    House (C + Real.log (Fintype.card ι)) x := by
  intro u
  obtain ⟨i, hi⟩ := vecGrowth_attain hv u
  have g := Pole.Fits.sum (s := Finset.univ) (fun j _ =>
    Pole.Fits.mul (h i j) (vecGrowth_fits v j)) u
  rw [← he, map_mul, ← hi, add_right_comm, ← add_smul, add_apply, Real.exp_add] at g
  exact le_of_mul_le_mul_right g (Real.exp_pos _)


lemma integer (v : ι → Qbar) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ C, ∀ i, House C (d * v i) := by
  choose m hm h using fun i =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic (v i))).exists_integral_multiple
  let d := ∏ i, m i
  have hd (i) : IsIntegral ℤ (d * v i) := by
    obtain ⟨a, e⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    change d = _ at e
    rw [← zsmul_eq_mul, e, mul_comm, mul_smul]
    exact (h i).smul _
  choose c hc using fun i => exists_of_integral (hd i)
  obtain ⟨C, hC⟩ := Finite.exists_le c
  exact ⟨d, Finset.prod_ne_zero_iff.mpr (fun _ _ => hm _), C, fun i => (hc i).mono (hC i)⟩

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

lemma polynomial (a : R →+* Qbar) (p : ι → R[X]) :
    ∃ (d : ℤ) (C D : ℝ), d ≠ 0 ∧ ∀ {B : ℝ}, 0 ≤ B →
      ∀ {v}, House B v → ∀ i, House (C + D*B) (d * eval₂RingHom a v (p i)) := by
  obtain ⟨m, hm⟩ := Finite.exists_le (fun i => (p i).natDegree)
  let n := m+1
  obtain ⟨d, hd, c, hc⟩ := integer (fun z : ι × Fin n => a ((p z.1).coeff z.2.val))
  refine ⟨d, c + Real.log (Finset.range n).card, n, hd, ?_⟩
  intro B hB v hv i
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hm i)), Finset.mul_sum, add_right_comm]
  apply sum
  intro j hj
  rw [← mul_assoc]
  have hj : j < n := Finset.mem_range.mp hj
  exact (hc (i, ⟨j, hj⟩)).mul ((hv.pow j).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hB))


/-- On a finite cover of a line, bound coordinate sizes in terms of the parameter. -/
lemma on_line (a : R →+* Qbar) {f : R[X] →+* S} (hf : f.Finite)
    (z : ι → S) :
    ∃ (d : ℤ) (C D : ℝ), d ≠ 0 ∧ ∀ {B : ℝ}, 0 ≤ B →
      ∀ {v}, House B v → ∀ e : S →+* Qbar, e.comp f = eval₂RingHom a v →
        ∀ k, House (C + D*B) (d * e (z k)) := by
  let := f.toAlgebra
  have : Module.Finite R[X] S := hf
  obtain ⟨n, w, g⟩ := Module.Finite.exists_fin (R := R[X]) (M := S)
  choose p h using fun x : S => (Submodule.mem_span_range_iff_exists_fun _).mp
    (show x ∈ Submodule.span _ (Set.range w) by rw [g]; trivial)
  obtain ⟨d, C, D, hd, ha⟩ := polynomial a
    (fun s : ι × Fin n × Fin n => p (z s.1 * w s.2.1) s.2.2)
  refine ⟨d, C + Real.log (Fintype.card (Fin n)), D, hd, ?_⟩
  intro B hB v hv e he k
  have expand (x) : e x = ∑ j, eval₂RingHom a v (p x j) * e (w j) := by
    rw [← he]
    simpa only [Algebra.smul_def, map_sum, map_mul] using! congrArg e (h x).symm
  rw [add_right_comm]
  apply eigen (fun i j => ha hB hv (k, i, j)) (v := e ∘ w)
  · intro h0
    have hw (j) : e (w j) = 0 := congrFun h0 j
    simpa [hw] using expand 1
  · intro i
    rw [mul_assoc, Function.comp_apply, ← map_mul, expand, Finset.mul_sum]
    simp only [mul_assoc, Function.comp_apply]

end House
end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
