module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Far

/-! Analytic contradiction if all high character conjugates vanish. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular UpperHalfPlane Filter Auto CongruenceSubgroup Topology

private lemma low {P : ℍ → Prop} (e : ∀ᶠ z in cuspFilter (0:ℚ), P z)
    {x : ℝ} (hx : 0 < x) : ∃ y, ∃ hy : 0 < y, y ≤ x ∧ P (point y hy) := by
  rw [← GQ.rot_infty, cuspFilter_eq, eventually_map, GQ.rot, GQ.real_int] at e
  obtain ⟨A,hA⟩ := (atImInfty_mem _).mp e
  let z := max A x⁻¹
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < x⁻¹) (le_max_right ..)
  have g : ModularGroup.S • point z hz = point z⁻¹ (by positivity) := by
    rw [modular_S_smul]
    ext
    simp [point]
    ring
  refine ⟨z⁻¹, by positivity, (inv_le_comm₀ hz hx).mpr (le_max_right ..), ?_⟩
  rw [← g]
  apply hA
  simp [point,z]

theorem search (p : ℕ) [Fact p.Prime] {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : IsCuspForm (Gamma N) 2 f) (hq : QSeries 1 f a)
    (h1 : a 1 = 1)
    (bd : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * (n:ℝ)^(0.51:ℝ))
    (B : ℕ) (hB : 0 < B) (hp : p ∣ B) :
    ∀ᶠ k : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (p^k), χ.IsPrimitive →
      ¬ (∀ i : ℕ, ∃ G,
        QSeries 1 G (fun n => (χ n)^(1+B*i) * (a n / n)) ∧
        Tendsto G (cuspFilter (0:ℚ)) (𝓝 0)) := by
  obtain ⟨F,prim,qF⟩ := hq.primitive_one hf
  obtain ⟨s⟩ := shelter hf prim (qF.period one_ne_zero)
  obtain ⟨C,hC,h⟩ := bd
  have st : Standard F (fun n => a n / n) C := by
    refine ⟨qF, by simp [h1], hC.le, ?_⟩
    intro n hn
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_assoc,
      ← Real.rpow_add_one (by positivity), show (-0.49:ℝ)+1 = 0.51 by norm_num]
    exact h n
  filter_upwards [pulse_lower p st B hB, pulse_upper s p B hB hp] with k hl hu χ hχ bad
  have L := (pulse_limit χ B F _ qF _ bad).norm
  obtain ⟨y, hy, hle, hlt⟩ := low (P:=fun z => ‖pulse χ B F z‖ < 1/4)
    (L.eventually (gt_mem_nhds (by rw [norm_zero]; norm_num))) (cut_pos (p^k))
  exact (hl χ hχ).not_ge
    (((norm_le_norm_sub_add _ _).trans (add_le_add (hu χ hχ y hy hle).le hlt.le)).trans
      (by norm_num))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
