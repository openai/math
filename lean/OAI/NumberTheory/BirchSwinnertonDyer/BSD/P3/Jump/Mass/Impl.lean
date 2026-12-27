module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass.Cube

/-!
## Estimates for lattice mass
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
open BSD.Common.Hodge
open scoped ENNReal


namespace Mass
open Filter Topology MvPolynomial

variable {p : Nat.Primes} {ι : Type} [Fintype ι] {a : ι → Marker.Ori} {d : ℝ} {k : ℕ}

theorem mass_mono {X Y : Mlat p ι} (h : cube p a k ⊓ X ≤ Y) :
    mass a d k X ≤ mass a d k Y := by
  rw [mass_value,mass_value]
  exact div_le_div_of_nonneg_right
    (value_mono _ (le_inf inf_le_left h) inf_le_left) (by positivity)

theorem mass_top (hk : 0 < k) : mass a d k (⊤ : Mlat p ι) = max d 0 := by
  rw [mass_value, inf_top_eq, value_cube,
    show max (k*d) 0 = (k:ℝ) * max d 0 by
      rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]]
  have hN := boxCount_pos a k
  field_simp

theorem mass_le (X : Mlat p ι) : mass a d k X ≤ max d 0 := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp [mass_value]
  · rw [← mass_top (p := p) (a := a) hk]
    exact mass_mono le_top

private theorem nn (X : Mlat p ι) : 0 ≤ mass a d k X := by
  unfold mass; positivity

theorem tendsto_mass (u : Ultrafilter ℕ) (a : ι → Marker.Ori) (d : ℝ)
    (X : ℕ → Mlat p ι) :
    Tendsto (fun k => mass a d k (X k)) (u : Filter ℕ) (𝓝 (limitMass u a d X)) := by
  apply tendsto_nhds_limUnder
  have mem : (Set.Icc (0 : ℝ) (max d 0)) ∈
      (u.map (fun k => mass a d k (X k)) : Filter ℝ) := by
    exact (show ∀ᶠ k in (u : Filter ℕ), mass a d k (X k) ∈ _
      from Eventually.of_forall fun _ => ⟨nn _,mass_le _⟩)
  obtain ⟨x, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr mem)
  exact ⟨x,h⟩

theorem mass_modular_le {X Y : Mlat p ι} (hx : X ≤ cube p a k) (hy : Y ≤ cube p a k) :
    mass a d k (X ⊔ Y) + mass a d k (X ⊓ Y) ≤ mass a d k X + mass a d k Y := by
  simp only [mass_value, inf_of_le_right (sup_le hx hy),
    inf_of_le_right (le_trans inf_le_left hx : X ⊓ Y ≤ _),
    inf_of_le_right hx, inf_of_le_right hy, ← add_div]
  exact div_le_div_of_nonneg_right (value_submodular _ hx hy) (by positivity)

theorem mass_shrink {X Y : Mlat p ι} {ε : ℝ} (hε : 0 ≤ ε)
    {r : Cp p} (hr : ‖r‖ ≤ 1) (hv : valp p r ≤ ↑((k : ℝ) * ε))
    (h : ∀ f ∈ cube p a k ⊓ X, r • f ∈ Y) :
    mass a d k X ≤ mass a d k Y + ε := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simpa [mass_value] using hε
  rw [mass_value,mass_value]
  have hm : ∀ f ∈ cube p a k ⊓ X, r • f ∈ cube p a k ⊓ Y :=
    fun _ hf => ⟨(cube p a k).smul_mem (⟨_,hr⟩ : LocalInt (Cp p)) hf.1, h _ hf⟩
  refine (div_le_div_of_nonneg_right
    (value_shrink _ inf_le_left inf_le_left (by positivity) hv hm)
    (by positivity)).trans ?_
  rw [add_div]
  apply add_le_add le_rfl
  exact le_of_eq (by have := boxCount_pos a k; field_simp)

section coord

variable {X : Mlat p ι} {α : Type} [Fintype α]

private theorem coord_eq (hd : 0 ≤ d) (hk : 0 < k) :
    (∑ _ : α, max ((k:ℝ) * d - 0) 0) / ((k : ℝ) * boxCount a k) =
    d * Fintype.card α / boxCount a k := by
  simp only [sub_zero, max_eq_left (mul_nonneg (Nat.cast_nonneg k) hd),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

variable (c : α → MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)

omit [Fintype ι] [Fintype α] in
private theorem cmaps
    (h : ∀ f ∈ cube p a k, ∀ i, ‖c i f‖ ≤ 1)
    (f) (hf : f ∈ cube p a k ⊓ X) :
    (LinearMap.pi c) f ∈ diag p (fun _ => (0:ℝ)) :=
  mem_diag.mpr fun i => (valp_nonneg p).mpr (h _ hf.1 i)

theorem mass_le_coord (hd : 0 ≤ d)
    (c : α → MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)
    (h : ∀ f ∈ cube p a k, ∀ i, ‖c i f‖ ≤ 1)
    (hdet : ∀ f ∈ cube p a k ⊓ X, (∀ i, ↑((k : ℝ) * d) ≤ valp p (c i f)) →
      f ∈ tailLat p a d k) :
    mass a d k X ≤ d * Fintype.card α / boxCount a k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp only [mass_value, Nat.cast_zero, zero_mul, div_zero]
    positivity
  rw [← coord_eq hd hk, mass_value, value_inf]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le _ _ (cmaps c h) hdet)).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem coord_le_mass [DecidableEq α] (hk : 0 < k)
    (c : α → MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)
    (h : ∀ f ∈ cube p a k, ∀ i, ‖c i f‖ ≤ 1)
    (hlift : ∀ i, ∃ f ∈ cube p a k ⊓ X, ∀ j, c j f = if j = i then 1 else 0) :
    d * Fintype.card α / boxCount a k ≤ mass a d k X := by
  rcases le_total d 0 with hd | hd
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hd (by positivity)) (by positivity)).trans (nn _)
  rw [← coord_eq hd hk, mass_value, value_inf]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← ENNReal.ofReal_le_iff_le_toReal (vLength_finite_inf _ inf_le_left)]
  refine length_ge (fun _ => 0) (LinearMap.pi c) (cmaps c h) ?_ ?_
  · exact fun f hf i => val_floor_map (c i) (fun g hg => h g hg i) hf.1
  · intro x hx
    choose f hf hf' using hlift
    refine ⟨∑ i, x i • f i, ?_, ?_⟩
    · apply Submodule.sum_mem
      intro i _
      exact (cube p a k ⊓ X).smul_mem
        (⟨x i, (valp_nonneg p).mp (mem_diag.mp hx i)⟩ : LocalInt (Cp p)) (hf i)
    · funext j
      rw [LinearMap.pi_apply, map_sum]
      simp [hf']

end coord

end Mass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
