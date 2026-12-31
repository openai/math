module

import OAI.NumberTheory.Langlands.FinPlace.RowSource
public import OAI.ArithmeticGeometry.Langlands.PlaceNorm
public import OAI.ArithmeticGeometry.Langlands.BranchAPI

public import OAI.NumberTheory.Langlands.FinPlace.Row
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact

import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# Row and contact formulas at a chosen embedding

Here labels act by precomposition, no inverse. Twists are the twists of
`AinfOrder.branch`, so branch `i` has p-depth `p^(-i)`.
See `OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BoxMatch` for the reverse conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open _root_.NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

/-- Label a conjugate embedding. -/
abbrev Fσ (σ : K →+* Cp p) (g : Gal(K/ℚ)) : K →+* Cp p :=
  σ.comp g.toRingHom

theorem Fσ_injective (σ : K →+* Cp p) : Function.Injective (Fσ σ) :=
  fun _ _ h ↦ DFunLike.ext _ _ (fun x ↦ σ.injective (DFunLike.congr_fun h x))

theorem Fσ_bijective [IsGalois ℚ K] (σ : K →+* Cp p) : Function.Bijective (Fσ σ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Fσ_injective σ, ?_⟩
  rw [Embeddings.card, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

namespace PlaceNorm

variable {v : FinPlace K} {σ : K →+* Cp p} (hp : PlaceNorm v σ)
  {π : 𝓞 K} {e : ℕ} (g h : Gal(K/ℚ))

theorem _root_.OAI.ArithmeticGeometry.Langlands.AinfOrder.Uniform.conj (hu : Uniform σ π e) :
    Uniform (Fσ σ g) (g⁻¹ • π) e := by
  have he : (Fσ σ g) (↑(g⁻¹ • π)) = σ π :=
    congrArg (fun x : 𝓞 K ↦ σ ↑x) (smul_inv_smul g π)
  refine ⟨hu.pos, by rw [he, hu.norm], fun x hx ↦ ?_⟩
  rw [he]
  exact hu.maximal (g • x) hx

include hp

theorem uniform_conj : ∃ π, Uniform (Fσ σ g) π (v.ramIdx ℚ) := by
  obtain ⟨π,hu⟩ := hp.uniform_exists
  rw [v.ramIdx_rat]
  exact ⟨_,hu.conj g⟩

private theorem abv_mul (x : 𝓞 K) :
    ‖Fσ σ g x - Fσ σ h x‖ = v.toPlace.abv ((g*h⁻¹) (h x) - h x) := by
  change ‖σ (g x) - σ (h x)‖ = v.toPlace.abv (g (h.symm (h x)) - h x)
  rw [h.symm_apply_apply, ← map_sub, hp]

theorem le_displacement (x : 𝓞 K) :
    ‖Fσ σ g x - Fσ σ h x‖ ≤ v.displacement (g*h⁻¹) := by
  rw [hp.abv_mul]
  exact v.le_displacement _ (h • x)

theorem displacement_le {d : ℝ} (hd : ∀ x : 𝓞 K, ‖Fσ σ g x - Fσ σ h x‖ ≤ d) :
    v.displacement (g*h⁻¹) ≤ d := by
  apply ciSup_le
  intro x
  specialize hd (h⁻¹ • x)
  have he : h (↑(h⁻¹ • x)) = (x : K) := h.apply_symm_apply _
  rwa [hp.abv_mul, he] at hd

variable [BoxBranchAPI]

theorem match_displacement (i : ℤ) (r : ℚ) :
    BoxMatch p (branch p (Fσ σ g) i) (branch p (Fσ σ h) i) r ↔
      v.displacement (g*h⁻¹) = pRad p ((p : ℝ)^i * r) := by
  have bi := BoxBranchAPI.branch (Fσ σ g) i
  by_cases hs : sheet p (Fσ σ g) i = sheet p (Fσ σ h) i
  · obtain ⟨π,hu⟩ := hp.uniform_conj g
    have hi := BoxBranchAPI.sheet hu i
    have hd : v.displacement (g*h⁻¹) = ‖Fσ σ g π - Fσ σ h π‖ :=
      le_antisymm (hp.displacement_le _ _ (hi.max_diff hs)) (hp.le_displacement ..)
    rw [hd, hi.match_eq_index hs]
  · have hm := (bi.match_iff ..).mp (bi.match_diff hs)
    rw [Rat.cast_zero, mul_zero, pRad_zero] at hm
    have hd : v.displacement (g*h⁻¹) = 1 := by
      apply (v.displacement_le_one _).eq_of_not_lt
      intro hlt
      apply hs
      rw [bi.sheet_iff _ i le_rfl]
      intro x
      simpa [norm_sub_rev] using (hp.le_displacement g h x).trans_lt hlt
    rw [bi.match_iff, hm, hd]

theorem match_contact {g h : Gal(K/ℚ)} (hg : g ≠ h) (i : ℤ) :
    ∃ r, BoxMatch p (branch p (Fσ σ g) i) (branch p (Fσ σ h) i) r ∧
      (r : ℝ) * Real.log p = (p : ℝ)^(-i) * v.contact (g*h⁻¹) := by
  obtain ⟨r,hr⟩ := (BoxBranchAPI.branch (Fσ σ g) i).match_exists (k := i)
    (.inl ((Fσ_injective σ).ne hg))
  have hpp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨r,hr,?_⟩
  rw [FinPlace.contact, (hp.match_displacement g h i r).mp hr,
    pRad, Real.log_rpow hpp, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc,
    ← zpow_add₀ hpp.ne', neg_add_cancel, zpow_zero, one_mul]

variable [IsGalois ℚ K]

private theorem sheet_iff_of_le {i j : ℤ} (hij : i ≤ j) :
    sheet p (Fσ σ g) i = sheet p (Fσ σ h) j ↔
      (v.step ^ i) (v.row g) = (v.step ^ j) (v.row h) := by
  have he : (v.step ^ i) (v.row g) = (v.step ^ j) (v.row h) ↔
      (v.step ^ (j-i).toNat) (v.row h) = v.row g := by
    rw [← (v.step ^ i).injective.eq_iff (a := (v.step ^ (j-i).toNat) _),
      ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (sub_nonneg.mpr hij), show i + (j-i) = j by omega]
    exact eq_comm
  rw [he, v.row_pow_iff, (BoxBranchAPI.branch ..).sheet_iff _ _ hij, hp.prime]
  exact forall_congr' fun x ↦ by rw [← hp, map_sub, map_pow]; rfl

theorem sheet_iff (i j : ℤ) :
    sheet p (Fσ σ g) i = sheet p (Fσ σ h) j ↔
      (v.step ^ i) (v.row g) = (v.step ^ j) (v.row h) := by
  rcases le_total i j with hij | hij
  · exact hp.sheet_iff_of_le g h hij
  · rw [eq_comm, hp.sheet_iff_of_le h g hij, eq_comm]

end PlaceNorm
end OAI.ArithmeticGeometry.Langlands
