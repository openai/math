module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror.Pole

/-!
Fiberwise tensor root criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Mirror

open Matrix

section

variable (d : ℕ) {I : Type} [Fintype I] [DecidableEq I]
  {K L : Type} [CommRing K] [CommRing L]

/-- Matrix tensor power. -/
def fan : Matrix I I K →* Matrix (Fin d → I) (Fin d → I) K where
  toFun M := of fun i j => ∏ k, M (i k) (j k)
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst j; rw [one_apply_eq]; simp
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h, of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (one_apply_ne hk)
  map_mul' M N := by
    ext i j
    simp only [of_apply, mul_apply]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

lemma fan_apply (M : Matrix I I K) (i j) :
    fan d M i j = ∏ k, M (i k) (j k) := rfl

lemma fan_map (σ : K →+* L) (M : Matrix I I K) :
    (fan d M).map σ = fan d (M.map σ) := by
  ext i j; rw [map_apply, fan_apply, map_prod]; rfl

lemma fan_smul (x : K) (M : Matrix I I K) :
    fan d (x • M) = x ^ d • fan d M := by
  ext i j
  simp [fan_apply, Finset.prod_mul_distrib]

lemma fan_transpose (M : Matrix I I K) : (fan d M)ᵀ = fan d Mᵀ := rfl

end

open Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {r : Mirror p G} {I : Type}

variable [Fintype I] [DecidableEq I] [PeriodRingFacts] {R : G → Sq p I}
variable {Y : Sq p I}

open BdR

lemma Edge.fan' (h : Edge Y) (d : ℕ) : Edge (fan d Y) := by
  have aux (i j : Fin d → I) :
      fan d Y i j ∈ fil p 0 ∧ coeff p 0 (fan d Y i j) = ∏ k, coeff p 0 (Y (i k) (j k)) := by
    rw [fan_apply]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      exact ⟨one_mem_fil, by simpa using coeff_bar (1 : QpBar p)⟩
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk, ← ih.2]
      have hy := h.1 (i k) (j k)
      exact ⟨by simpa using mul_mem_fil hy ih.1, by simpa using coeff_mul hy ih.1⟩
  refine ⟨fun i j => (aux i j).1, fun hn => ?_⟩
  obtain ⟨i, j, n⟩ := h.exists
  obtain ⟨m, e⟩ := aux (fun _ => i) (fun _ => j)
  rw [(coeff_eq_zero m).mpr (hn _ _)] at e
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => n) e.symm

/-- Smooth frame with maximal pole exactly zero. -/
def Sharp (r : Mirror p G) (R : G → Sq p I) :=
  ∃ Y, IsUnit Y ∧ r.Calm R Y ∧ Edge Y

variable [Nonempty I]

private def Almost (r : Mirror p G) (R : G → Sq p I) (Y : Sq p I) : Prop :=
  ∀ᶠ g in 𝓝 1, ∃ c : BdR p, R g * Y.map (r.op g) = c • Y

omit [PeriodRingFacts] [Nonempty I] in
private lemma Almost.smul (h : r.Almost R Y) {x : BdR p} (hx : x ≠ 0) :
    r.Almost R (x • Y) := by
  filter_upwards [h] with g hg
  obtain ⟨c, e⟩ := hg
  exact ⟨r.op g x * c / x, by rw [Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, e,
    smul_smul, smul_smul, div_mul_cancel₀ _ hx]⟩

lemma rescue {d : ℕ} (hd : 0 < d) (hR : ∀ g, IsUnit (R g)) (m : Mild R)
    (hs : Submodule.span (BdR p) {A | r.Steady R A} = ⊤)
    (h : r.Sharp (fun g => fan d (R g))) : r.Clear R := by
  obtain ⟨Y, u, hy, ey⟩ : ∃ Y, IsUnit Y ∧ r.Almost R Y ∧ Edge Y := by
    obtain ⟨Y, u, hy⟩ := projective hR hs
    obtain ⟨x, hx, e⟩ := rescale u.ne_zero
    exact ⟨_, unit_smul u hx, Almost.smul hy hx, e⟩
  obtain ⟨Z, uz, hz, ez⟩ := h
  have ufan := u.map (fan d)
  have hfan : r.Almost (fun g => fan d (R g)) (fan d Y) := by
    filter_upwards [hy] with g hg
    obtain ⟨c, e⟩ := hg
    exact ⟨c ^ d, by rw [fan_map, ← map_mul, e, fan_smul]⟩
  obtain ⟨x, hx, hx'⟩ := to_calm hz uz ufan.ne_zero hfan
  have edge := (ey.fan' d).of_smul (hz.edge uz hx' (unit_smul ufan hx) ez)
  obtain ⟨a, rfl, ha, n⟩ := root_exists edge.1 edge.2 hd
  have ne : a ≠ 0 := fun e => n (e ▸ Submodule.zero_mem _)
  refine ⟨_, unit_smul u ne, calm_of_root hd m (ey.smul ha n) ?_⟩
  rw [← fan_smul] at hx'
  filter_upwards [hy.smul ne, hx'] with g h₁ h₂
  obtain ⟨c, e⟩ := h₁
  refine ⟨c, ?_, e⟩
  have uf := (unit_smul u ne).map (fan d)
  apply smul_left_injective _ uf.ne_zero
  simp only [one_smul]
  rwa [fan_map, ← map_mul, e, fan_smul] at h₂

omit [PeriodRingFacts] [Nonempty I] in
lemma Clear.dual {S : G → Sq p I} (h : r.Clear R) (e : ∀ g, R g * (S g)ᵀ = 1) : r.Clear S := by
  obtain ⟨Y, u, hy⟩ := h
  obtain ⟨Z, hz⟩ : ∃ Z, Y * Z = 1 := by
    obtain ⟨Z, hz⟩ := u.dvd (a := 1)
    exact ⟨Z, hz.symm⟩
  refine ⟨Zᵀ, (isUnit_transpose _).mpr (IsUnit.of_mul_eq_one_right _ hz), ?_⟩
  filter_upwards [hy] with g hg
  rw [transpose_map]
  apply transpose_inj.mp
  rw [transpose_mul, transpose_transpose, transpose_transpose]
  apply u.mul_left_cancel
  rw [hz, ← hg, ← mul_assoc, mul_assoc (R g), ← Matrix.map_mul, hz,
    Matrix.map_one _ (map_zero _) (map_one _), mul_one, e]

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
