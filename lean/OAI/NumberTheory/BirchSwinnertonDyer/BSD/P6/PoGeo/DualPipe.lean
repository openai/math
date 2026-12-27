module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Leaf

/-!
# Duality for arithmetic pipes on polarized systems
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Matrix Plate VHS Filter Topology
open scoped TensorProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : Matrix ι ι ℚ} {S : Leaf (ι → ℚ)} {b : ℤ}
  {r : (ι → ℚ) →ₗ[ℚ] ℚ}

/-- The matrix form is invariant for the data on a Leaf. -/
structure LeafForm (S : Leaf (ι → ℚ)) (B : Matrix ι ι ℚ) : Prop where
  unit : IsUnit B
  mono (x y) : S.mono x ⬝ᵥ B *ᵥ S.mono y = x ⬝ᵥ B *ᵥ y
  gal : ∀ᶠ g in 𝓝 1, ∀ x y, BC.col _ _ _ (S.gal g x) ⬝ᵥ
    extendMat ℚ_[2] B *ᵥ BC.col _ _ _ (S.gal g y) =
    BC.col _ _ _ x ⬝ᵥ extendMat ℚ_[2] B *ᵥ BC.col _ _ _ y

namespace LeafForm

private theorem fixed {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] (ι → K)) {P : Matrix ι ι K} (hu : IsUnit P)
    (L : V →ₗ[K] V)
    (hi : ∀ x y, e (L x) ⬝ᵥ P *ᵥ e (L y) = e x ⬝ᵥ P *ᵥ e y)
    (x : V) {c : K} (hc : c ≠ 0)
    (h : ∀ y, e x ⬝ᵥ P *ᵥ e (L y) = c * (e x ⬝ᵥ P *ᵥ e y)) :
    L x = c⁻¹ • x := by
  have ext {a b : V} (hab : ∀ y, e a ⬝ᵥ P *ᵥ e y = e b ⬝ᵥ P *ᵥ e y) : a = b := by
    apply e.injective
    obtain ⟨p, rfl⟩ := hu
    funext i
    specialize hab (e.symm ((↑p⁻¹ : Matrix ι ι K) *ᵥ Pi.single i 1))
    rw [e.apply_symm_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at hab
    simpa using hab
  have hinj : Function.Injective L := fun a b he ↦ ext fun y ↦ by rw [←hi, ←hi b, he]
  have : Module.Finite K V := .equiv e.symm
  refine ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective hinj y
  rw [hi, map_smul, smul_dotProduct, h, smul_eq_mul, inv_mul_cancel_left₀ hc]

private theorem exists_dual (hu : IsUnit B) (r : (ι → ℚ) →ₗ[ℚ] ℚ) :
    ∃ v, ∀ y, v ⬝ᵥ B *ᵥ y = r y := by
  obtain ⟨p, rfl⟩ := hu
  let w (i) := r (Pi.single i 1)
  refine ⟨w ᵥ* (↑p⁻¹ : Matrix ι ι ℚ), fun y ↦ ?_⟩
  rw [dotProduct_mulVec, vecMul_vecMul]
  simp only [Units.inv_mul, vecMul_one]
  have he : ∑ i, y i • Pi.single i (1 : ℚ) = y := by ext; simp [Pi.single_apply]
  conv_rhs => rw [←he]
  simp [dotProduct, w, mul_comm]

private theorem bc_dual {v} (hv : ∀ y, v ⬝ᵥ B *ᵥ y = r y)
    {K : Type} [Field K] [Algebra ℚ K] (y : K ⊗[ℚ] (ι → ℚ)) :
    BC.col ℚ K _ (1 ⊗ₜ v) ⬝ᵥ extendMat K B *ᵥ BC.col _ _ _ y = BC.row r y := by
  induction y with
  | tmul a y =>
    let f := algebraMap ℚ K
    have col (t : K) x : BC.col ℚ K ι (t ⊗ₜ x) = t • (f ∘ x) := funext (BC.col_tmul t x)
    have hm : extendMat K B *ᵥ (f ∘ y) = f ∘ (B *ᵥ y) := (funext (f.map_mulVec B y)).symm
    rw [col, col, one_smul, mulVec_smul, dotProduct_smul, hm, ← f.map_dotProduct, hv, BC.row_tmul]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, mulVec_add, dotProduct_add, hx, hy]

private theorem fixed_mono (h : LeafForm S B) (hr : S.Hom (Leaf.tate b) r)
    {v} (hv : ∀ y, v ⬝ᵥ B *ᵥ y = r y) : S.mono v = v := by
  have he (y) : v ⬝ᵥ B *ᵥ S.mono y = 1 * (v ⬝ᵥ B *ᵥ y) := by
    rw [hv, hv, one_mul]
    exact hr.mono y
  simpa using fixed (.refl ..) h.unit _ h.mono v one_ne_zero he

private theorem fixed_gal (h : LeafForm S B) (hr : S.Hom (Leaf.tate b) r)
    {v} (hv : ∀ y, v ⬝ᵥ B *ᵥ y = r y) :
    ∀ᶠ g in 𝓝 1, S.gal g (1 ⊗ₜ v) = cycl₂ g ^ (-b) • (1 ⊗ₜ v) := by
  filter_upwards [h.gal, hr.gal] with g hg hrg
  rw [zpow_neg]
  refine fixed (BC.col ℚ ℚ_[2] ι) (h.unit.map (extendMat ℚ_[2])) (S.gal g) hg (1 ⊗ₜ v) (zpow_ne_zero _ (cycl₂_ne_zero g)) fun y ↦ ?_
  rw [bc_dual hv, bc_dual hv]
  change BC.line ℚ ℚ_[2] (r.baseChange ℚ_[2] (S.gal g y)) = _
  rw [hrg]
  change BC.line ℚ ℚ_[2] (cycl₂ g ^ b • r.baseChange ℚ_[2] y) = _
  rw [map_smul]
  rfl

private theorem scalar_line {K : Type} [Field K] [Algebra ℚ K] (x : K ⊗[ℚ] ℚ) :
    ∃ t : K, x = t • (1 ⊗ₜ 1) := by
  refine ⟨BC.line _ _ x, (BC.line _ _).injective ?_⟩
  rw [map_smul, BC.line_tmul, map_one, one_mul, smul_eq_mul, mul_one]

private theorem fixed_hom (h : LeafForm S B) (hr : S.Hom (Leaf.tate b) r)
    {v} (hv : ∀ y, v ⬝ᵥ B *ᵥ y = r y) :
    (Leaf.tate (-b)).Hom S (LinearMap.toSpanSingleton ℚ _ v) where
  mono x := by
    change x • v = S.mono (x • v)
    rw [map_smul, h.fixed_mono hr hv]
  gal := by
    filter_upwards [h.fixed_gal hr hv] with g hg x
    obtain ⟨t, rfl⟩ := scalar_line x
    rw [map_smul, map_smul, map_smul, map_smul]
    simp [Leaf.tate, hg]

private theorem edge_dual (hr : S.Hom (Leaf.tate b) r)
    {v} (hv : ∀ y, v ⬝ᵥ B *ᵥ y = r y)
    (hc : (Leaf.tate (-b)).Hom S (LinearMap.toSpanSingleton ℚ _ v))
    (hi : Function.Injective (LinearMap.toSpanSingleton ℚ _ v))
    {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ))}
    {H : Fil ι}
    (hF : ∀ p x, x ∈ F p ↔ BC.col _ _ _ x ∈ H p)
    (hs : SelfDual (extendMat ℂ B) H)
    {j : ℤ} (hj : hr.pipe.Edge F j) :
    BC.col ℚ ℂ ι (1 ⊗ₜ v) ∈ H (-j) ∧ (hc.reverse hi).Edge F (-j) := by
  simp only [Pipe.Edge, hr.hits_pipe] at hj
  have iff' (p) : 1 ⊗ₜ v ∈ F p ↔ (F (1-p)).map (r.baseChange ℂ) = ⊥ := by
    rw [hF, hs]
    constructor
    · refine fun h ↦ eq_bot_iff.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      have := h _ ((hF _ _).mp hy)
      rw [bc_dual hv] at this
      change r.baseChange ℂ y = 0
      apply (BC.line ℚ ℂ).injective
      rw [map_zero]
      exact this
    · intro h x hx
      obtain ⟨y, rfl⟩ := (BC.col ℚ ℂ ι).surjective x
      have : r.baseChange ℂ y = 0 := h.le ⟨_, (hF _ _).mpr hx, rfl⟩
      rw [bc_dual hv]
      simp [BC.row, this]
  have hv' := (iff' (-j)).mpr (by rw [show 1 - -j = j+1 by omega, hj.2])
  have hv'' : 1 ⊗ₜ v ∉ F (-j+1) := by
    let : Nontrivial (ℂ ⊗[ℚ] ℚ) := (BC.line ℚ ℂ).surjective.nontrivial
    rw [iff', show 1 - (-j+1) = j by omega, hj.1]
    exact top_ne_bot
  refine ⟨(hF _ _).mp hv', ?_⟩
  simp only [Pipe.Edge, hc.hits_reverse]
  constructor
  · apply top_unique
    intro x _
    obtain ⟨t, rfl⟩ := scalar_line x
    apply Submodule.smul_mem
    simpa using hv'
  · refine (Pipe.line_top_or_bot _).resolve_left fun he ↦ hv'' ?_
    have := he.ge (Submodule.mem_top (x := 1 ⊗ₜ 1))
    simpa using this

/-- Dualize a total nonzero arithmetic row to the pipe
associated with the dual column on its span. On each selfdual
filtration an edge for the row implies the opposite edge for the
new pipe, with dual column at that level. -/
theorem dual (h : LeafForm S B) (hr : S.Hom (Leaf.tate b) r) (hne : r ≠ 0) :
    ∃ (v : ι → ℚ) (p : Pipe S (Leaf.tate (-b))), v ≠ 0 ∧ S.mono v = v ∧
      ∀ {F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ))} {H : Fil ι},
      (∀ i x, x ∈ F i ↔ BC.col _ _ _ x ∈ H i) → SelfDual (extendMat ℂ B) H →
      ∀ {j : ℤ}, hr.pipe.Edge F j →
        BC.col ℚ ℂ ι (1 ⊗ₜ v) ∈ H (-j) ∧ p.Edge F (-j) := by
  obtain ⟨v, hv⟩ := exists_dual h.unit r
  have hv' : v ≠ 0 := by
    rintro rfl
    exact hne (LinearMap.ext fun y ↦ by rw [←hv]; simp)
  have hi : Function.Injective (LinearMap.toSpanSingleton ℚ _ v) := by
    intro a c he
    change a • v = c • v at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-c) • v = 0 by rw [sub_smul, he, sub_self])).resolve_right hv')
  have hc := h.fixed_hom hr hv
  refine ⟨v, hc.reverse hi, hv', h.fixed_mono hr hv, ?_⟩
  exact fun {_ _} hF hs {_} hj ↦ edge_dual hr hv hc hi hF hs hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.LeafForm
