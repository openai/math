module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.ColumnDeriv

/-!
# Compact specialization and jet interface

The packet ingredients from a Sky are a `Spill` and a `WishJet` in
addition to the auxiliary full jets. This file gives the criterion
abstractly.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Ad.Door Common.TruncPath Plate Filter Topology
open scoped TensorProduct

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Base change a rational linear map from seed coordinates. -/
@[expose] noncomputable def spill (s : (ι → ℚ) →ₗ[ℚ] V) :
    (ι → ℂ) →ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
  s.baseChange ℂ ∘ₗ (BC.col ℚ ℂ ι).symm.toLinearMap

/-- Pipe and flag requirements for compact specialization. -/
structure Spill (S : Seed L t a ι) (X : Rzn V) where
  sp : (ι → ℚ) →ₗ[ℚ] V
  hom : S.leaf.Hom X.leaf sp
  upper (p : ℤ) (x : ι → ℂ) : x ∈ S.limit p → spill sp x ∈ X.F p

/-- Input column criterion: the image of Ω has projective representative
a plume column matching the wished-for jets. -/
@[expose] def WishJet (X : Rzn V) (v w : ℂ ⊗[ℚ] V) (g : ℂ → ℂ ⊗[ℚ] V) : Prop :=
  ∃ c dc : ℂ → ℂ ⊗[ℚ] V, c 0 = v ∧ dc 0 = w ∧
    (∀ e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ, ∀ᶠ z in 𝓝 0, HasDerivAt (fun s ↦ e (c s)) (e (dc z)) z) ∧
    (∀ e : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ, (∀ x ∈ X.D, e x ∈ alg) → Plume (fun s ↦ e (c s))) ∧
    (∀ᶠ τ in high, ∃ b : ℂ, b ≠ 0 ∧ g τ = b • c (qexp τ))

variable {S : Seed L t a ι} {X : Rzn V} {n : ℕ}
  {v w : ℂ ⊗[ℚ] V} {ω : Univ t.base → ι → ℂ}

omit [DecidableEq ι] in
theorem spill_col (s : (ι → ℚ) →ₗ[ℚ] V) (x) :
    spill s (BC.col ℚ ℂ ι x) = s.baseChange ℂ x := by simp [spill]

namespace Spill

variable (j : Spill S X)

private theorem far (p : ℤ) : j.hom.pipe.hits (S.far p) ≤ X.F p := by
  rw [j.hom.hits_pipe]
  rintro _ ⟨x,hx,rfl⟩
  rw [←spill_col]
  exact j.upper _ _ hx

private theorem near (τ : ℂ) (p : ℤ) :
    j.hom.pipe.hits (S.near τ p) = (S.F (t.mark τ) p).map (spill j.sp) := by
  rw [j.hom.hits_pipe]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(S.mem_near τ p x).mp hx,spill_col _ _⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := (BC.col ℚ ℂ ι).surjective x
    exact ⟨z,hx,(spill_col _ _).symm⟩

theorem column {u : ℂ → Univ t.base} {r N : ℕ}
    (band : BandFits S n) (hf : Fertile S u r N) (hv : v ≠ 0)
    (top : ∀ x, S.F x n = ℂ ∙ ω x)
    (wish : WishJet X v w (fun τ ↦ spill j.sp (ω (t.mark τ)))) :
    ∃ c : Column X n L t a v w, Fertile c.S u r N := by
  have := X.finite
  obtain ⟨c,d,hv',hw,hd,hp,he⟩ := wish
  refine ⟨⟨ι,S,j.hom.pipe,band.top,band.bot,j.far,c,d,hv',hw,hd,hp,?_⟩,hf⟩
  simp only [j.near]
  rw [eventually_and]
  have hc : ∀ᶠ τ in high, (S.F (t.mark τ) n).map (spill j.sp) = ℂ ∙ c (qexp τ) := by
    filter_upwards [he]
    rintro τ ⟨b,hb,he⟩
    rw [top, Submodule.map_span, Set.image_singleton, he,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hb)]
  refine ⟨hc,high_column_deriv S.cusp.regular _ _ _ hd
    (hv'.symm ▸ hv) qexp_tendsto_zero (fun z ↦ ⟨_, ?_, (strict_qexp z).hasDerivAt⟩) hc⟩
  simp [Real.pi_ne_zero]

theorem toric
    (band : BandFits S n) (polar : LeafForm S.leaf S.B)
    (top : ∀ x, S.F x n = ℂ ∙ ω x)
    (e : V ≃ₗ[ℚ] ℚ) (he : X.leaf.Hom (Leaf.tate (-(n:ℤ))) e.toLinearMap)
    (hne : ∀ᶠ τ in high, spill j.sp (ω (t.mark τ)) ≠ 0) :
    ToricExample S n := by
  refine ⟨band,polar,_,j.hom.comp he,?_⟩
  filter_upwards [hne] with τ hτ
  obtain ⟨x,hx⟩ := (BC.col ℚ ℂ ι).surjective (ω (t.mark τ))
  refine ⟨x,?_,?_⟩
  · rw [S.mem_near, top, hx]
    exact Submodule.mem_span_singleton_self _
  · rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ←spill_col, hx]
    exact (map_ne_zero_iff _ (e.baseChange ℚ ℂ _ _).injective).mpr hτ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spill
