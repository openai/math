module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Layer.MeshRay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles

/-!
# Mesh approximations of homogeneous shape levels

Extend layer sampling lemmas to shapes; in a sample the depth
uses pure intercept. In comparing actual to sample we can keep
depth the same or higher on the actual side.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular

variable {U S R : Type} [CommRing R]
variable [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable [AddCommGroup S] [Lattice S] [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {X : Shape B S} {I : Band}
variable (h : X.Regular) {v : S}

theorem layer_ray_eq (s c : U) (hv : 0 ≤ v) :
    h.layer.ray I ((s,0) + (c,-v)) = X.cone I (s+c) v := by
  rw [cone, h.to_layer]
  refine h.layer.family_congr fun r hr => Prod.ext rfl ?_
  change r • (0 + -v) = - (r • v)⁺
  rw [posPart_of_nonneg (smul_nonneg (I.lo_nonneg.trans hr.1) hv), zero_add, smul_neg]

theorem layer_ribbon_eq (s c : U) (hv : 0 ≤ v) :
    h.layer.ribbon I (s,0) (c,-v) = X.strip I s c 0 v := by
  rw [strip, h.to_layer]
  refine h.layer.family_congr fun r _ => Prod.ext rfl ?_
  change r • 0 + -v = - (r • 0 + v)⁺
  rw [smul_zero, zero_add, zero_add, posPart_of_nonneg hv]

theorem layer_sample (s c : U) (hv : 0 ≤ v) :
    h.layer.sample (s,0) (c,-v) = fun J => X.strip J s (J.lo • c) 0 (J.lo • v) := by
  funext J
  change h.layer.ribbon J (s,0) (J.lo • c, J.lo • -v) = _
  rw [smul_neg, h.layer_ribbon_eq _ _ (smul_nonneg J.lo_nonneg hv)]

variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E]
variable {s c : U}
variable (m : h.layer.Measured E)
include m

theorem tracks_pull (hi : I.Pos) (hv : 0 ≤ v)
    (k : B.toSpectrum.Tracks E I (B.ray I (s+c))
      (fun J => B.ribbon J s (J.lo • c)))
    {e : U} (he : 0 ≤ e) (he' : c ≤ e)
    (hp : ∀ J ≤ I,
      B.ribbon J s (J.lo • c) ⊓ X.strip J s (J.lo • c + J.span • e) 0 (J.lo • v)
        ≤ X.strip J s (J.lo • c) 0 (J.lo • v)) :
    B.toSpectrum.Tracks E I (X.cone I (s+c) v)
      (fun J => X.strip J s (J.lo • c) 0 (J.lo • v)) := by
  rw [← h.layer_ray_eq s c hv, ← h.layer_sample s c hv]
  refine m.tracks_pull h.layer_closed hi k ?_ (e := (e,0))
    ⟨he,le_rfl⟩ ⟨he', neg_nonpos.mpr hv⟩ (fun J hj => ?_)
  · rw [h.layer_ray_eq s c hv]
    exact h.family_le ..
  · rw [inf_comm, h.layer_sample _ _ hv, Prod.smul_mk, Prod.smul_mk,
      Prod.mk_add_mk, smul_zero, add_zero, smul_neg,
      h.layer_ribbon_eq _ _ (smul_nonneg J.lo_nonneg hv)]
    exact hp J hj

theorem tracks_mass (hi : I.Pos) (hv : 0 ≤ v)
    (d : ℕ) (l : ℝ)
    (hx : E.dime (X.cone I (s+c) v) ≤ l * I.mass 0)
    (hy : ∀ J ≤ I, E.dime (X.strip J s (J.lo • c) 0 (J.lo • v)) = l * J.weight d) :
    B.toSpectrum.Tracks E I (X.cone I (s+c) v)
      (fun J => X.strip J s (J.lo • c) 0 (J.lo • v)) := by
  rw [← h.layer_ray_eq s c hv, ← h.layer_sample s c hv]
  refine m.tracks_of_mass h.layer_closed hi d l ?_ ?_
  · rwa [h.layer_ray_eq _ _ hv]
  · rwa [h.layer_sample _ _ hv]

open Filter Topology

theorem tracks_cont (hi : I.Pos) (hv : 0 ≤ v)
    {e : U} (he : 0 ≤ e) (he' : c ≤ e)
    (d : ℕ) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hy : ∀ δ : ℝ, 0 ≤ δ → ∀ J ≤ I,
      E.dime (X.strip J s (J.lo • (c + δ • e)) 0 (J.lo • v)) = f δ * J.weight d) :
    B.toSpectrum.Tracks E I (X.cone I (s+c) v)
      (fun J => X.strip J s (J.lo • c) 0 (J.lo • v)) := by
  rw [← h.layer_ray_eq s c hv, ← h.layer_sample s c hv]
  refine m.tracks_cont h.layer_closed hi (e := (e,0))
    ⟨he,le_rfl⟩ ⟨he',neg_nonpos.mpr hv⟩ d f hf (fun δ hδ J hj => ?_)
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, h.layer_sample _ _ hv]
  exact hy δ hδ J hj

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular
