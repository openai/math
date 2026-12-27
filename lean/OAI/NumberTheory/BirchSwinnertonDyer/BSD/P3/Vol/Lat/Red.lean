module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay

/-!
# Denominator inequality and reduction

Provides existence of image factorizations with induced balls (via
archimedean realization of the rational cokernel). Gives the denominator
inequality involving rank. For integral arrows identifies the denominator
after dividing by n with the reduction rank; entropy of a lattice mod n.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb


namespace Lat

open SharedCat

variable {P : Probe.{u}} [P.Saturated] {X Y Z : Lat P}

/-- Image model using induced gauge on the real image. The algebraic
image here is already closed since it is a kernel of a Banach map:
take the cokernel in QForm and realize at infinity. -/
theorem exists_image (f : X ⟶ Y) : Nonempty (Image f) := by
  let T := (cokernel f.toQ).model.isForm.tgt.ban
  let g : Y.arch ⟶ T := Ban.homOf (QForm.archMap (cokernel.π f.toQ))
  have ex : ExactPair f.arch.hom g.hom := by
    simpa using! ((ExactPair.cokernel f.toQ).map (QForm.archFunctor P))
  exact ⟨{
    arch := (Ban.ker g).obj
    proj' := Ban.kerLift g f.arch (Ban.hom_ext ex.zero)
    incl' := (Ban.ker g).ι
    fac' := Ban.kerLift_ι ..
    mono := inferInstance
    epi := (Ban.exact_iff_epi_kerLift ..).mp ex.exact
    ball_eq := (Ban.ker g).obj_ball
  }⟩

def Hom.image (f : X ⟶ Y) : Image f := (exists_image f).some

theorem rank_post_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g.arch.hom] :
    (f ≫ g).rank = f.rank := by
  have : Mono g.arch := (Ban.forget ℝ P).mono_of_mono_map ‹Mono g.arch.hom›
  rw [Hom.rank, Hom.rank, ← Ban.rk_toReal_eq_dim_image X.finite,
    ← Ban.rk_toReal_eq_dim_image X.finite, comp_arch,
    Ban.rk_comp_mono _ _ (Ban.rk_ne_top X.finite _)]

theorem rank_pre_epi (f : X ⟶ Y) [Epi f.arch.hom] (g : Y ⟶ Z) :
    (f ≫ g).rank = g.rank := by
  have : Epi f.arch := (Ban.forget ℝ P).epi_of_epi_map ‹Epi f.arch.hom›
  rw [Hom.rank, Hom.rank, ← Ban.rk_toReal_eq_dim_image X.finite,
    ← Ban.rk_toReal_eq_dim_image Y.finite, comp_arch,
    Ban.rk, Ban.range_comp, Ban.range_eq_top_of_epi, Ban.Space.push_top]
  rfl

theorem rank_of_mono (f : X ⟶ Y) [Mono f.arch.hom] : f.rank = X.dim := by
  simpa using rank_post_mono (𝟙 _) f

theorem rank_of_epi (f : X ⟶ Y) [Epi f.arch.hom] : f.rank = Y.dim := by
  simpa using rank_pre_epi f (𝟙 _)

theorem Image.dim_lat {f : X ⟶ Y} (I : Image f) : I.lat.dim = f.rank := by
  simpa [I.fac, rank_of_epi I.proj] using (rank_post_mono I.proj I.incl).symm

theorem Hom.denom_le_nsmul (f : X ⟶ Y) (n : ℕ) (hn : 0 < n) :
    f.denom ≤ (n • f).denom + ENNReal.ofReal (f.rank * Real.log n) := by
  let I := f.image
  simpa only [I.denom_proj, I.denom_nsmul_proj, I.dim_lat] using denom_div_right I.proj n hn

theorem rank_smul_le (q : ℚ) (f : X ⟶ Y) : (q • f).rank ≤ f.rank := by
  have h := rank_comp_le_left f (q • 𝟙 _)
  rwa [Linear.comp_smul, Category.comp_id] at h

theorem rank_smul (q : ℚ) (hq : q ≠ 0) (f : X ⟶ Y) : (q • f).rank = f.rank := by
  apply le_antisymm (rank_smul_le ..)
  simpa [hq] using rank_smul_le q⁻¹ (q • f)

theorem rank_nsmul (n : ℕ) (hn : 0 < n) (f : X ⟶ Y) : (n • f).rank = f.rank := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact rank_smul _ (by positivity) _

theorem Hom.denom_inv_smul_le (f : X ⟶ Y) (n : ℕ) (hn : 0 < n) :
    ((n : ℚ)⁻¹ • f).denom ≤ f.denom + ENNReal.ofReal (f.rank * Real.log n) := by
  apply (denom_le_nsmul _ n hn).trans
  rw [rank_smul _ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (by positivity : (n : ℚ) ≠ 0)]

omit [P.Saturated] in
private theorem pre_mk (A : P.RAb) (n : ℕ) :
    Part.preimage 0 (Adic.mk n A) = Part.image ⊤ (n • 𝟙 A) := by
  have ex : ExactPair (n • 𝟙 A) (Adic.mk n A) := ExactPair.cokernel _
  have h : imageSubobject (n • 𝟙 A) = kernelSubobject (Adic.mk n A) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp ex.exact
  rw [← Part.bot_eq_zero, ← Subobject.part_kernel, ← Subobject.part_image, h]

omit [P.Saturated] in
theorem denom_eq_h (f : X ⟶ Y) :
    f.denom = h (Part.image ⊤ (X.incl ≫ f.arch.hom)) Y.L := by
  rw [Part.image_comp, h_image]
  rfl

/-- Rank on reduction modulo n equals denominator after dividing by n. -/
theorem Hom.erk_red_map (f : X ⟶ Y) (hf : f.Integral) (n : ℕ) (hn : 0 < n) :
    erk (Adic.Red.map n (f.disc hf)) = ((n : ℚ)⁻¹ • f).denom := by
  let u := ((n : ℚ)⁻¹ • 𝟙 Y.arch).hom
  let i := Y.incl ≫ u
  have un : n • u = 𝟙 _ := by
    dsimp only [u]
    rw [← Ban.nsmul_hom, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity), Ban.id_hom]
  have : Mono u := mono_of_mono_fac (show u ≫ (n • 𝟙 _) = 𝟙 _ by simpa)
  have : Mono i := by unfold i; infer_instance
  have e₁ : (n • 𝟙 _) ≫ i = Y.incl := by
    rw [Preadditive.nsmul_comp, Category.id_comp]
    rw [show i = Y.incl ≫ u from rfl, ← Preadditive.comp_nsmul, un, Category.comp_id]
  have e₂ : f.disc hf ≫ i = X.incl ≫ ((n : ℚ)⁻¹ • f).arch.hom := by
    dsimp only [i, u]
    rw [disc_incl_assoc, ← Ban.comp_hom, Linear.comp_smul, Category.comp_id, smul_arch]
  rw [erk_eq, ← Part.image_top (Adic.mk n X.disc), ← Part.image_comp,
    Adic.Red.mk_map, Part.image_comp, h_image, pre_mk,
    ← h_image_of_mono _ _ i, ← Part.image_comp, ← Part.image_comp,
    e₁, e₂, denom_eq_h]
  rfl

theorem Hom.erk_red_map_le (f : X ⟶ Y) (hf : f.Integral) (n : ℕ) (hn : 0 < n) :
    erk (Adic.Red.map n (f.disc hf)) ≤ ENNReal.ofReal (f.rank * Real.log n) := by
  rw [erk_red_map f hf n hn]
  exact le_trans (f.denom_inv_smul_le n hn) (by rw [hf.denom_eq_zero, zero_add])

theorem elen_red (X : Lat P) (n : ℕ) (hn : 0 < n) :
    elen (Adic.Red n X.disc) = ENNReal.ofReal (X.dim * Real.log n) := by
  have k := Hom.erk_red_map (𝟙 X) (integral_id _) n hn
  rw [id_disc, Adic.Red.map_id, erk_id] at k
  exact k.trans (D_inv_natCast X n hn)

theorem entropy_red (X : Lat P) (n : ℕ) (hn : 0 < n) :
    (Adic.Red n X.disc).entropy = ENNReal.ofReal (X.dim * Real.log n) := elen_red X n hn

open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type*} {u : I → ℝ} {X Y : I → Lat P} {f : ∀ i, X i ⟶ Y i}

theorem DenomTame.bound (h : DenomTame u f) :
    ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| ≤ t →
      (f i).denom ≤ err t + ENNReal.ofReal ((f i).rank * Q t) := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q, fun t ht i hi ↦ ?_⟩
  obtain ⟨m, hm, le, den⟩ := hQ t ht
  apply ((f i).denom_le_nsmul m hm).trans
  exact add_le_add (den i hi) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (by positivity)).mpr le)
      (f i).rank_nonneg))

theorem tendsto_err : Tendsto err atTop (𝓝 0) := by
  simpa using! (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero)

theorem DenomTame.denom_limit_of_mul {l : Filter I} (h : DenomTame u f)
    (hu : Tendsto u l atTop)
    (hr : ∀ Q : Growth, Tendsto (fun i ↦ (f i).rank * Q (u i)) l (𝓝 0)) :
    Tendsto (fun i ↦ (f i).denom) l (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := h.bound
  have hh := (tendsto_err.comp hu).add (ENNReal.tendsto_ofReal (hr Q))
  rw [ENNReal.ofReal_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ ↦ bot_le)) ?_
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with i hi
  exact hQ (u i) hi i (by rw [abs_of_nonneg (by linarith)])

theorem DenomTame.denom_limit {l : Filter I} (h : DenomTame u f)
    (hu : Tendsto u l atTop) {C : ℝ}
    (hr : ∀ᶠ i in l, (f i).rank ≤ C * Real.exp (-u i)) :
    Tendsto (fun i ↦ (f i).denom) l (𝓝 0) := by
  refine h.denom_limit_of_mul hu fun Q ↦ ?_
  have hh := (Q.tendsto_mul_exp_neg.comp hu).const_mul C
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun i ↦ mul_nonneg (f i).rank_nonneg (Q.nonneg _))) ?_
  filter_upwards [hr] with i hi
  exact (mul_le_mul_of_nonneg_right hi (Q.nonneg _)).trans (by dsimp; ring_nf; rfl)

theorem Tame.denom_limit {l : Filter I} (h : Tame u f)
    (hu : Tendsto u l atTop) {C : ℝ}
    (hr : ∀ᶠ i in l, (f i).rank ≤ C * Real.exp (-u i)) :
    Tendsto (fun i ↦ (f i).denom) l (𝓝 0) := h.denom.denom_limit hu hr

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
