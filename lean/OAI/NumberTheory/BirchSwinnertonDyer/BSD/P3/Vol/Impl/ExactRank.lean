module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Fubini


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl
open Ban

variable [P.Saturated] {X Y : Ban 𝕜 P}

section Canonical

variable (S : X.Space)

private theorem canonical_ses : IsSES S.ι.hom S.π.hom := S.sub.subSC_shortExact.ses

private theorem finite_quot (hX : X.Finite) : S.quot.Finite :=
  finite_of_range_eq_top hX S.π (range_eq_top_of_epi _)

private theorem shrink (hS : S.Finite) (hQ : S.quot.Finite) : X.Finite := by
  let D := X.ball 1
  let U := X.ball (1/4)
  let V := S.obj.ball (1/4)
  have hs : U + V.image S.ι.hom ≤ X.ball (1/2) := by
    have : V.image S.ι.hom ≤ U := Part.image_le_iff_le_preimage.mpr le_rfl
    refine (add_le_add le_rfl this).trans ?_
    rw [show (1:ℝ)/2 = 1/4 + 1/4 by norm_num]
    exact X.gauge.add_ball (by norm_num) (by norm_num)
  refine finite_of_shrink (s := 1/2) (t := 1) (by norm_num) (by norm_num)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩) ((h_anti_right D hs).trans
      (cost_upper (canonical_ses S).toExactPair D U V)))
  · exact ne_top_of_le_ne_top (hQ.isLC.h_ball 1 (by norm_num : (0:ℝ) < 1/8))
      (h_mono (S.image_le_quot _) (S.quot_le_image (by norm_num)))
  · have h : D - U ≤ X.ball (1 + 1/4) := by
      unfold D U
      rw [sub_eq_add_neg]
      simpa [Ban.ball] using X.gauge.add_ball (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1/4)
    exact ne_top_of_le_ne_top
      (hS.isLC.h_ball _ (by norm_num)) (h_mono_left (Part.preimage_mono _ h) V)

private theorem rank_canonical : X.rank = S.obj.rank + S.quot.rank := by
  by_cases h : X.Finite
  · have h₁ := S.finite h
    have h₂ := finite_quot S h
    apply (ENNReal.toReal_eq_toReal_iff' h.rank_ne_top (ENNReal.add_ne_top.mpr
      ⟨h₁.rank_ne_top, h₂.rank_ne_top⟩)).mp
    rw [ENNReal.toReal_add h₁.rank_ne_top h₂.rank_ne_top,
      toReal_rank, toReal_rank, toReal_rank]
    exact FiniteBan.dim_ses_finite h₁ h h₂ (canonical_ses S)
  · rw [show X.rank = ⊤ from not_not.mp (mt finite_iff.mpr h)]
    refine (not_not.mp (mt ENNReal.add_ne_top.mp ?_)).symm
    rintro ⟨h₁,h₂⟩
    exact h (shrink S (finite_iff.mpr h₁) (finite_iff.mpr h₂))

end Canonical

private theorem rank_ses {Z : Ban 𝕜 P} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f.hom g.hom) :
    Y.rank = X.rank + Z.rank := by
  have := h.epi
  let i := kerLift g f (Ban.hom_ext h.zero)
  have : Epi i.hom := (exact_iff_epi_kerLift f g h.zero).mp h.exact
  have : Mono (i.hom ≫ (Ban.ker g).ι.hom) := by
    rw [← comp_hom, kerLift_ι]
    exact h.mono
  have : Mono i.hom := mono_of_mono _ (Ban.ker g).ι.hom
  have : IsIso i := (isIso_hom_iff _).mp (isIso_of_mono_of_epi _)
  rw [rank_iso (asIso i), ← rank_iso (asIso (coimageArrow g))]
  exact rank_canonical _

theorem rank_ses' {Z : Ban 𝕜 P} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (h : IsSES f g) : Y.rank = X.rank + Z.rank :=
  rank_ses (X := X.real) (Y := Y.real) (Z := Z.real)
    (f := homOf f) (g := homOf g) h

private theorem rk_eq (hX : X.Finite) (f : X ⟶ Y) :
    rk f = (Ban.ker f).quot.rank := by
  have e : range ((Ban.ker f).π ≫ coimageArrow f) = range (coimageArrow f) := by
    rw [range_comp, range_eq_top_of_epi, Space.push_top]
  rw [π_coimageArrow] at e
  rw [rk, e, ← rk]
  exact le_antisymm (rk_le_source _) (rank_le_rk_of_mono (finite_quot _ hX) _)

theorem rank_nullity (hX : X.Finite) (f : X ⟶ Y) :
    X.rank = (Ban.ker f).rank + rk f := by
  rw [rk_eq hX]
  exact rank_canonical _

private def coimageIso (f : X ⟶ Y) : (Ban.ker f).quot.obj ≅ image f.hom :=
  have := strongEpi_of_epi (Ban.ker f).π.hom
  image.isoStrongEpiMono (Ban.ker f).π.hom (coimageArrow f).hom (π_coimageArrow_hom _)

omit [P.Saturated] in
theorem finite_iso {X Y : P.RAb} (hX : FiniteBan X) (e : X ≅ Y) :
    FiniteBan Y :=
  ⟨hX.lc.iso e, ⟨hX.banach.induced (inv e.hom) (hX.banach.isClosed_iso _)
    _ (hX.banach.scalar.inter_transport e).inv⟩⟩

theorem finite_image (hX : X.Finite) (f : X ⟶ Y) :
    FiniteBan (image f.hom) :=
  finite_iso (finite_quot _ hX) (coimageIso f)

theorem rk_toReal_eq_dim_image (hX : X.Finite) (f : X ⟶ Y) :
    (rk f).toReal = Vol.dim (image f.hom) := by
  rw [rk_eq hX, toReal_rank]
  exact FiniteBan.dim_iso (finite_quot _ hX) (finite_image hX f) (coimageIso f)

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
