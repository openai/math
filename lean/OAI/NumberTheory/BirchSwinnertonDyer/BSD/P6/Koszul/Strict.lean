module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.KoszulStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Object
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Exactness for coefficients

In growth germs we retain SES for a ball-compatible SES of static
coefficients. Indeed we have it even speed by speed; bounded products
preserve all the needed properties, and on the resulting towers we can
just use germ exactness. We also establish ball compatibility for the
flag sequence

`Y → W/lo → W/hi`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

namespace Koszul

open _root_.CategoryTheory CategoryTheory Limits P3 Vol Ban

variable {P : Probe} [P.Saturated]
variable {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}

/-- A ball-compatible SES. A slack factor in the quotient (after
complexification) is allowed in the ball-lifting direction. -/
structure Strict (f : X ⟶ Y) (g : Y ⟶ Z) (c : ℝ) : Prop where
  isometric : Isometric f
  exact : range f = ker g
  small : ocost g 0 = 0
  fills : Fills g c

namespace Strict

variable {f : X ⟶ Y} {g : Y ⟶ Z} {c : ℝ}

lemma zero (h : Strict f g c) : f ≫ g = 0 :=
  range_le_ker_iff.mp h.exact.le

private lemma exact_iff (hf : Isometric f) (hg : Epi g.hom) :
    range f = ker g ↔ IsSES f.hom g.hom := by
  rw [Space.ext_iff, hf.range_sub, sub_ker]
  constructor
  · intro e
    refine ⟨⟨?_, (ShortComplex.exact_iff_image_eq_kernel _).mpr e⟩, hf.mono_hom, hg⟩
    exact Subobject.image_le_kernel_iff.mp e.le
  · exact fun h ↦ (ShortComplex.exact_iff_image_eq_kernel _).mp h.exact

lemma ses (h : Strict f g c) : IsSES f.hom g.hom :=
  (exact_iff h.isometric h.fills.epi_hom).mp h.exact

lemma complex {X Y Z : Ban ℝ P} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Strict f g 1) :
    Strict f.complex g.complex 2 where
  isometric := h.isometric.complex
  exact := (exact_iff h.isometric.complex h.fills.complex.epi_hom).mpr
    ((ses_complex_iff ..).mpr h.ses)
  small := (ocost_complex_zero_iff ..).mpr h.small
  fills := h.fills.complex

lemma quotient (V : X.Space) : Strict V.ι V.π 1 where
  isometric := V.isometric_ι
  exact := by simp
  small := V.ocost_π
  fills := FlagBan.fills_one_π V

lemma product {I : Type} [Countable I]
    {X Y Z : I → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, Strict (f i) (g i) c) (hf : CanMapPi f) (hg : CanMapPi g) :
    Strict (bmapPi _ hf) (bmapPi _ hg) c where
  isometric := Isometric.bpi (fun i ↦ (h i).isometric) _
  small := (ocost_bmapPi_eq_zero _).mpr fun i ↦ (h i).small
  fills := Fills.bpi (fun i ↦ (h i).fills) _
  exact := by
    apply le_antisymm
    · apply range_le_ker_iff.mpr
      apply bpi_ext
      intro i
      rw [zero_comp, Category.assoc, bmapPi_bπ, ← Category.assoc, bmapPi_bπ,
        Category.assoc, (h i).zero, comp_zero]
    let K := Ban.ker (bmapPi _ hg)
    have e : K.ι ≫ bmapPi _ hg = 0 := ker_ι_comp _
    have r (i) : range (K.ι ≫ bπ _ i) ≤ range (f i) := by
      rw [(h i).exact, range_le_ker_iff, Category.assoc,
        ← bmapPi_bπ _ hg, ← Category.assoc, e, zero_comp]
    choose l hl using fun i ↦ (h i).isometric.exists_lift _ (r i)
    have hs (i) : ocost (l i) 0 = 0 := by
      rw [← (h i).isometric.ocost_comp, hl]
      exact bot_unique ((K.ocost_ι_comp ..).trans (ocost_bπ ..).le)
    have el : bliftPi _ (canLiftPi_of_ocost_zero hs) ≫ bmapPi _ hf = K.ι := by
      refine bpi_ext (fun i ↦ ?_)
      rw [Category.assoc, bmapPi_bπ, ← Category.assoc, bliftPi_bπ, hl]
    change K ≤ _
    rw [← K.range_ι, ← el, range_comp]
    exact Space.push_le_range ..

end Strict

/-! ### Realization -/

open Depth Precision Germ

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [HasTower C]
  [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]
  {E : Type*} [Category* E] [HasColimitsOfShape Speed E]
  {X Y Z : EntCat C} {f : X ⟶ Y} {g : Y ⟶ Z}
  {a : stage X ⟶ stage Y} {b : stage Y ⟶ stage Z}
  (F : Entire C ⥤ E)

private def speedMap (hf : ∀ s, Acts f s s a) :
    stages X ⋙ F ⟶ stages Y ⋙ F where
  app _ := F.map a
  naturality s t e := by
    change F.map (raise X (leOfHom e)) ≫ F.map a = F.map a ≫ F.map (raise Y (leOfHom e))
    rw [← F.map_comp, ← F.map_comp, (hf s).square (hf t) (leOfHom e) (leOfHom e)]

private lemma growth_eq (hf : ∀ s, Acts f s s a) :
    (growth F).map f = colim.map (speedMap F hf) := by
  apply growth_ext
  intro s
  rw [(hf s).naturality]
  exact (colimit.ι_map (speedMap F hf) s).symm

private lemma ses_growth [Abelian E] [HasExactColimitsOfShape Speed E]
    (hf : ∀ s, Acts f s s a) (hg : ∀ s, Acts g s s b)
    (h : IsSES (F.map a) (F.map b)) :
    IsSES ((growth F).map f) ((growth F).map g) := by
  rw [growth_eq F hf, growth_eq F hg]
  have h' : IsSES (speedMap F hf) (speedMap F hg) := .of_app fun _ ↦ h
  exact h'.map colim

end

lemma Strict.realization (i : Index) (D : Disk) (S : RList)
    {X Y Z : Ban ℂ P} {f : X ⟶ Y} {g : Y ⟶ Z}
    {c : ℝ} (h : Strict f g c) (hf : Tame f) (hg : Tame g) :
    IsSES ((growth (O i D)).map (S.coefficient f hf))
      ((growth (O i D)).map (S.coefficient g hg)) := by
  have hu : CanMapPi (fun _ : S ↦ f) :=
    canMapPi_of_ocost_zero (fun _ ↦ h.isometric.ocost)
  have hv : CanMapPi (fun _ : S ↦ g) :=
    canMapPi_of_ocost_zero (fun _ ↦ h.small)
  have hp := product (fun _ ↦ h) hu hv
  refine ses_growth _ ?_ ?_ (ses_O_const i D (.of_ocost_zero hp.isometric.ocost)
    (.of_ocost_zero hp.small) hp.ses)
  · exact fun _ ↦ S.at_coefficient _ _ _ _ _ (bmapPi_bπ _ hu)
  · exact fun _ ↦ S.at_coefficient _ _ _ _ _ (bmapPi_bπ _ hv)

/-! ### Flag as kernel -/

open Probe RAb

variable (W : FlagBan ℝ P)

/-- Canonical arrow from a flagged minor into the lower quotient. -/
def embed : W.Y ⟶ W.lo.quot :=
  inv (coimageArrow W.π) ≫ Space.quotMap W.ι le_rfl

lemma π_embed : W.π ≫ embed W = W.ι ≫ W.lo.π := by
  nth_rw 1 [← π_coimageArrow W.π]
  rw [Category.assoc, embed, IsIso.hom_inv_id_assoc, Space.π_quotMap]

private lemma range_embed : range (embed W) = W.hi.push W.lo.π := by
  rw [← Space.push_top, ← range_eq_top_of_epi W.π, ← range_comp,
    π_embed, range_comp, W.range_ι]

private lemma minor_ball (r) :
    W.Y.ball r = ⨅ s, ⨅ _ : r < s, (W.A.ball s).image W.π.hom := by
  apply le_antisymm
  · refine le_iInf₂ fun _ hrs ↦ ?_
    by_cases hr : 0 < r
    · exact W.tight_real hr (by simpa)
    · exact (W.Y.gauge.ball_nonpos (le_of_not_gt hr)).le.trans bot_le
  · refine le_trans ?_ (W.Y.gauge.rightCont r).le
    refine iInf₂_mono fun s _ ↦ Part.image_le_iff.mpr ?_
    intro _ _ hx
    simpa using send_of_ocost_eq_zero W.ocost_π hx

private lemma isometric_embed : Isometric (embed W) := by
  have e : Part.preimage 0 W.lo.π.hom =
      (Part.preimage 0 W.π.hom).image W.ι.hom := by
    rw [← Part.bot_eq_zero, ← Part.bot_eq_zero,
      ← part_ker, Space.ker_π, Space.part, W.lo_sub, Subobject.part_push,
      Subobject.part_kernel]
  intro r
  suffices h : ((W.lo.quot.ball r).preimage (embed W).hom).preimage W.π.hom =
      (W.Y.ball r).preimage W.π.hom by
    simpa using congrArg (fun p => Part.image p W.π.hom) h
  rw [← Part.preimage_comp, ← comp_hom, π_embed, comp_hom,
    Space.quot_ball, minor_ball]
  simp_rw [Part.preimage_iInf]
  refine iInf_congr fun s ↦ iInf_congr fun _ ↦ ?_
  rw [Part.preimage_comp, Part.preimage_image, Part.preimage_image, e,
    add_comm (W.obj.ball s), Part.preimage_image_add, W.isometric, add_comm]

lemma Strict.embed_further : Strict (embed W) (further W.lo_hi) 1 where
  isometric := isometric_embed W
  exact := by rw [ker_further, range_embed]
  small := ocost_further _
  fills := by
    intro r s _ hrs
    refine (W.hi.quot_le_image (show r < s by simpa using hrs)).trans ?_
    rw [← π_further W.lo_hi, comp_hom, Part.image_comp]
    exact Part.image_mono _ (W.lo.image_le_quot s)

lemma tame_embed : Tame (embed W) :=
  .of_ocost_zero (Strict.embed_further W).isometric.ocost

/-! ### Exact runs -/

namespace Run

variable {C : Type*} [Category* C] [Abelian C]

/-- The static action preserves (ball-compatible) SES. -/
def Exact (r : Run P C) : Prop :=
  ∀ {X Y Z : Ban ℝ P} {f : X ⟶ Y} {g : Y ⟶ Z}, Strict f g 1 →
    ∀ S hf hg, IsSES (r.sta S f hf) (r.sta S g hg)

variable {r : Run P C}

lemma Exact.epi (h : r.Exact) {X : Ban ℝ P} (V : X.Space) (S : RList) :
    Epi (r.sta S V.π (.of_ocost_zero V.ocost_π)) :=
  (h (Strict.quotient V) S (.of_ocost_zero V.ocost_ι) _).epi

lemma Exact.flag (h : r.Exact) (W : FlagBan ℝ P) (S : RList) :
    IsSES (r.sta S _ (tame_embed W)) (r.sta S _ (tame_further W.lo_hi)) :=
  h (Strict.embed_further W) S _ _

end Run
end Koszul
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
