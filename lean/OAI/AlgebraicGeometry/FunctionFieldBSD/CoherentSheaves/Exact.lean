module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient

/-!
# Short exact sequences of bundles

`injective/surjective/exact` hypotheses refer throughout to stalks.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {A B C M : X.Mod} {i : A.Hom B} {p : B.Hom C}

lemma Hom.shortExact_coker (i : A.Hom B) (hi : ∀ x, Injective (i x)) :
    ShortExact i i.range.mkQ where
  inj := hi
  exact x := LinearMap.exact_map_mkQ_range (i x)
  surj := i.range.mkQ_surjective

namespace ShortExact

private lemma wes : ShortExact i p ↔ OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.SES i p :=
  ⟨fun h => ⟨h.inj,h.exact,h.surj⟩, fun h => ⟨h.inj,h.exact,h.surj⟩⟩

lemma pb (h : ShortExact i p) (hC : C.VB) (f : Y ⟶ X) :
    ShortExact (i.pb f) (p.pb f) :=
  wes.mpr ((wes.mp h).pullVB hC f)

lemma pb_flat (h : ShortExact i p) (f : Y ⟶ X) [Flat f] :
    ShortExact (i.pb f) (p.pb f) := by
  refine wes.mpr ((wes.mp h).pull f ?_)
  intro y
  let := (f.map𝒪 y).toAlgebra
  have : Module.Flat (X.𝒪 (f y)) (Y.𝒪 y) := Flat.stalkMap f y
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (h.inj _)

lemma twist (h : ShortExact i p) (L : X.Line) :
    ShortExact (i.twist L) (p.twist L) :=
  ⟨h.inj,h.exact,h.surj⟩

lemma lTensor (h : ShortExact i p) (M : X.Mod) (hvb : M.VB ∨ C.VB) :
    ShortExact ((Hom.id M).tensor i) ((Hom.id M).tensor p) where
  inj x := by
    change Injective ((i x).lTensor (M x))
    rcases hvb with hm|hc
    · have := (hm x).free
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (h.inj x)
    · have := (hc x).free
      exact LinearMap.lTensor_injective_of_exact_of_flat _ (h.surj x) _ (h.inj x) (h.exact x) _
  exact x := lTensor_exact _ (h.exact x) (h.surj x)
  surj x := LinearMap.lTensor_surjective _ (h.surj x)

lemma rTensor (h : ShortExact i p) (M : X.Mod) (hvb : M.VB ∨ C.VB) :
    ShortExact (i.tensor (Hom.id M)) (p.tensor (Hom.id M)) where
  inj x := (LinearMap.lTensor_inj_iff_rTensor_inj _ (i x)).mp ((h.lTensor M hvb).inj x)
  exact x := rTensor_exact _ (h.exact x) (h.surj x)
  surj x := LinearMap.rTensor_surjective _ (h.surj x)

lemma vb_middle (h : ShortExact i p) (ha : A.VB) (hc : C.VB) : B.VB :=
  (wes.mp h).vb_middle ha hc

lemma vb_left (h : ShortExact i p) (hb : B.VB) (hc : C.VB) : A.VB :=
  (wes.mp h).vb_left hb hc

lemma finrank_middle (h : ShortExact i p) (ha : A.VB) (hc : C.VB) (x : X) :
    Module.finrank (X.𝒪 x) (B x) =
      Module.finrank (X.𝒪 x) (A x) + Module.finrank (X.𝒪 x) (C x) :=
  (wes.mp h).rank ha hc x

lemma qc_left (h : ShortExact i p) (hb : B.QC) (hc : C.QC) : A.QC :=
  .of_left_exact i p h.inj h.exact hb hc

lemma qc_right (h : ShortExact i p) (ha : A.QC) (hb : B.QC) : C.QC :=
  .of_right_exact i p h.exact h.surj ha hb

lemma fp_left [IsLocallyNoetherian X] (h : ShortExact i p) (hb : B.FP) (hc : C.QC) :
    A.FP :=
  .of_injective i h.inj (h.qc_left hb.qc hc) hb

lemma fp_right [IsLocallyNoetherian X] (h : ShortExact i p) (ha : A.QC) (hb : B.FP) :
    C.FP :=
  .of_surj_qc p h.surj hb (h.qc_right ha hb.qc)

/-- Change the right term. -/
lemma equiv_right (h : ShortExact i p) (e : C.Equiv M) :
    ShortExact i (e.toHom.comp p) where
  inj := h.inj
  exact x b := (map_eq_zero_iff _ (e x).injective).trans (h.exact x b)
  surj x := (e x).surjective.comp (h.surj x)

/-- Change the left term. -/
lemma equiv_left (h : ShortExact i p) (e : M.Equiv A) :
    ShortExact (i.comp e.toHom) p where
  inj x := (h.inj x).comp (e x).injective
  exact x b := (h.exact x b).trans (by
    change b ∈ Set.range (i x) ↔ b ∈ Set.range (i x ∘ e x)
    rw [(e x).surjective.range_comp])
  surj := h.surj

end ShortExact
end OAI.NumberTheory.Transcendence.ModSh
