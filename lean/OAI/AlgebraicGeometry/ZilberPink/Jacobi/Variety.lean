module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Arith.Relative
public import OAI.NumberTheory.Transcendence.Geo.An.SolAff
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.AlgebraicGeometry.ZilberPink.AG.Line
public import OAI.AlgebraicGeometry.ZilberPink.AG.Imm
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry _root_.Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic PeriodBounds.MarkedSystems
open scoped TensorProduct

section

variable {R : Type} [CommRing R] {f : R →+* ℂ}
  {X : SchFT R} {Y : SchFT ℂ} (a : SFT.Cart (Sp.map f) Y X)

lemma holAt_ratEquiv (y : Y.ratPt) : HolAt a.ratEquiv y :=
  regAt_subtype.mpr ((a.hom.regAt_pt _).comp regAt_subtype_val)

lemma holAt_ratEquiv_symm (x : X.pt (Sp.pt f)) : HolAt a.ratEquiv.symm x := by
  refine regAt_subtype.mpr (a.pb.regAt_pt_iff.mpr ⟨?_,?_⟩)
  · exact regAt_subtype_val.congr (.of_forall fun z =>
      congrArg Subtype.val (a.ratEquiv.apply_symm_apply z).symm)
  · exact regAt_const.congr (.of_forall fun z => (a.ratEquiv.symm z).property.symm)

end

section

variable {S T U : Scheme} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
  {A : SFT S} {B : SFT T} {C : SFT U}

/-- Cartesian triangle completion (compare Along `IsCart.lift`). -/
def cartTri (a : SFT.Cart w A C) (b : SFT.Cart v B C) (e : u ≫ v = w) :
    SFT.Cart u A B where
  hom := b.pb.lift a.hom (A.π ≫ u) (by rw [Category.assoc, e, a.over])
  pb := .of_right (by rw [b.pb.lift_fst, e]; exact a.pb) (b.pb.lift_snd ..) b.pb

@[reassoc] lemma cartTri_hom (a : SFT.Cart w A C) (b : SFT.Cart v B C) (e : u ≫ v = w) :
    (cartTri a b e).hom ≫ b.hom = a.hom :=
  b.pb.lift_fst ..

end

variable (H J : Hall)

abbrev hallCart := SFT.affCart H.E ℂ H.A

lemma hall_int : IsIntegral (Sp (ℂ ⊗[H.E] H.A)) := by
  let := H.geometric ℂ
  let := (Algebra.TensorProduct.comm H.E ℂ H.A).injective.isDomain _
  infer_instance

instance : Var H.Pt where
  model := SFT.aff ℂ (ℂ ⊗[H.E] H.A)
  model_reduced := by
    have := hall_int H; exact inferInstanceAs (IsReduced (Sp (ℂ ⊗[H.E] H.A)))
  points := (Sol.ptEquiv _ _).trans (hallCart H).ratEquiv.symm
  hol_points _ := (holAt_ratEquiv_symm _ _).comp (Sol.regAt_ptEquiv _)
  hol_points_symm _ := (Sol.regAt_ptEquiv_symm _).comp (holAt_ratEquiv _ _)

instance : IsAffine (model H.Pt).X := inferInstanceAs (IsAffine (Sp _))
instance : IsIntegral (model H.Pt).X := hall_int H

instance : Smooth (model H.Pt).π := by
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr ?_
  exact RingHom.smooth_algebraMap.mpr inferInstance

lemma hall_points (x : H.Pt) :
    (hallCart H).hom.pt (points H.Pt x).val = x.pt :=
  congrArg Subtype.val ((hallCart H).ratEquiv.apply_symm_apply _)

attribute [local instance] qbAlg

abbrev hallQCart := SFT.affCart H.E qbar H.A

instance : QForm H.Pt where
  qmodel := SFT.aff qbar (qbar ⊗[H.E] H.A)
  qcart := cartTri (hallCart H) (hallQCart H) (by rw [←Sp.map_comp]; rfl)

lemma hall_qpoints (x : H.Pt) :
    (hallQCart H).hom.pt (qpoints H.Pt x).val = x.pt := by
  have e : (qcart H.Pt).hom ≫ (hallQCart H).hom = (hallCart H).hom := cartTri_hom ..
  rw [qpoints_val, ← Scheme.pt.pt_comp, e]
  exact hall_points H x

lemma qmorph_hall (r : H.A) : QMorph (fun x : H.Pt => x r) := by
  refine qmorph_iff_qvalΓ.mpr ⟨Sp.adj (hallQCart H).hom r, fun x => ?_⟩
  rw [qvalΓ, Scheme.pt.evalΓ_adj, hall_qpoints, Sol.toRingHom_pt]
  rfl

lemma morph_hall (r : H.A) : Morph (fun x : H.Pt => x r) :=
  (qmorph_hall H r).morph

@[simp] lemma qconj_hall (σ : QGal) (x : H.Pt) (r : H.A) :
    qconj σ x r = σ (x r) :=
  ((qmorph_hall H r).qconj_apply σ x).symm.trans (qconj_complex ..)

lemma Morph.closedImm_of_appTop {X Y : Type} [Var X] [Var Y] [IsAffine (model X).X]
    {f : X → Y} (hf : Morph f) (h : Function.Surjective hf.arrow.hom.appTop) :
    ClosedImm f := by
  let g := hf.arrow.hom
  have : IsClosedImmersion (Spec.map g.appTop) := IsClosedImmersion.spec_of_surjective _ h
  have : IsClosedImmersion (g ≫ (model Y).X.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]; infer_instance
  have : (model Y).X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (model Y).π]
    infer_instance
  exact ⟨_, hf.onPts_arrow.symm, IsClosedImmersion.of_comp g (model Y).X.toSpecΓ⟩

variable {ι : Type} [Finite ι]

lemma qmorph_hall_coord (r : ι → H.A) :
    QMorph (fun x : H.Pt => fun i => x (r i)) :=
  qmorph_pi_iff.mpr fun _ => qmorph_hall H _

lemma hall_coord_imm (r : ι → H.A) (hr : Algebra.adjoin H.E (Set.range r) = ⊤) :
    ClosedImm (fun x : H.Pt => fun i => x (r i)) := by
  have hf := (qmorph_hall_coord H r).morph
  apply hf.closedImm_of_appTop
  intro y
  let B := ℂ ⊗[H.E] H.A
  obtain ⟨b,rfl⟩ := (Sp.global (R := B)).surjective y
  have hb : b ∈ Algebra.adjoin ℂ (((1 : ℂ) ⊗ₜ[H.E] ·) '' Set.range r) := by
    rw [Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hr]
    trivial
  induction hb using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := h
    have e : Sp.global ((1 : ℂ) ⊗ₜ[H.E] r i) = Sp.adj (hallCart H).hom (r i) :=
      (Sp.adj_map (Algebra.TensorProduct.includeRight (R := H.E) (A := ℂ)).toRingHom (r i)).symm
    rw [e]
    refine ⟨(morph_apply i).section, section_ext (fun x => ?_)⟩
    rw [hf.valΓ_app, Morph.valΓ_section, valΓ, Scheme.pt.evalΓ_adj, hall_points,
      Sol.toRingHom_pt]
    rfl
  | algebraMap a =>
    have e : Sp.global (algebraMap ℂ B a) = Sp.adj (model H.Pt).π a :=
      (Sp.adj_map _ _).symm
    rw [e]
    refine ⟨Sp.adj (model (ι → ℂ)).π a, section_ext (fun x => ?_)⟩
    rw [hf.valΓ_app, valΓ_const, valΓ_const]
  | add _ _ _ _ ih ij =>
    obtain ⟨a,ha⟩ := ih; obtain ⟨b,hb⟩ := ij
    exact ⟨a+b, by rw [map_add,ha,hb,map_add]⟩
  | mul _ _ _ _ ih ij =>
    obtain ⟨a,ha⟩ := ih; obtain ⟨b,hb⟩ := ij
    exact ⟨a*b, by rw [map_mul,ha,hb,map_mul]⟩

variable {H J}

lemma qmorph_hall_hom (f : PeriodBounds.MarkedSystems.Hom H J) : QMorph f.pt := by
  let u := (hallQCart H).hom ≫ Sp.map f.ψ
  have hu : u ≫ (SFT.aff J.E J.A).π = (qmodel H.Pt).π ≫ Sp.map (algebraMap J.E qbar) := by
    let i := (IntermediateField.inclusion f.le).toRingHom
    have e : Sp.map f.ψ ≫ (SFT.aff J.E J.A).π =
        (SFT.aff H.E H.A).π ≫ Sp.map i := by
      change Sp.map _ ≫ Sp.map _ = Sp.map _ ≫ _
      rw [← Sp.map_comp, ← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext f.comm)
    unfold u
    rw [Category.assoc, e, (hallQCart H).over_assoc, ← Sp.map_comp]
    rfl
  let pb := (hallQCart J).pb
  let a : qmodel H.Pt ⟶ qmodel J.Pt := ⟨pb.lift _ _ hu, pb.lift_snd ..⟩
  refine ⟨a, fun x => Subtype.ext (pb.pt_ext ?_ ?_)⟩
  · have e : a.hom ≫ (hallQCart J).hom = (hallQCart H).hom ≫ Sp.map f.ψ :=
      pb.lift_fst ..
    rw [SFT.pt_val, ← Scheme.pt.pt_comp, e, Scheme.pt.pt_comp, hall_qpoints,
      hall_qpoints, Sp.map_pt, Sol.toRingHom_pt]
    rfl
  · exact (a.pt (qpoints H.Pt x)).property.trans (qpoints J.Pt _).property.symm

end OAI.AlgebraicGeometry.ZilberPink.AG
