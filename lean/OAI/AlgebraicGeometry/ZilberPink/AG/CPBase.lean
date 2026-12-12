module

public import OAI.AlgebraicGeometry.ZilberPink.Degree
public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
public import OAI.AlgebraicGeometry.ZilberPink.AG.Line
import OAI.AlgebraicGeometry.ZilberPink.AG.Support

/-!
# Projective space: points, charts

On `OAI.NumberTheory.Transcendence.Analytic.CP` with variety and model as in
`OAI.AlgebraicGeometry.ZilberPink.Degree`. Chart morphism criterion modified
from `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Projective` (`Standard` section).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

instance : Smooth (model (CP I)).π := inferInstanceAs (Smooth (rel I (Sp ℂ)).π)
instance : IsProjective (model (CP I)).π := inferInstanceAs (IsProjective (rel I (Sp ℂ)).π)
instance : IsProper (model (CP I)).π := inferInstanceAs (IsProper (rel I (Sp ℂ)).π)

instance : Smooth (qmodel (CP I)).π := inferInstanceAs (Smooth (rel I (Sp qbar)).π)
instance : IsProjective (qmodel (CP I)).π := inferInstanceAs (IsProjective (rel I (Sp qbar)).π)
instance : IsProper (qmodel (CP I)).π := inferInstanceAs (IsProper (rel I (Sp qbar)).π)

@[simp] lemma relPt_points (p : CP I) : relPt (points (CP I) p) = p := relPt_lift _ _

@[simp] lemma relPt_qpoints (p : CP I) : relPt (qpoints (CP I) p) = p := by
  rw [relPt,qpoints_val, ← Scheme.pt.pt_comp]
  change ((relCart I (Sp.map _)).hom ≫ _).pt _ = _
  rw [relCart_snd]
  exact relPt_points p

lemma qconj_cp (σ : QGal) (p : CP I) :
    qconj σ p = p.map σ.toAlgHom.toRingHom := by
  conv_lhs => rw [← relPt_qpoints (qconj σ p), relPt, qpoints_qconj]
  rw [Scheme.pt.pt_map]
  exact congrArg (fun z : CP I => Scheme.pt.map z _) (relPt_qpoints p)

lemma onPts_relLift (g : (model X).X ⟶ PSpace I) (x : X) :
    onPts (Y := CP I) (relLift _ g) x = g.pt (points X x).val :=
  relPt_relLift g _

lemma morph_cp_iff (f : X → CP I) : Morph f ↔
    ∃ g : (model X).X ⟶ PSpace I, ∀ x, g.pt (points X x).val = f x := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a.hom ≫ relSnd I _, fun x => ?_⟩
    rw [← onPts_relLift, relLift_eta]
  · rintro ⟨g,h⟩
    exact ⟨relLift _ g, funext (fun x => ((onPts_relLift g x).trans (h x)).symm)⟩

lemma qonPts_relLift [QForm X] (g : (qmodel X).X ⟶ PSpace I) (x : X) :
    qonPts (Y := CP I) (relLift _ g) x = g.pt (qpoints X x).val := by
  rw [← relPt_qpoints (qonPts ..), ← pt_qpoints]
  exact relPt_relLift g _

lemma qmorph_cp_iff [QForm X] (f : X → CP I) : QMorph f ↔
    ∃ g : (qmodel X).X ⟶ PSpace I, ∀ x, g.pt (qpoints X x).val = f x := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.hom ≫ relSnd I _, fun x => ?_⟩
    rw [← qonPts_relLift, relLift_eta]
    exact (qpoints _).injective ((pt_qpoints ..).symm.trans (ha x))
  · rintro ⟨g,h⟩
    exact (qmorph_qonPts _).congr (fun x => (qonPts_relLift g x).trans (h x))

lemma zo_inChart (i : I) : ZO {p : CP I | InChart p i} := by
  obtain ⟨g,hg⟩ := (morph_cp_iff (fun p : CP I => p)).mp Morph.id
  refine ⟨_, (g ⁻¹ᵁ chart i).isOpen, Set.ext fun p => ?_⟩
  exact (inChart_iff (x := g.pt (points _ p).val)).symm.trans (by rw [hg]; rfl)

lemma defined_inChart (i : I) : Defined {p : CP I | InChart p i} := by
  intro σ p hp
  rw [qconj_cp]
  exact InChart.map hp _

omit [Finite I] in
private lemma norm_eval {g : (model X).X ⟶ PSpace I} {i : I} (h : ⊤ ≤ g ⁻¹ᵁ chart i)
    (x : X) (j : I) :
    normVec i (g.pt (points X x).val) j = valΓ x (g.appLE _ ⊤ h (ratio i j)) := by
  have hc : InChart (g.pt (points X x).val) i := fun _ _ => h trivial
  rw [hc.normVec_def]
  change Sp.global.symm (((points X x).val.hom ≫ g).appLE _ _ _ _) = _
  rw [← Scheme.Hom.appLE_appTop_apply _ g _ h]
  rfl

lemma morph_chart_iff {f : X → CP I} {i : I} (h : ∀ x, InChart (f x) i) :
    Morph f ↔ ∀ j : {j // j ≠ i}, Morph (fun x => normVec i (f x) j) := by
  rw [morph_cp_iff]
  constructor
  · rintro ⟨g,hg⟩
    have k : ⊤ ≤ g ⁻¹ᵁ chart i :=
      (preimage_supp_subset_iff (X := X) .univ (constr_open (g ⁻¹ᵁ chart i).isOpen)).mp
        (fun x _ => inChart_iff.mp (show InChart (g.pt (points X x).val) i by rw [hg]; exact h _))
    intro j
    simp_rw [← hg, norm_eval k]
    exact morph_valΓ _
  · intro hn
    obtain ⟨g, k, hg⟩ := exists_hom_chart i (fun j => (hn j).section)
    refine ⟨g, fun x => ?_⟩
    have hc : InChart (g.pt (points X x).val) i := fun _ _ => k trivial
    apply hc.ext (h x); intro j
    by_cases e : j = i
    · rw [e, hc.normVec_self, (h x).normVec_self]
    · rw [norm_eval k, hg ⟨j,e⟩, Morph.valΓ_section]

end OAI.AlgebraicGeometry.ZilberPink.AG
