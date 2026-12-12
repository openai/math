module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.HeckeIteration
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Forms
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# WeightCondition from automorphic forms
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence Groups PurePeriod Analytic AG CategoryTheory _root_.AlgebraicGeometry PSpace Filter

variable (ι : Type) [Finite ι]

abbrev cpModel (k : Fieldlet) : Model (qmodel (CP ι)) k := ⟨_,relCart ι k.top⟩

lemma descend {X : Scheme.{0}} (x : X.pt ℂ) (k : Fieldlet)
    (h : ∀ σ, Fixes σ k.E → Takes σ x x) : ∃ y : X.pt k.E, y.map (algebraMap k.E ℂ) = x := by
  apply (Scheme.pt.exists_map_field_iff ..).mpr
  rintro _ ⟨r,rfl⟩
  have e (σ) (f : Fixes σ k.E) : σ.toRingHom (x.eval r) = x.eval r := by
    rw [← Scheme.pt.eval_map, h _ f]
  exact isRationalPoint_iff.mp e

lemma cpSpot (k : Fieldlet) (x : CP ι) :
    (relSnd ι (Sp k.E)).pt ((cpModel ι k).spot x) = x := by
  rw [Model.spot_def]
  change (relSnd _ _).pt ((relCart ι k.top).hom.pt _) = x
  rw [← Scheme.pt.pt_comp, relCart_snd, qpoints_val]
  change (relSnd _ _).pt ((relCart ι (Sp.map (algebraMap qbar ℂ))).hom.pt _) = x
  rw [← Scheme.pt.pt_comp, relCart_snd]
  exact (relPtEquiv ι (Sp.pt (.id ℂ))).apply_symm_apply x

omit [Finite ι] in
lemma rep (x : CP ι) (k : Fieldlet) (h : ∀ σ, Fixes σ k.E → Takes σ x x) :
    ∃ v, PSpace.Rep x v ∧ ∀ i, v i ∈ k.E := by
  obtain ⟨y,rfl⟩ := descend x k h
  obtain ⟨w,hw⟩ := exists_rep y
  exact ⟨_,hw.map _,fun i => (w i).property⟩

open Matrix in
public lemma flees {s : PureDomain} (V : PeriodQuotient s) [QForm V.X] (F : Forms V) (t : s.H)
    (q : ℚ) (hq : 1 < |q|)
    (eigen : ∃ v, v ≠ 0 ∧ s.r t.val *ᵥ v = (q:ℂ) • v) :
    HeckeEscape V t := by
  intro k M x b h
  obtain ⟨l,drop,i,j⟩ := ((M.drop (cpModel _ k) F.qmorph).and
    ((eventually_ge_atTop k).and (eventually_ge_atTop b))).exists
  obtain ⟨g,hg⟩ := drop i
  apply F.weightCondition _ t.property q hq eigen x l.E
  intro n
  apply rep _ _ l
  intro σ hσ
  have p := (M.takes_raise_iff i hσ _ _).mpr (h σ (Fieldlet.fix_down j hσ) n)
  exact (p.send g (hg _) (hg _)).send _ (cpSpot ..) (cpSpot ..)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
