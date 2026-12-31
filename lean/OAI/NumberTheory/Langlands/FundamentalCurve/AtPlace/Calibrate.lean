module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.RealModel
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.QuadraticArc
import OAI.NumberTheory.Langlands.LocalArc.LocalArcCommon

/-!
# Comparing archimedean charts
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  {b : LocalArc P Q}

open Langlands.LocalWeil

private lemma complex_above (b : LocalArc P Q) (cv : absDegree v.Comp = 2) :
    absDegree w.Comp = 2 := by
  rcases absDegree_arch w.Comp with rw|cw
  · exfalso
    apply AbsGal.archConj_ne_one rw
    apply b.g.injective_galMap (b.g.base.finite_of_continuous_local b.continuous)
    rw [map_one]
    exact AbsGal.eq_one_of_complex cv _
  · exact cw

section
variable [HasPicard K] [Singles K]
  {L : Type} [Field L] [NumberField L] {ι'' : ClosureHom ℚ L}
  {u : InfinitePlace L} {R : Prolong K ι'' u}
  {c : LocalArc Q R} {X : Chart P} {Y : Chart Q} {Z : Chart R}

omit [HasPicard K] [Singles K] in
private lemma wm (b : LocalArc P Q) (c : LocalArc Q R) (x) :
    map (c.comp b).g (c.comp b).continuous x =
      map b.g b.continuous (map c.g c.continuous x) := by
  have eg := LocalArc.comp_g c b
  rw [← map_comp_apply]
  congr 2

lemma Along.comp (hb : Along b X Y) (hc : Along c Y Z) : Along (c.comp b) X Z := by
  intro x
  rw [LocalArc.comp_map, ContinuousMonoidHom.coe_comp,Function.comp_apply,
      hc,hb,wm]


lemma Along.lower (h : Along (c.comp b) X Z) (hc : Along c Y Z) (z) :
    b.map (Y.ρ (ofComplex _ z)) = X.ρ (map b.g b.continuous (ofComplex _ z)) := by
  have e := h (ofComplex _ (c.g.archTwistUnits z))
  rwa [LocalArc.comp_map, ContinuousMonoidHom.coe_comp,Function.comp_apply,hc,wm,
    map_ofComplex c.g,c.g.archTwistUnits_involutive c.continuous] at e

end

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [HasPicard K] [Singles K] [PicardLaws K] [SingledKernel K] [LocalLaws K]
  {X : Chart P} {Y : Chart Q}

lemma Along.calibrated [GlobalWeilLaws] [WeilLocalization] (hb : Along b X Y) (cw : absDegree w.Comp = 2) :
    X.Calibrated := by
  intro L _ _ ι'' u R c cu Z x
  obtain ⟨M,_,_,ιM,(t|t),S,b',c',e⟩ := b.common c
  · cases b'.restrict
  have ct := complex_above b' cw
  obtain ⟨T⟩ := complex_chart S ct
  have h := hb.comp (complex_calibrated cw Y b' ct T)
  rw [e] at h
  obtain ⟨z,rfl⟩ := surjective_ofComplex cu x
  exact h.lower (complex_calibrated cu Z c' ct T) z

lemma Chart.Calibrated.moves (h : X.Calibrated) (k : Y.Calibrated)
    (b : LocalArc P Q) (z) :
    b.map (Y.ρ (ofComplex _ z)) = X.ρ (map b.g b.continuous (ofComplex _ z)) := by
  rcases absDegree_arch w.Comp with rw|cw
  · obtain ⟨L,_,_,ι'',u,R,c,cu,-⟩ := quadratic_arc Q rw
    obtain ⟨Z⟩ := complex_chart R cu
    exact (h (c.comp b) cu Z).lower (k c cu Z) z
  · exact h b cw Y _

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
