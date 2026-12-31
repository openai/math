module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.PerfectionStage
import OAI.NumberTheory.Langlands.AG.QcqsMap
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Projective

/-!
# Relatively quasi-projective smooth maps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowField k] [AffineSpreadLaw] [AmpleAPI] [PerfectAmpleAPI]
local notation "p" => ringChar k


variable [TargetLocal (k := k) Affine]

lemma qp_stage (t : Tower X) {f : Y ⟶ X} (hq : QuasiProjMap f) {i}
    {g : Z ⟶ t.sys.obj i} {u : Y ⟶ Z}
    (sq : IsPullback u f g (t.proj i)) (hp : FinitePresentation g) :
    QP Z := by
  have := hp.qcqsMap.scheme
  have fz : FiniteType (toPt Z) := hp.finiteType.comp (QP.finiteType _)
  have hx := t.limit.law.affine i
  obtain ⟨_,n⟩ := QP.exists_ample (t.sys.obj i)
  obtain ⟨_,l⟩ := hq.exists_relAmple
  obtain ⟨_,a⟩ := (l.eventually_ample (n.pull hx.quasiAffine)).exists
  have := a.qcSepScheme
  obtain ⟨v,hv⟩ :=
    (((t.pe _).base sq.flip).hom _).surjective (perfection.proj p Z)
  have va : Affine v :=
    Affine.of_comp (by
      beta_reduce at hv
      rw [hv]
      exact (perfection.isAffineLimit p Z).law.affine 0)
      (hx.base sq.flip).separated
  exact PerfectAmpleAPI.qp p fz _ (a.pull va.quasiAffine)

lemma tower_lift_qp (t : Tower X) {f : Y ⟶ X} (hq : QuasiProjMap f)
    (hp : LocallyFinitePresentation f) {P : InvSystem.ArrowProp k}
    (sp : InvSystem.Spreads k P) (h : P f) :
    ∃ s : t.Stage f, P s.g := by
  obtain ⟨i,Z,u,g,sq,gp,pf⟩ := AffineSpreadLaw.descend t.limit
    ⟨hp,hq.finiteType.quasiCompact,hq.separated.quasiSeparated⟩ sp h
  have := qp_stage t hq sq gp
  exact ⟨⟨i,Z,g,u,sq⟩,pf⟩

lemma qp_rep [BM (Space k)] [ChowModelAPI k] [TowerAPI k]
    {f : Y ⟶ X} (hq : QuasiProjMap f)
    (hp : LocallyFinitePresentation f) : BRep f := by
  apply ChowModelAPI.rep_test p hp.representable.relZariski
  intro T U _ _ _ _ sq
  obtain ⟨t⟩ := TowerAPI.perf T
  obtain ⟨s,-⟩ := tower_lift_qp t (hq.base sq) (hp.base sq) (.top) trivial
  have := (hp.base sq).representable.relZariski.dom
  exact s.pe.good_iff.mpr inferInstance

lemma tower_lift_smooth (t : Tower X) {f : Y ⟶ X} (hq : QuasiProjMap f)
    (h : Smooth f) {d} (hd : FibersPureDim f d) :
    ∃ s : t.Stage f, Quality true s.g d := by
  obtain ⟨s,hs⟩ := tower_lift_qp t hq h.locallyFinitePresentation
    AffineSpreadLaw.smooth h
  refine ⟨s,hs.flat,?_,fun _ => hs⟩
  apply FibersPureDim.of_cover hs.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  intro y
  refine ⟨_,t.proj s.i,?_,(t.pe _).isHomeomorph.surjective y⟩
  obtain ⟨_,sq,_⟩ := map_pb (pb.isPullback s.g (t.proj s.i)) s.sq
    (Category.id_comp _)
  exact hd.base sq

variable [ChowBM k] [BMLibrary k] [Biv (Space k)] [Orientation k] [MatchFlat k]

lemma qp_bsmooth {f : Y ⟶ X} (hq : QuasiProjMap f)
    (h : Smooth f) {d} (hd : FibersPureDim f d) : BSmooth f d :=
  MatchFlat.smooth.mpr ⟨h.representable.relZariski,fun _ _ t _ _ _ sq =>
    tower_lift_smooth t (hq.base sq) (h.base sq) (hd.base sq)⟩

lemma affine_bsmooth {f : Y ⟶ X} (ha : Affine f)
    (h : Smooth f) {d} (hd : FibersPureDim f d) : BSmooth f d :=
  qp_bsmooth ⟨⟨h.locallyFinitePresentation.locallyFiniteType,ha.quasiCompact⟩,
    _,ha.quasiAffine.relAmple (.one _)⟩ h hd

variable (k) in
lemma affineEtaleAPI : AffineEtaleAPI k where
  bsmooth h e := affine_bsmooth h e.smooth e.fibersPureDim

end ChowBuild
end OAI.NumberTheory.Langlands.AG
