module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ModelCorrespondence
import OAI.AlgebraicGeometry.ZilberPink.AG.Compactify
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Compactifications
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic AG CategoryTheory _root_.AlgebraicGeometry Set Filter

variable {s : PureDomain} {V : PeriodQuotient s} {T I : Type} [Var T] [Fintype I] [DecidableEq I]

namespace SNCModel

private abbrev bord {u : V.X → T} {j : T → CP I} (o : OpenImm u)
    (h : SNBoundary (range u)) (k : ClosedImm j) : SNCModel V where
  T := T
  smooth := h.smooth
  u := u
  openImm := o
  dense := h.dense
  ι := I
  j := j
  closedImm := k
  snc x :=
    let ⟨_,_,_,_,c,_,m⟩ := h x
    ⟨_,inferInstance,_,_,c,m⟩

public lemma compactify (V : PeriodQuotient s) : Nonempty (SNCModel V) := by
  classical
  obtain ⟨T,_,u,p,o,h⟩ := AG.compactify V.smooth V.qp
  obtain ⟨I,_,j,k⟩ := projective_iff.mp p
  let := Fintype.ofFinite I
  exact ⟨bord o h k⟩

public lemma qcompactify (V : PeriodQuotient s) [QForm V.X] :
    ∃ (C : SNCModel V) (_ : QForm C.T), C.Rational := by
  classical
  obtain ⟨T,_,q,u,p,o,qu,h⟩ := AG.qcompactify V.smooth V.qp
  obtain ⟨I,_,j,k,qj⟩ := projective_q_iff.mp p
  let := Fintype.ofFinite I
  refine ⟨bord o h.boundary k,q,qu,qj,fun x => ?_⟩
  obtain ⟨_,_,z,b,c,m,-,hz⟩ := h x
  have ev := @Filter.Eventually.eventually_nhds T (qzar T) _ _ hz
  exact ⟨_,inferInstance,z,b,m, ((c.eventually_q m).and ev).mono
    fun _ hy => ⟨hy.1,hy.2.filter_mono znhds_le_qnhds⟩⟩

-- As Deep/Weil/PencilSquare.projective_product.
private lemma proj_sq (C : SNCModel V) : IsProjective (model (C.T × C.T)).π := by
  rw [model_prod]
  let X := model C.T
  have h : IsProjective X.π := projective_iff.mpr ⟨_,inferInstance,_,C.closedImm⟩
  have : IsProjective (X.fst X).hom :=
    MorphismProperty.of_isPullback (SFT.prod_pb X X).flip h
  rw [← (X.fst X).over]
  infer_instance

/-- A compactification over the Hecke correspondence exists by resolution.
Here we provide just what we need of it. -/
public lemma knot (C : SNCModel V) {g} (H : Hecke V g) : Nonempty (HeckeSpan C g) := by
  classical
  obtain ⟨T,_,u,f,p,o,h,hf,e⟩ := ((C.openImm.morph.comp H.fst.morph).prodMk
    (C.openImm.morph.comp H.snd.morph)).compactify H.U.smooth H.U.qp C.proj_sq
  obtain ⟨I,_,j,k⟩ := projective_iff.mp p
  let := Fintype.ofFinite I
  refine ⟨H.U,bord o h k, ⟨_,hf.fst,H.fst.conj,?_⟩, _,hf.snd,H.snd.conj,?_⟩
  · exact fun d => (congrArg Prod.fst (congrFun e (H.U.p d))).trans (congrArg C.u (H.fst.eqn d))
  · exact fun d => (congrArg Prod.snd (congrFun e (H.U.p d))).trans (congrArg C.u (H.snd.eqn d))

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
