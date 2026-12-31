module

public import OAI.NumberTheory.Langlands.AG.GD.CanNet
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.TileClearing
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # QCQS for charted maps, GoodNet on cuts -/

public section
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space _root_.CategoryTheory

variable {k : Type} [Field k] {X Y Z : Space k}
section
variable [ChartedAPI k]

lemma Charted.qcSpace (x : Charted X) : IsQuasiCompact X := by
  obtain ⟨U, f, a, s⟩ := x.atlas
  have := a.domain.qcSepScheme
  exact .of_cover (fun _ : Unit => f) (fun _ => isQuasiCompact U) fun p => ⟨(),s p⟩

lemma Charted.qcMap (x : Charted X) (y : Charted Y) (f : X ⟶ Y) : QuasiCompact f := by
  obtain ⟨U, j, a, s⟩ := y.atlas_fpqc
  have := a.domain.qcSepScheme
  have h : QuasiCompact (pb.snd f j) :=
    .of_comp ((quasiCompact_toPt _).mpr (x.pb a.domain.charted y f j).qcSpace)
      (QcSepScheme.sep U).quasiSeparated
  have := x.fpqcSheaf
  have := y.fpqcSheaf
  exact FpqcLocal.of_surj _ (relFpqc f) s h

lemma Charted.qsMap (x : Charted X) (y : Charted Y) (f : X ⟶ Y) : QuasiSeparated f :=
  ⟨x.qcMap (x.pb x y f f) _⟩


lemma Charted.compact_preimage (x : Charted X) {s : Set X.Pt} (h : IsOpen s) {A} (b : X A) :
    IsCompact (point b ⁻¹' s) := by
  let i := (X.onSet s).ι
  have q := (x.openImm (openImm_onSet h)).qcMap x i
  have t : IsCompact (ptMap (ofPoint b) ⁻¹' s) := by
    have := (q (pb.isPullback i (ofPoint b))).compact
    have e := (pb.isPullback i (ofPoint b)).flip.range_ptMap
    rw [range_ptMap_onSet] at e
    rw [← e]
    exact isCompact_range (continuous_ptMap _)
  rw [show point b = ptMap (ofPoint b) ∘ (ptSpec A).symm by ext; simp [ptMap_ofPoint],
      Set.preimage_comp]
  exact (ptSpec A).symm.isCompact_preimage.mpr t

end

lemma GD.GoodNet.base {G : GD X} {H : GD Y} {f : Y ⟶ X} {F : GD.Map H G f}
    (g : G.GoodNet) (h : F.Cart) (a : Affine f) : H.GoodNet where
  qc_src := g.qc_src.base h.sq
  qs_src := g.qs_src.base h.sq
  src := g.src.base h.sq
  qs := a.separated.quasiSeparated.comp g.qs
  atlas := by
    obtain ⟨A,x,e,s⟩ := g.atlas
    obtain ⟨B,_,i,p⟩ := a.exists_sq (ofPoint x)
    refine ⟨B,i.app (𝟙 B),?_⟩
    rw [ofPoint_app_id]
    exact ⟨e.base p.flip, s.base p.flip⟩

end OAI.NumberTheory.Langlands.AG
