module

public import OAI.AlgebraicGeometry.Langlands.Betti.Analysis
public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.SmoothMV.VAPI
import OAI.AlgebraicGeometry.Langlands.Betti.Pieces
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerCalc

/-!
# Topological inputs to diagonal
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open NumberTheory.Langlands

open EtaleTheory HTheory _root_.CategoryTheory AG Space Topology

variable {X Y : Over (spec ℂ)} {d : ℕ}


private lemma mem_range (i : X ⟶ Y) (hi : ClosedImm i.left)
    (y : An Y) (hy : y.pt ∈ Set.range (ptMap i.left)) :
    y ∈ Set.range (An.map i) := by
  let : Field complexTest := inferInstanceAs (Field ℂ)
  obtain ⟨h,e⟩ := hi.exists_lift (reduced_spec complexTest) (ofPoint y.val) (by
    rintro _ ⟨p,rfl⟩
    rw [ptMap_ofPoint, Subsingleton.elim (ptSpec _ p) ⊥]
    exact hy)
  have m : i.left.app (h.app (𝟙 _)) = y.val := by erw [← comp_app,e]; simp
  exact ⟨⟨_,by rw [← Over.w i, comp_app,m]; exact y.over⟩, An.ext m⟩


private lemma support (S : Square X d) (z : Bt S.Y (2*d))
    (h : Z.DiagSupport Bt.theory S z) :
    Form.pullH (holo_val (P:=fun y => y ∉ Set.range (An.map S.diag))) _ z = 0 := by
  have cl : ClosedImm S.diag.left := by
    apply ClosedImm.of_comp (g := S.l.left)
    · rw [← Over.comp_left, Square.diag, Square.pair_l, Over.id_left]
      exact .of_isIso _
    · apply Separated.of_comp (g := X.hom)
      rw [Over.w]
      exact S.spY.proper.separated
  let u := (Set.range (ptMap S.diag.left))ᶜ
  let o := (S.Y.left.onSet u).ι
  let j : Over.mk (o ≫ S.Y.hom) ⟶ S.Y := Over.homMk o rfl
  have oj : OpenImm j.left := openImm_onSet cl.pt.isClosed_range.isOpen_compl
  have r : Set.range (ptMap j.left) = u := range_ptMap_onSet _
  have s := h j oj (by rw [r]; exact disjoint_compl_left)
  have ex (y : {y // y ∉ Set.range (An.map S.diag)}) : ∃ a, An.map j a = y.val := by
    change _ ∈ Set.range _
    rw [An.range_map_open oj,r]
    exact fun h => y.prop (mem_range _ cl _ h)
  choose f hf using ex
  have e : An.map j ∘ f = Subtype.val := funext hf
  have hol : Holo f := holo_iff.mpr fun _ => (An.holoAt_open oj).mp (e.symm ▸ holo_val.holoAt)
  rw [← Form.pullH_congr (hf := (An.holo j).comp hol) e, Form.pullH_comp (An.holo j) hol]
  change Form.pullH (An.holo j) _ z = 0 at s
  rw [s,map_zero]


open TopologicalSpace in
private lemma pureDim (ge : Forms ℂ) (S : Square X d) : AG.PureDim X.left d := by
  have := (ge.integral S.csp S.dim_eq).irreducible
  have := (SS.of_sp S.spX).scheme
  have : QuasiSober X.left.Pt := by
    suffices h : ∀ x : X.left.Pt, ∃ U : Opens X.left.Pt, x ∈ U ∧ QuasiSober U by
      choose U m q using h
      have cov : IsOpenCover U := by
        apply eq_top_iff.mpr
        exact fun x _ => le_iSup U x (m x)
      exact cov.quasiSober
    intro x
    obtain ⟨A,u,hu,p,rfl⟩ := IsScheme.exists_chart x
    have : QuasiSober (Spec A).Pt := (ptSpec A).isOpenEmbedding.quasiSober
    have o := OpenImm.pt hu
    refine ⟨⟨_,o.isOpen_range⟩, ⟨(ptSpec A).symm p,by rw [ptMap_ofPoint,
      Homeomorph.apply_symm_apply]⟩, ?_⟩
    exact o.isEmbedding.toHomeomorph.symm.isOpenEmbedding.quasiSober
  intro x h
  have e : (dimCl x : WithBot ℕ∞) = dim X.left := by
    have m : ∀ y, genericPoint X.left.Pt ≤ y := genericPoint_specializes
    exact le_antisymm (dimCl_le_dim x) (dim_le_iff.mpr fun y =>
      WithBot.coe_le_coe.mpr (dimCl_le ((h (m x)).trans (m y))))
  exact WithBot.coe_inj.mp (e.trans S.dim_eq)


theorem world_of (c : An.Claims) (g : Forms ℂ) (a : AnalyticClaim) : World where
  nice hx := c.nice (.of_sp hx)
  compact hx := An.compact hx.proper
  pure S := c.pure S.spX.smooth (pureDim g S)
  cusp S := c.cusp (.of_sp S.spX) S.csp.conn (pureDim g S)
  analytic := a
  geometry := g

theorem World.thin (w : World) : Z.Thin Bt.theory Bt.fil where
  cupFil hx _ hd := {
    anti := fun _ _ _ => Form.filH_anti
    cup := fun e => Form.cup_filH e
    top := fun _ => by
      have := w.pure (w.square hx hd).some
      exact Form.filH_bot_dim _ (Nat.lt_succ_self _)
  }
  pull _ _ f := Form.pullH_fil (An.holo f)

theorem World.sink (w : World) [SmoothMV] : Z.Sink Bt.theory where
  point := Bt.point
  disjoint _ _ := Bt.pieces
  kunneth S := by
    have := w.nice S.spX
    have := w.compact S.spX
    have sch := (SS.of_sp S.spX).scheme
    exact SmoothMV.kunneth (An.holo S.l) (An.holo S.r)
      (An.holo_prodInv sch sch S.sq)
      (An.prodEquiv S.sq).symm_apply_apply (An.prodEquiv S.sq).apply_symm_apply
  central {X d} S z h i x := by
    have := w.nice S.spX
    have := w.compact S.spX
    have := w.nice S.spY
    let e := Nat.add_comm (2*d) i
    rw [← (Bt.theory.H _).comm_even_left e, ← sub_eq_zero, ← map_sub]
    have inj : Function.LeftInverse (An.map S.l) (An.map S.diag) :=
      fun y => congrArg (fun i => An.map i y) (S.pair_l (𝟙 X) (𝟙 X))
    have get : Bt.theory.pull S.diag _ (Bt.theory.pull S.r i x - Bt.theory.pull S.l i x) = 0 := by
      rw [map_sub, ← pull_comp_apply, ← pull_comp_apply, Square.diag,
        Square.pair_l, Square.pair_r, sub_self]
    exact SmoothMV.central (An.holo S.diag)
      ((An.holo _).continuous.isClosedEmbedding inj.injective)
      e (support S z h) get

end OAI.AlgebraicGeometry.Langlands.Betti
