module

public import OAI.NumberTheory.Langlands.AG.ECy.Top
public import OAI.NumberTheory.Langlands.AG.Slick
public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCycle
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.AG.ChowPoint
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Compare flow cycles generically over a base-change square. -/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space _root_.CategoryTheory Set

variable {k : Type} [Field k] {X A X' A' W : Space k}
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] [Good (pt k)]

structure Wash (f : X ⟶ A) (s : Set X.Pt) (θ : AbsOp A)
    {m} (z : ECy X m) : Prop where
  charted : Charted X
  dim : DimLE X m
  perfect : PerfectQP A
  ambient : DimLE A m
  open_ : IsOpen s
  dense : Dense s
  realize {U : Space k} (u : U ⟶ X) :
    PQPChart u → range (ptMap u) ⊆ s →
      Etale (u ≫ f) ∧ ECy.eval u z = (θ.chain (flatOp (u ≫ f))).eval (ptClass k)

variable [ChartDimAPI k]
  {f : X ⟶ A} {f' : X' ⟶ A'} {s : Set X.Pt} {s' : Set X'.Pt} {θ : AbsOp A} {θ' : AbsOp A'}
  {m n : ℤ} {z : ECy X m} {z' : ECy X' n}
  {b : A' ⟶ A} {a : W ⟶ A'} {p : W ⟶ X}

lemma Wash.atlas (h : Wash f s θ z) :
    ∃ (U : Space k) (u : U ⟶ X), PQPChart u ∧ range (ptMap u) = s := by
  have o := openImm_onSet h.open_
  obtain ⟨U,u,hu,e⟩ := (h.charted.openImm o).atlas
  exact ⟨_, u ≫ (X.onSet s).ι, ⟨hu.domain, ChartedAPI.etale_comp hu.etale o.etale⟩,
    by rw [show ptMap _ = _ from funext (ptMap_comp _ _)]; exact (e.range_comp _).trans (range_ptMap_onSet _)⟩

lemma Wash.room (h : Wash f s θ z) (h' : Wash f' s' θ' z')
    (t : IsPullback a p b f) {V : Space k} {v : V ⟶ W}
    (hv : Charted V) (hd : DimLE V n)
    (cover : ∀ w, ptMap p w ∈ s ∨ w ∈ range (ptMap v)) :
    DimLE W n := by
  have hp := (h'.perfect.rep h.perfect.charted b).base t
  have hw := h'.perfect.charted.pullback h.charted h.perfect.charted t
  obtain ⟨U,u,hu,e⟩ := h.atlas
  have r := pb.isPullback p u
  have hf := hu.base hp r
  have et := ChartedAPI.etale_base (h.realize u hu e.subset).1 (r.paste_horiz t).flip
  have dm := hf.charted.dimLE_etale h'.perfect.charted et h'.ambient
  simp only [DimLE,dim_eq_iSup,iSup_le_iff]
  intro w
  rcases cover w with m|⟨x,rfl⟩
  · obtain ⟨x,rfl⟩ : w ∈ range (ptMap (pb.fst p u)) := by rw [r.range_ptMap,e]; exact m
    exact (WithBot.coe_le_coe.mpr (hf.charted.dimCl_map_le hw _ _)).trans
      ((dimCl_le_dim _).trans dm)
  · exact (WithBot.coe_le_coe.mpr (hv.dimCl_map_le hw _ _)).trans ((dimCl_le_dim _).trans hd)

variable [FlatBasic k] [Slick k] [ECyAPI k]

lemma Wash.rise (h : Wash f s θ z) (h' : Wash f' s' θ' z')
    (t : IsPullback a p b f) (hw : DimLE W n)
    {i : X' ⟶ W} (hi : MiniEtale i) (e : i ≫ a = f') (es : s' = ptMap (i ≫ p) ⁻¹' s)
    {β : Op b} (hb : β.HasDegree (m - n)) (c : θ.chain β = θ') :
    z' = ECy.pull i (ECy.cap (β.base t) n z) := by
  obtain ⟨U,u,hu,eu⟩ := h.atlas
  have hp := (h'.perfect.rep h.perfect.charted b).base t
  have hW := h'.perfect.charted.pullback h.charted h.perfect.charted t
  obtain ⟨et,ez⟩ := h.realize u hu eu.subset
  have r := pb.isPullback p u
  let v := pb.fst p u
  have hv : PQPChart v := hu.base hp r
  have flat := (Slick.et_bsmooth hu.domain h.perfect et).flat
  have r' := r.paste_horiz t
  have := h.perfect.good
  have := h'.perfect.good
  have := hu.good
  have := hv.good
  have ev : ECy.eval v (ECy.cap (β.base t) n z) =
      (flatOp (v ≫ a)).eval (θ'.eval (ptClass _)) := by
    rw [ECy.eval_cap h.charted hW hp hw (hb.base _) hu r, ez, ← c,
      Op.chain, Op.thenAs_eval _ _ _ (.of_good _), Op.base_act, ← Op.base_eval,
      ← Op.thenAs_eval _ _ (r'.w.symm) (.of_good _),
      Op.interchange _ _ (.of_good _) (.of_good _) r' rfl,
      FlatBasic.flatOp_base flat, Op.thenAs_eval _ _ _ (.of_good _),
      Op.chain, Op.thenAs_eval _ _ _ (.of_good _)]
  have l := pb.isPullback i v
  obtain ⟨U',q,hq,eq⟩ := (h'.charted.pullback hv.charted hW l).atlas
  let u' := q ≫ pb.fst i v
  let b' := q ≫ pb.snd i v
  have hu' : PQPChart u' :=
    ⟨hq.domain, ChartedAPI.etale_comp hq.etale (ChartedAPI.etale_base hv.etale l.flip)⟩
  have eu' : range (ptMap u') = s' := by
    rw [show ptMap u' = _ from funext (ptMap_comp _ _)]
    refine (eq.range_comp (ptMap (pb.fst i v))).trans ?_
    rw [l.range_ptMap,r.range_ptMap,eu,es, show ptMap (i ≫ p) = _ from funext (ptMap_comp _ _)]
    rfl
  have hb' : b' ≫ v = u' ≫ i := by
    simp [b',u',l.w]
  have flat' : BFlat b' 0 := by
    have et' : Etale b' := ChartedAPI.etale_of_comp
      (hb'.symm ▸ (hi hu').etale) hv.etale
    exact (Slick.et_bsmooth hq.domain hv.domain et').flat
  have hb'' : b' ≫ v ≫ a = u' ≫ f' := by rw [← Category.assoc,hb',Category.assoc,e]
  have := hu'.good
  apply ECy.eval_injective h'.charted h'.dim hu'
    (hu'.charted.hits_dense h'.charted (by rw [DenseRange,eu']; exact h'.dense) h'.dim)
  rw [(h'.realize u' hu' eu'.subset).2,hi.eval_pull hu',
      ← ECy.compat (hi hu') hv b' hb', ev, Slick.et_flat,
      ← Op.thenAs_eval _ _ hb'' flat'.rep, FlatBasic.flatOp_thenAs (flat.base r'.flip) flat',
      Op.chain,Op.thenAs_eval _ _ _ (.of_good _)]

end OAI.NumberTheory.Langlands.AG
