module
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Album
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Box
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeCyl
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tail
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws

/-!
# Gram labels are cylindrical

On spectrum restricted to one principal block, take the
theta score with channel all ones on that block (and zero
outside); vary the quaternionic probe over the block. This
determines the Gram label. We work on the tensor word under
`wordSplit`, with line frame induced from the smaller word:
changing frame preserves scoring since the label centralizes actors.
The two labels score the same evaluation: for the cylindrical
one this uses exact spectator-zero call. Positive and
negative letters determine the same threshold projector because
these scores realize extremal optimizers. This gives exact
equality of labels.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Album

open MeasureTheory Sheet OAI.NumberTheory.HeckeWeil.AR

set_option synthInstance.maxSize 1024
variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]

variable [Label.Scored.API]

private theorem ext_scores {X : C.Ob} {I : Type} [Fintype I]
    {L M : Label X.End (HMat I)}
    (h : ∀ (z : QCol I) (n : ℤ), ∃ d : Deg C.Cut ℝ, d.Law ∧
      L.Scored d (fun H => n • H.quad z) ∧ M.Scored d (fun H => n • H.quad z)) :
    L = M := by
  have eq (z : QCol I) : L.map (fun H => H.quad z) = M.map (fun H => H.quad z) := by
    apply Label.ext_Ioi
    intro t
    apply Ob.Hom.ext
    change (L.map _).proj _ = (M.map _).proj _
    rw [Label.proj_map _ (measurable_quad _) measurableSet_Ioi,
      Label.proj_map _ (measurable_quad _) measurableSet_Ioi]
    apply (L.isProj _).uniq (M.isProj _)
    · obtain ⟨d, hd, hl, hm⟩ := h z 1
      simpa only [one_smul] using! ((hm.lo hd t).symm.trans (hl.lo hd t)).le
    · obtain ⟨d, hd, hl, hm⟩ := h z (-1)
      have m := (measurableSet_Ioi (a := t)).preimage (measurable_quad z)
      rw [Label.ker_proj _ m, Label.ker_proj _ m, ← Set.preimage_compl, Set.compl_Ioi]
      simpa only [neg_smul, one_smul, neg_le_neg_iff] using!
        ((hm.hi hd (-t)).symm.trans (hl.hi hd (-t))).le
  let f (H : HMat I) (n : ℕ) := H.quad (TopologicalSpace.denseSeq (QCol I) n)
  have mf : Measurable f := Measurable.of_eval (fun _ => measurable_quad _)
  have cont (H : HMat I) : Continuous H.quad := by
    simpa only [Function.comp_def, id_eq] using
      HMat.continuous_quad.comp ((continuous_const (y := H)).prodMk (continuous_id (X := QCol I)))
  have hf : Function.Injective f := by
    intro H K he
    have he' := (TopologicalSpace.denseRange_denseSeq (QCol I)).equalizer (cont H) (cont K) he
    exact le_antisymm (HMat.le_iff.mpr fun z => (congrFun he' z).le)
      (HMat.le_iff.mpr fun z => (congrFun he' z).ge)
  apply Label.map_injective (mf.measurableEmbedding hf)
  apply Label.ext_pi
  intro n
  simpa only [Label.coord, Label.map_map _ (measurable_pi_apply _) mf] using!
    eq (TopologicalSpace.denseSeq (QCol I) n)

variable [C.Tensor] [C.Biexact] [C.Rectangle] [C.ProductLength]

private theorem scored_box {S T R : Shell C}
    {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ} {b : S.Box T R}
    {A : S.F} {B : T.F}
    (hc : c.Law) (hd : d.Law) (he : e.Law) (bx : c.Boxed d e b)
    (cy : c.Cyl d e b) (ok : T.Ok B) (hz : d.d B = 0)
    {α : Type} [MeasurableSpace α] [Nonempty α] {X Y : C.Ob}
    (η : T.η B = Y) {L : Label X.End α} {M : Label (X*Y).End α} {f : α → ℝ}
    (small : L.Scored (c.D A) f) (large : M.Scored (e.D (b.box A B)) f) :
    (L.tensorRight Y).Scored (e.D (b.box A B)) f := by
  subst Y
  have oa := hc.ok small.full
  have ob := hd.full ok
  refine ⟨small.measurable, ?_, ?_, ?_, ?_⟩
  · rw [Label.law_tensorRight]
    exact small.integrable.smul_measure ENNReal.ofReal_ne_top
  · intro E
    rw [Label.cut_tensorRight]
    exact bx.reg_mul (small.reg E) ob
  · intro E hE
    rw [Label.cut_tensorRight, Label.law_tensorRight, Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (Ob.rk_nonneg _), ←small.eq hE]
    change e.deg _ _ = _
    rw [bx.deg_mul (small.reg E) ob, show d.deg B _ = 0 from hz, mul_zero, add_zero, mul_comm]
    rfl
  · intro U hU t
    refine (large.bound hU t).trans ?_
    rw [←large.H t, cy.whole hc hd he oa ok, Label.law_tensorRight, integral_smul_measure,
      ENNReal.toReal_ofReal (Ob.rk_nonneg _), ←small.H t, mul_comm, smul_eq_mul]


open C11EC StageE
open scoped Quaternion

variable [C.Linear KB] [Label.Scored.ChartAPI] [Chart.FreeTheory]
variable {β : Beta} {W : C.Ob} {w : Plane β W} {P : WordOps W}
variable {I J K : Type}
variable [Fintype I] [DecidableEq I] [Nonempty I]

omit [Label.Scored.API] [C.Biexact] [C.Rectangle] [C.ProductLength] [Chart.FreeTheory] in
private theorem scored_frame
    (h : P.Rich w.words)
    {α : Type} [MeasurableSpace α] [Nonempty α] {L : Label (W.word I).End α}
    (adm : P.Adm w.words L) (p : I → PProbe)
    (l : AG.Line (mp (I × Fin 2))) (f : α → ℝ)
    (hs : L.Scored (P.evalD w.words p l) f)
    {x} (hx : (P.point I).LFrame l x) :
    L.Scored ((w.words.chart p).free.D
      ((P.point I).objL (w.words.chart p).famShapes (W.word I).familyBase l x)) f := by
  have g := h.good p
  have hi := g.isom_change_line ((P.point I).lframe_spec l) hx
  refine hs.corr g.law g.law (hi.toMatch g.law) ?_
  exact ⟨(Ob.Hom.on _),fun s =>
    congrArg Ob.Hom.arr (adm.centralizes s _).symm.eq⟩

variable [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]

open Chart.FreeTheory in
private theorem common_scores
    (hw : w.Valid) (h : P.Rich w.words)
    (e : J ⊕ K ≃ I)
    (p : I → PProbe) (hz : p ∘ e ∘ Sum.inr = 0)
    (l : AG.Line (mp (J × Fin 2)))
    {α : Type} [MeasurableSpace α] [Nonempty α]
    {L : Label (W.word I).End α} {M : Label ((W.word J)*(W.word K)).End α}
    {R : Label (W.word J).End α}
    (hm : L.Intertwines M (W.wordSplit e)) (adm : P.Adm w.words L)
    (f : α → ℝ)
    (hl : L.Scored (P.evalD w.words p
      (l.pull (C11EC.rename (Word.splitCoord e _ ∘ Sum.inl)))) f)
    (hr : R.Scored (P.evalD w.words (p ∘ e ∘ Sum.inl) l) f) :
    ∃ d : Deg C.Cut ℝ, d.Law ∧ M.Scored d f ∧ (R.tensorRight (W.word K)).Scored d f := by
  have bx := hw.law.boxed e p
  rw [hz] at bx
  have cy : Chart.Cyl _ _ _ _ := hw.spectator.cyl e p hz
  have a := hw.law.law (p ∘ e ∘ Sum.inl)
  have b := hw.law.law (0 : K → PProbe)
  have c := hw.law.law p
  have ok : Shell.Box.FreeOK _ _ _ _ := freeOK a b c bx
  have bxf := boxed a b c bx ok
  have cyf : Chart.Cyl _ _ _ _ := cy.free a b c bx (ok := ok)
  have base := (hw.law.columns p).free_isom_columnBox c
    (W.wordSplit_on e) (W.wordSplit_iso e)
  have hj := (P.product e).toJoins
  have k := h.good (0 : K → PProbe)
  have hx := (P.point J).lframe_spec l
  have i := hj.isom_left bxf (h.good _) k.law (h.good _) k.ok k.eta
    (base.inv (law c)) hx
  have hi := (i.inv (law c)).toMatch (law c)
  rw [(W.wordSplit_iso e).inv_inv] at hi
  have hs := scored_frame h adm p _ f hl (hj.left.lframe hx)
  have he := hs.corr (law c) (law c) hi hm
  refine ⟨_, (law c).law hi.ok_tgt, he,
    scored_box (law a) (law b) (law c) bxf cyf k.ok ?_ k.eta hr he⟩
  exact (b.embed_d trivial).trans (hw.spectator.zero (b.full trivial))


private def pad {T : Type} [Zero T] (e : J ⊕ K ≃ I) (x : J → T) : I → T :=
  Sum.elim x 0 ∘ e.symm

section
omit [Label.Scored.API] [Label.Scored.ChartAPI] [Chart.FreeTheory]
  [Nonempty I] [Nonempty J] [Nonempty K]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
private theorem pull_mark (e : J ⊕ K ≃ I) (x : J → ℤ) :
    (unaryLine x).pull (C11EC.rename (Word.splitCoord e _ ∘ Sum.inl)) =
      unaryLine (pad e x) := by
  unfold unaryLine
  rw [← AG.Line.pull_comp]
  congr 1
  rw [mark, mark, ←e.sum_comp, Fintype.sum_sum_type]
  simp [pad, marks, Word.splitCoord, Word.renameCoord]

omit [Fintype K] [DecidableEq K] in
private theorem adj_pad (e : J ⊕ K ≃ I) (z : QCol J) :
    (QMat.select (e ∘ Sum.inl)).adj * z =
      castTimes (pad e 1) (pad e (fun j => z j ())) := by
  ext i ⟨⟩ : 1
  obtain ⟨j | k,rfl⟩ := e.surjective i <;>
    simp [QMat.mul_apply, QMat.select_apply, castTimes_apply, pad, apply_ite star, ite_mul,
      finsum_eq_sum_of_fintype]

omit [DecidableEq J] in
private theorem castTimes_one (z : QCol J) :
    castTimes 1 (fun j => z j ()) = z := by
  ext j ⟨⟩ : 1
  simp [castTimes_apply]

end
variable {j : Album W}

private theorem left_marginal
    (hw : w.Valid) (h : P.Rich w.words) (hj : j.Correct w P)
    (e : J ⊕ K ≃ I) :
    ((j.gram I).map (fun H => H.select (e ∘ Sum.inl))).Intertwines
      ((j.gram J).tensorRight (W.word K)) (W.wordSplit e) := by
  let sel (H : HMat I) := H.select (e ∘ Sum.inl)
  let L := (j.gram I).map sel
  have hm := L.push_iso (W.wordSplit_on e) (W.wordSplit_iso e)
  suffices L.push _ (W.wordSplit e) = (j.gram J).tensorRight (W.word K) from this ▸ hm
  have adm : P.Adm w.words L := ((hj I).adm.map SVal.gram).map sel
  apply ext_scores
  intro z n
  let u : J → ℍ := fun j => z j ()
  let p := probe ∘ pad e u
  have p₁ : p ∘ e ∘ Sum.inl = probe ∘ u := by ext i : 1; simp [p,pad]
  have p₂ : p ∘ e ∘ Sum.inr = 0 := by ext i : 1; simp [p,pad]
  apply common_scores hw h e p p₂ (n • unaryLine 1) hm adm
  · rw [AG.Line.pull_zsmul, pull_mark]
    refine (hj.scored_int _ _ n).map ?_ ?_ ?_
    · unfold sel; fun_prop
    · exact (measurable_quad z).const_smul n
    · refine Filter.Eventually.of_forall fun H => ?_
      simp only [sel,HMat.select,HMat.push_quad,adj_pad]
      rfl
  · rw [p₁]
    simpa only [u, castTimes_one] using hj.scored_int 1 u n


private theorem coherent
    (hw : w.Valid) (h : P.Rich w.words) (hj : j.Correct w P) :
    j.Coherent := by
  intro U A B _ _ _ _ _ _ _ _ _ e
  apply Label.intertwines_prod
  · rw [Label.fst_tensor, Label.fst, Label.map_map _ measurable_fst (by fun_prop)]
    exact left_marginal hw h hj e
  · rw [Label.snd_tensor, Label.snd, Label.map_map _ measurable_snd (by fun_prop)]
    let e' : B ⊕ A ≃ U := (Equiv.sumComm _ _).trans e
    have swap : (W.word B).swap (W.word A) ⊚ W.wordSplit e' = W.wordSplit e := by
      have eq : (Equiv.sumComm _ _).trans e' = e := Equiv.ext (by rintro (_|_) <;> rfl)
      have se := Ob.swap_splitTen (fun _ => W) e'
      rw [eq] at se
      exact se
    rw [← swap]
    exact ((j.gram B).swap_tensorRight _).comp (left_marginal hw h hj e')

public theorem cylinderTheorem : CylinderTheorem where
  coherent hw h hj := coherent hw h hj

end OAI.NumberTheory.BSD.RADCOM.C11.Album
