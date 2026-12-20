module

public import OAI.NumberTheory.BSD.C11.H.Ultra.Limit
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens

/-!
# Tensor boxes and spectators in the limit

Recovering representatives for regular cuts in each factor give
representatives for boxes with degree converging, by the tensor formula.
Thus boxes are regular in the limit. Provided we also have the tensor
formula *in the limit*, these representatives are themselves recoveries;
this in turn allows passing the spectator property.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

section Page
variable {I : Type*} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Tensor] [D.Tensor]
  {X Y : ∀ i, (C i).Obj} {x y : D.Obj}

namespace OAI.NumberTheory.BSD.Page

@[implicit_reducible]
def tens (s : Page X x) (t : Page Y y) :
    Page (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) where
  idx := s.idx × t.idx
  finite := inferInstance
  hiObj i := s.hiObj i ⊗ₒ t.hiObj i
  loObj := s.loObj ⊗ₒ t.loObj
  hiRepr i := ((s.hi i).tens (t.hi i) (.refl _)).repr
  loRepr := (s.lo.tens t.lo (.refl _)).repr

end OAI.NumberTheory.BSD.Page

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD

theorem page_tens {P : Transport C D} [P.Monoidal]
    (l : P.Link X x) (m : P.Link Y y) (s : Page X x) (t : Page Y y) :
    (l.tens m).page (s.tens t) = (l.page s).tens (m.page t) := by
  symm
  refine (l.tens m).eq_page (s.tens t) ?_
  rintro ⟨j, k⟩
  change relHom _ _
    (fun i => ((s.hi i).tens (t.hi i) (.refl _)).coord (j,k))
    ((s.lo.tens t.lo (.refl _)).coord (j,k))
  simp only [Sheet.coord_tens]
  exact (l.rel_page_coord s j).tens (m.rel_page_coord t k)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
end Page

namespace OAI.NumberTheory.BSD.Rect
open HeckeWeil.AR

/-! ## Limits of grids -/

variable {I : Type*} {U : Ultrafilter I}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M P : I → Type*} {l m p : Type*}
  [∀ i, RankLat (L i)] [∀ i, RankLat (M i)] [∀ i, RankLat (P i)]
  [RankLat l] [RankLat m] [RankLat p]
  {rl : RLim U 1 L l} {rm : RLim U 1 M m} {rp : RLim U 1 P p}
  {β : Set.Ioc (0 : ℝ) 1}
  {D : ∀ i, QDegree ι (L i)} {E : ∀ i, QDegree κ (M i)}
  {F : ∀ i, QDegree (ι ⊕ κ) (P i)}
  {d : QDegree ι l} {e : QDegree κ m} {f : QDegree (ι ⊕ κ) p}
  {R : ∀ i, Rect (L i) (M i) (P i)} {r : Rect l m p}

variable (hd : QDegree.IsLimit rl D d β) (he : QDegree.IsLimit rm E e β)
  (hf : QDegree.IsLimit rp F f β)
  (hr : ∀ A B, rp.lim (fun i => (R i).box (A i) (B i)) = r.box (rl.lim A) (rm.lim B))
  (hg : ∀ i, (R i).QGrid (D i) (E i) (F i))
  {A : ∀ i, L i} {B : ∀ i, M i} {a : l} {b : m}

include hr hg in
private lemma tendsto_box
    (ha : QDegree.Rec rl D d A a) (hb : QDegree.Rec rm E e B b) :
    rp.lim (fun i => (R i).box (A i) (B i)) = r.box a b ∧
    (∀ᶠ i in (U : Filter I), (F i).reg ((R i).box (A i) (B i))) ∧
    Tendsto (fun i => (F i).d ((R i).box (A i) (B i))) U
      (𝓝 (QHerm.block (len b • d.d a) 0 (len a • e.d b))) := by
  have ev := ha.eventually_reg.and hb.eventually_reg
  refine ⟨by rw [hr, ha.lim, hb.lim], ev.mono fun i h => (hg i).reg_box h.1 h.2, ?_⟩
  refine (QHerm.continuous_block.continuousAt.tendsto.comp
    ((hb.len.smul ha.d).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (ha.len.smul hb.d)))).congr' ?_
  exact ev.mono fun i h => ((hg i).d_box h.1 h.2).symm

include hr hg

lemma rec_box_limit (hg' : r.QGrid d e f)
    (ha : QDegree.Rec rl D d A a) (hb : QDegree.Rec rm E e B b) :
    QDegree.Rec rp F f (fun i => (R i).box (A i) (B i)) (r.box a b) := by
  obtain ⟨hl, ev, ht⟩ := tendsto_box hr hg ha hb
  rw [← hg'.d_box ha.reg hb.reg] at ht
  exact ⟨hl, hg'.reg_box ha.reg hb.reg, ev, ht⟩

include hd he hf

lemma reg_box_limit (ha : d.reg a) (hb : e.reg b) :
    f.reg (r.box a b) := by
  obtain ⟨_, ha⟩ := hd.recover ha
  obtain ⟨_, hb⟩ := he.recover hb
  obtain ⟨hl, ev, ht⟩ := tendsto_box hr hg ha hb
  rw [← hl]
  exact (hf.limit ev ht).1

lemma spect_limit (hg' : r.QGrid d e f)
    {x : QCol ι} {z : QCol (ι ⊕ κ)}
    (hs : ∀ i, (R i).Spect ((D i).probe x) ((F i).probe z)) :
    r.Spect (d.probe x) (f.probe z) := by
  intro u v hu hv huv t
  obtain ⟨A, B, ha, hb, hab⟩ : ∃ A B, QDegree.Rec rl D d A u ∧ QDegree.Rec rl D d B v ∧
      ∀ᶠ i in (U : Filter I), A i ≤ B i := by
    obtain ⟨_, ha⟩ := hd.recover hu
    obtain ⟨_, hb⟩ := hd.recover hv
    obtain ⟨ha, hb⟩ := hd.sort ha hb huv
    exact ⟨_, _, ha, hb, .of_forall fun _ => le_trans inf_le_left le_sup_left⟩
  have ha' := rec_box_limit hr hg hg' ha he.rec_top
  have hb' := rec_box_limit hr hg hg' hb he.rec_top
  simp only [Pi.top_apply, box_top_right] at ha' hb'
  refine tendsto_nhds_unique (hf.tendsto_callBetween_probe ha' hb'
    (hab.mono fun i h => (R i).left_mono h) tendsto_const_nhds tendsto_const_nhds)
    (((hd.tendsto_callBetween_probe ha hb hab tendsto_const_nhds tendsto_const_nhds).mul
      he.rec_top.len).congr' ?_)
  filter_upwards [ha.eventually_reg, hb.eventually_reg, hab] with i hA hB hAB
  exact (hs i hA hB hAB t).symm

end OAI.NumberTheory.BSD.Rect

namespace OAI.NumberTheory.BSD.C11.Script.IsLimit

variable {I : Type} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Full] [D.Full] [∀ i, (C i).Tensor] [D.Tensor]
  {P : Transport C D} [P.Exact] [P.Monoidal]
  {X : ∀ i, (C i).Obj} {x : D.Obj} {U : Ultrafilter I} {ι : Type}
  {l : P.Link X x} {h : P.Ultra U} {S : ∀ i, Script (X i) ι}
  {T : Script x ι} {β : Set.Ioc (0:ℝ) 1}

variable (hl : IsLimit l h S T β)
include hl

lemma scalars {K : Type*} [Semiring K]
    {k : ∀ i, (C i).Scalars K} {k' : D.Scalars K}
    (hlin : P.Linear k k') (hs : ∀ i, (S i).Scalars (k i)) :
    T.Scalars k' :=
  fun w r => (hl (w.air X)).relaxPD.integral (hlin.rel_scalar _ r)
    (fun i => hs i _ r)

lemma tens (u v : AirWord X x ι)
    (s : Page u.hiObj u.loObj) (t : Page v.hiObj v.loObj) :
    QDegree.IsLimit ((((l.air u).page s).tens ((l.air v).page t)).rLim h)
      (fun i => ((S i).col ((u.hi i).add (v.hi i))).d
        ((s.hi i).tens (t.hi i) (.refl _)))
      ((T.col (u.lo.add v.lo)).d (s.lo.tens t.lo (.refl _))) β := by
  have g := hl (u.add v) (s.tens t)
  rw [l.air_add, Transport.Link.page_tens] at g
  exact g

variable [∀ i, (C i).TensorFlat] [D.TensorFlat]
  [∀ i, (C i).TensorVol] [D.TensorVol]

lemma prewarp (hw : ∀ i, (S i).Warps) : T.Prewarp := by
  intro u v s t
  let w := u.air X
  let z := v.air X
  let p := s.page w.hiObj
  let q := t.page z.hiObj
  exact fun _ _ =>
    Rect.reg_box_limit (R := fun i => (p.hiObj i).rect (q.hiObj i)) (r := s.obj.rect t.obj)
      (hl w p) (hl z q) (hl.tens w z p q)
      (((l.air w).page p).cut_tens ((l.air z).page q))
      (fun i => (hw i).qgrid (w.hi i) (z.hi i) (p.hi i) (q.hi i))

lemma spect (hw : ∀ i, (S i).Warps) (hs : ∀ i, (S i).Spect) (ht : T.Warps) :
    T.Spect := by
  intro u v s t y a b ha hb
  let w := u.air X
  let z := v.air X
  let p := s.page w.hiObj
  let q := t.page z.hiObj
  exact Rect.spect_limit (R := fun i => (p.hiObj i).rect (q.hiObj i))
    (r := s.obj.rect t.obj) (x := y) (z := Matrix.fromRows y 0)
    (hl w p) (hl z q) (hl.tens w z p q)
    (((l.air w).page p).cut_tens ((l.air z).page q))
    (fun i => (hw i).qgrid (w.hi i) (z.hi i) (p.hi i) (q.hi i))
    (ht.qgrid u v s t)
    (fun i => hs i (w.hi i) (z.hi i) (p.hi i) (q.hi i) y) ha hb

end OAI.NumberTheory.BSD.C11.Script.IsLimit
