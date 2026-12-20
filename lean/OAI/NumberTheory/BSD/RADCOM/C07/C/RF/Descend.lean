module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Vertex
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-!
# From generic votes to RF pens

The proposed action on generic vertices descends. It respects the
diagram by voter naturality for the edge transformations, and it is
integral on tape since it comes there from a neutral action.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Wires
open Sheet Arr Pen Filter

variable {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
  {T : Tower} {r : Recipe} {U : W.N.Ob}
  (t : Wires W P) (R : Reset T r U)
  (v : Voter T (W.R P) r)

def descentPredicate (d d' : HMat ℕ) (s : T.A) (f : (W.R P).Arr) : Prop :=
  (f :ₒ (v.pen.obj d ⋆[W.ract P] U) ⟶ (v.pen.obj d' ⋆[W.ract P] U)) ∧
  ∀ a, (W.gv P a).arr f = (t.vote R v a).map d d' s

local instance : Nonempty (W.R P).Arr := ⟨(0 : (W.R P).Ob).id⟩

/-- RF reset candidate by descent. -/
def descend : RStep T W P r U where
  act v := Pen.of v.pen.supp v.pen.dom (fun d => v.pen.obj d ⋆[W.ract P] U)
    (fun d d' s => Classical.epsilon (t.descentPredicate R v d d' s))
  supp _ := rfl
  dom _ := rfl
  obj _ _ := rfl

theorem descend_obj (a d) :
    (((t.descend R).act v).push (W.gv P a)).obj d = (t.vote R v a).obj d :=
  W.ob_gv_star ..

private theorem edge_star (e : SlotE) (X : (W.R P).Ob) (U : W.N.Ob) :
    (W.η.table (W.rf (X ⋆[W.ract P] U))).arr e =
      (edgeTrans W P e).app X * (spec U).id := by
  rw [W.rf_star, edgeTrans_app, spec, W.νη_ob]
  rw [← W.η.arr_idT, ← W.η.arr_mulT]
  rfl

def Aligned : Prop :=
  ∀ e : SlotE, (t.vote R v e.src).HomOn (t.vote R v e.tgt)
    (fun d => (edgeTrans W P e).app (v.pen.obj d) * (spec U).id) (widths r.x)

private theorem can_descend (ha : t.Aligned R v) {d d' s}
    (hd : d ∈ widths r.x) (hd' : d' ∈ widths r.x) (hs : s ∈ T.H (d'-d)) :
    ∃ f, t.descentPredicate R v d d' s f := by
  let obj (d) := v.pen.obj d ⋆[W.ract P] U
  have m : (W.η.table (W.rf (obj d))).IsHom (W.η.table (W.rf (obj d')))
      (fun a => (t.vote R v a).map d d' s) := by
    refine ⟨fun a => ?_, fun e => ?_⟩
    · change _ :ₒ (((t.descend R).act v).push (W.gv P a)).obj d ⟶
        (((t.descend R).act v).push (W.gv P a)).obj d'
      rw [descend_obj, descend_obj]
      exact map_on ..
    · unfold obj
      rw [edge_star, edge_star]
      exact (ha e).natural hd hd' hs
  apply W.genericExtendR m
  intro w
  refine ⟨W.bundle_vertex (.tape w) _, W.bundle_vertex (.tape w) _, m.on (.tape w),
    ((R.apply (ballot v (.tape w))).map d d' s).widen, ?_,
    ((t.tape_vote R v w).map hd hd' hs).symm⟩
  have eq (d) : (W.rf (obj d)).T w = ((R.apply (ballot v (.tape w))).obj d).widen := by
    rw [R.obj]
    exact W.ob_vertex_star ..
  rw [eq, eq]
  exact W.NIncl.arr_on (map_on ..)

theorem descend_vote (ha : t.Aligned R v) (a) :
    (((t.descend R).act v).push (W.gv P a)).EqOn (t.vote R v a) (widths r.x) where
  obj _ := t.descend_obj ..
  map hd hd' hs := by
    have h := Classical.epsilon_spec (can_descend t R v ha hd hd' hs)
    rw [push_map]
    unfold descend
    dsimp only
    rw [of_map h.1]
    exact h.2 a

variable {v} [W.Linear KB] {l : Filter (Reset T r U)} {Y : Tests T W.G}
  (h : Rebase W.νη Y r U l)
include h

theorem aligned (hv : v.Valid) : ∀ᶠ R in l, t.Aligned R v :=
  h.simultaneous fun e => t.vote_natural h hv hv (hv.across_trans (edgeTrans W P e))

theorem fine [T.BasicLaws] (hv : v.Valid) :
    ∀ᶠ R in l, ((t.descend R).act v).Fine := by
  filter_upwards [t.aligned h hv, h.fine (ballot_valid hv (.tape 1))] with R ha hb
  let F := W.gv P (.tape 1)
  have e := ((t.descend_vote R v ha (.tape 1)).trans
    (t.tape_vote R v 1)).mono (E := (((t.descend R).act v).push F).dom)
    hv.dom.subset
  have p := hb.pushT W.νη
  have ds := R.supp (ballot v (.tape 1))
  have dd := R.dom (ballot v (.tape 1))
  have : F.Reflects := W.reflects_gv P (by simp)
  exact ⟨(push_ex F (all_dom ..)).mp (e.ex_congr p.ex ds.symm dd.symm),
    (push_linear F (all_dom ..)).mp (e.linear p.linear dd.symm.subset),
    hv.nonempty⟩

theorem natural {w : Voter T (W.R P) r} (hv : v.Valid) (hw : w.Valid)
    {f a} (hf : v.Hom w (W.gv P a) f) :
    ∀ᶠ R in l, (((t.descend R).act v).push (W.gv P a)).Hom
      (((t.descend R).act w).push (W.gv P a)) (fun d => f d * (spec U).id) := by
  filter_upwards [t.aligned h hv, t.aligned h hw,
    t.vote_natural h hv hw (hf.across hv hw)] with R ha hb hc
  exact (hc.of_eqOn (t.descend_vote R v ha _) (t.descend_vote R w hb _)).hom
    (Set.inter_subset_left.trans hv.dom.subset)

end OAI.NumberTheory.BSD.RADCOM.Rot.Wires
