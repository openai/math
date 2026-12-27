module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WBoard.BoardMove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Glaze

/-!
# Color induction for accuracy on boards

The energy counts F-colors, at a level F that reads the print.
Reduce to solid by splitting a pin or spoke into two pieces.

Pin splitting gives joint detection directly.
Spoke splitting gives joint detection *after* paying a guard at
the parent, which we propagate by `costPin` to a guard at
the root, which is regular if the root is free. If the root is
marked, first absorb the guard by enlarging the root pin (without
changing its support). Pay the guard there; vanish by induction;
return to the original by pin cancellation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat WBoard WZone LegTwist
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {F : Level}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {B C : WBoard I} {ps : List (Cut (STw p I))}
variable {x y : Wrd I} {M : S.TestMat x y} {d : STw p I}
variable {w : S.Print M d}

namespace Induct

structure OK (w : S.Print M d) (F : Level) (B : WBoard I) : Prop where
  wf : B.WFAt p
  ready (a) : a ∈ w.support → a.op.Ready S
  fits (a) : a ∈ w.support → ∀ k ∈ a.op.keys, B.Fits k
  reads (a) : a ∈ w.support → a.op.ReadsAt p S.n F
  zero (g) : B.Labels g → M g = 0

def Done (w : S.Print M d) (B : WBoard I) :=
  w.family (B.scuts p) = 0

def IH (w : S.Print M d) (F : Level) (n : ℕ) :=
  ∀ C, OK w F C → C.energy F < n → Done w C

variable {n : ℕ} {i r : I} {v : Place ℚ} {q : Cut Pole} {e : Cut Seam}

namespace OK

lemma change (h : OK w F B) (c : Change p B C) : OK w F C where
  wf := c.wfAt
  ready := h.ready
  fits a ha k hk := c.fits (h.fits a ha k hk)
  reads := h.reads
  zero g hg := h.zero g (c.labels hg)

lemma hears (h : OK w F B) (a) (ha : a ∈ w.support) :
    a.op.Heard S (B.scuts p) :=
  ⟨h.ready a ha, fun k hk => S.board_listens h.wf (h.fits a ha k hk)⟩

lemma down (h : OK w F B) (hd : Done w B) (hr : S.Restr (B.scuts p) ps) :
    w.family ps = 0 := by
  rw [← w.descend hr h.hears, hd, Sat.descend_zero]

lemma square (h : OK w F B) (hr : S.Restr (B.scuts p) ps) (s t hle) :
    (QSlot.res _ _ _ (hr x)).app s ≫ (w.family ps).app s t hle =
    (w.family (B.scuts p)).app s t hle ≫ (QSlot.res _ _ _ (hr y)).app t := by
  rw [← w.descend hr h.hears, Sat.res_descend]

lemma proj_zero (h : OK w F B) (hr : S.Restr (B.scuts p) ps)
    (hz : w.family ps = 0) (s t hle) :
    (w.family (B.scuts p)).app s t hle ≫ (QSlot.res _ _ _ (hr y)).app t = 0 := by
  rw [← h.square hr, hz, Sat.zero_app, comp_zero]

lemma solid (h : OK w F B) (hs : B.Solid F) : Done w B := by
  rcases S.board_labels h.wf with ⟨g,hg⟩|hz
  · have hd := w.display (g := g) h.hears fun a ha =>
      S.board_tuned h.wf hs hg (h.reads a ha) (h.fits a ha)
    rw [h.zero g hg] at hd
    exact hd.eq_zero (Impl.bright_board S h.wf)
  · have hx := QSlot.isZero_of_killed_zero (hz x)
    exact Sat.ext fun s _ _ => (hx.obj s).eq_of_src ..

lemma of_perm (h : OK w F B) (hn : B.energy F = n) (c : B.Perm C)
    (hd : OK w F C → C.energy F = n → Done w C) :
    Done w B :=
  let h' := h.change (c.change h.wf)
  h'.down (hd h' (c.energy.symm.trans hn)) (S.restr c.scuts.symm.subset)

lemma restr_pin {q'} (hle : q' ≤ q) :
    S.Restr ((B.pin r v q).scuts p) ((B.pin r v q').scuts p) := by
  rw [WBoard.scuts_pin,WBoard.scuts_pin]
  apply S.restr_of_le
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨_,List.mem_cons_self,OrderHomClass.mono (STw.ordPin p r) hle⟩
  · exact ⟨_,List.mem_cons_of_mem _ ha,le_rfl⟩

private lemma vanish_pair {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] {M : C} {t : T}
    {F : T ⥤ C} {p q r : Cut T} {ps : List (Cut T)}
    (h : p+q=r) (hr : QSlot.Reg (QSlot F (p::ps)) q)
    {as_ bs rs : List (Cut T)}
    {a : M ⟶ (QSlot F rs).obj t}
    (hp : QSlot.Restr F rs as_) (hq : QSlot.Restr F rs bs)
    (ea : as_ = p::ps) (eb : bs = q::ps) (er : rs = r::ps)
    (ep : a ≫ (QSlot.res _ _ _ hp).app t = 0)
    (eq : a ≫ (QSlot.res _ _ _ hq).app t = 0) :
    a = 0 := by
  subst as_ bs rs
  exact QSlot.ext_pair ((evaluation _ _).obj t) h hr hp hq
    (ep.trans (zero_comp ..).symm) (eq.trans (zero_comp ..).symm)

lemma pin (ih : IH w F n) (ns : ¬(pinColors F v q).Subsingleton)
    (h : OK w F (B.pin r v q)) (hn : (B.pin r v q).energy F = n) :
    Done w (B.pin r v q) := by
  obtain ⟨a,b,e,ha,la,lb⟩ := splitPin ns
  have ae : a ≤ q := le_self_add.trans e.le
  have be : b ≤ q := le_add_self.trans e.le
  have da : Done w (B.pin r v a) :=
    ih _ (h.change (shrink_pin h.wf ae)) (by simpa [← hn,energy_pin])
  have db : Done w (B.pin r v b) :=
    ih _ (h.change (shrink_pin h.wf be)) (by simpa [← hn,energy_pin])
  let P := STw.ordPin p r
  have e' : P a + P b = P q := by rw [← map_add,e]
  refine Sat.ext (fun s t hle => ?_)
  rw [Sat.zero_app]
  refine vanish_pair e'
    (ps := B.scuts p) (F := S.X y) ?_
    (restr_pin (B := B) (v := v) (S := S) ae y)
    (restr_pin (B := B) (v := v) (S := S) be y) rfl rfl rfl ?_ ?_
  · exact S.reg_of_acyclic y (S.acyclic_ordPin_pair y r ha) (S.killed List.mem_cons_self)
  · exact h.proj_zero (restr_pin ae) da s t hle
  · exact h.proj_zero (restr_pin be) db s t hle

lemma smaller_spoke (ih : IH w F n) (h : OK w F (B.spoke i r e))
    (hn : (B.spoke i r e).energy F = n) {a : Cut Seam} (ha : a ≤ e)
    (la : (edgeColors F a).ncard < (edgeColors F e).ncard) :
    w.family (edgeCut i r a :: (B.spoke i r e).scuts p) = 0 := by
  have h' := h.change (shrink_spoke h.wf ha)
  refine h'.down (ih _ h' (by simpa [← hn,energy_spoke])) (S.restr ?_)
  intro c hc
  rw [scuts_spoke] at hc
  rw [List.mem_cons, scuts_spoke]
  exact hc.imp_right Or.inr

lemma spoke_toll (ih : IH w F n) (ne : i ≠ r) (he : P2.edge e.val)
    (ns : ¬(edgeColors F e).Subsingleton) :
    ∃ g : Cut Pole, g.val.IsPin ∧ ∀ C : WBoard I, OK w F (C.spoke i r e) →
      (C.spoke i r e).energy F = n →
      (w.family ((C.spoke i r e).scuts p)).Dries (STw.ordPin p r g) := by
  obtain ⟨b,a,e',hab,lb,la⟩ := splitEdge ns
  have be : b ≤ e := le_self_add.trans e'.le
  have ae : a ≤ e := le_add_self.trans e'.le
  have hb := compact_of_le he be
  have ha := compact_of_le he ae
  obtain ⟨g,hg⟩ := RefinesPole.exists_costEdges Pole hb ha hab
  have ee : (edgeCut i r a : Cut (STw p I)) + edgeCut i r b = edgeCut i r e := by
    rw [add_comm,←e']
    exact (map_add (TMap.ofHom (pair i r)).cut b a).symm
  have pay := QSlot.pays_pair ee
    (S.regular_edge_pair y ne hb ha hab _ _ (.refl _))
    (S.killed_edge_pair ne hb ha hab hg y)
  refine ⟨g,((Seam.costEdges_pole ..).mp hg).pin,?_⟩
  intro C h hn
  rw [Sat.Dries.iff_post]
  intro s t hle
  have hr : S.Restr [edgeCut i r e] ((C.spoke i r e).scuts p) :=
    S.restr (by intro c hc; rw [List.mem_singleton.mp hc]; exact scuts_spoke.mpr (.inl rfl))
  have add (c) : S.Restr ((C.spoke i r e).scuts p) (c::(C.spoke i r e).scuts p) :=
    S.restr (fun _ => List.mem_cons_of_mem _)
  exact (pay.res (hr y)).zero_slot (add _ y) (add _ y)
    (h.proj_zero (add _) (smaller_spoke ih h hn ae la) s t hle)
    (h.proj_zero (add _) (smaller_spoke ih h hn be lb) s t hle) _ le_rfl

lemma paid_pin {a : Cut Pole} (h : OK w F (B.pin r v (q+a)))
    (ht : (w.family ((B.pin r v (q+a)).scuts p)).Dries (STw.ordPin p r a)) :
    Done w (B.pin r v q) := by
  refine Sat.ext fun s t hle => ?_
  have k : S.Restr ((B.pin r v (q+a)).scuts p) ((B.pin r v q).scuts p) :=
    restr_pin le_self_add
  rw [Sat.zero_app, ← cancel_epi ((QSlot.res _ _ _ (k x)).app s), comp_zero, h.square k]
  exact QSlot.res_vanish (rs := ((B.pin r v (q+a)).scuts p))
    (qs := ((B.pin r v q).scuts p)) (ps := B.scuts p) (map_add (STw.ordPin p r) q a).symm rfl rfl
    (Impl.regular_board S h.wf y) (k y) (ht.post s t hle)

-- As in `pin_to_pin` in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/WX/Anchor/Ties.lean`.
lemma pin_to_pin (he : P2.edge e.val) (hq : q.val.IsPin) :
    ∃ g : Cut Pole, g.val.IsPin ∧ costPin e.val q.val g.val := by
  obtain ⟨_,el⟩ := (Rx.ofSeam e.val).level
  obtain ⟨_,ql⟩ := (Rx.ofX q.val).level
  obtain ⟨_,b⟩ := Seam.Capped.of_edge he
  have hg := (finiteCosts_pin e.2 (fun _ h => b _ h.ne')).guards
    (el.mono le_sup_left) (ql.mono le_sup_right)
  exact ⟨⟨_,hg.nonneg⟩,hg.pin,(Seam.costPin_pole ..).mpr ⟨q.2,hq,hg⟩⟩

/-- Vanishing after paying the fee here (also with pins varied,
to enable enlarging a root pin to absorb the fee). -/
def Charged (w : S.Print M d) (F : Level) (n : ℕ) (B : WBoard I) (i : I) : Prop :=
  ∃ g : Cut Pole, g.val.IsPin ∧
    ∀ C : WBoard I, C.edges = B.edges → OK w F C → C.energy F = n →
      (w.family (C.scuts p)).Dries (STw.ordPin p i g)

lemma Charged.parent (hc : Charged w F n B i) (hw : B.WFAt p)
    (he : (i,r,e) ∈ B.edges) :
    Charged w F n B r := by
  obtain ⟨_,hp,h⟩ := hc
  obtain ⟨_,hp',ht⟩ := pin_to_pin (hw.edge he) hp
  refine ⟨_,hp', ?_⟩
  intro C e hok hn
  exact (h C e hok hn).slides
    (S.slides_guard y (hw.ne he) (S.board_edge_killed (by rwa [e])) ht)

lemma discharge (h : OK w F B) (hn : B.energy F = n) (hc : Charged w F n B i) :
    Done w B := by
  refine h.wf.vertices (P := fun i => Charged w F n B i → Done w B) ?_ ?_ ?_ i hc
  · rintro j hj ⟨_,_,hg⟩
    exact (hg B rfl h hn).zero (S.reg_board_free_ordPin h.wf hj y _)
  · rintro r v q hq ⟨g,_,hg⟩
    obtain ⟨C,hc,edges⟩ := exists_pin hq
    apply h.of_perm hn hc
    intro h₁ n₁
    obtain ⟨a,b,he,ha,c,en⟩ := absorb_pin F h₁.wf g
    have h₂ := h₁.change c
    have ht := hg (C.pin r v (q+a)) edges h₂ (en.trans n₁)
    rw [← he, map_add] at ht
    exact paid_pin h₂ (ht.sub
      (S.reg_of_acyclic y (S.acyclic_ordPin_pair y r ha) (S.board_pin_killed mem_pin)))
  · exact fun _ _ _ he ih hc => ih (hc.parent h.wf he)

lemma spoke (ih : IH w F n) (ns : ¬(edgeColors F e).Subsingleton)
    (h : OK w F (B.spoke i r e)) (hn : (B.spoke i r e).energy F = n) :
    Done w (B.spoke i r e) := by
  obtain ⟨g,hp,hg⟩ := spoke_toll ih (h.wf.ne mem_spoke) (h.wf.edge mem_spoke) ns
  refine h.discharge (i := r) hn ⟨g,hp,?_⟩
  rintro ⟨ps,es⟩ edges
  change es = _ at edges
  subst es
  exact hg ⟨ps,B.edges⟩

lemma done (h : OK w F B) : Done w B := by
  induction hn : B.energy F using Nat.strong_induction_on generalizing B with
  | h n ih =>
    have ih' : IH w F n := fun C hc hlt => ih _ hlt hc rfl
    by_contra hd
    apply hd
    apply h.solid
    constructor
    · intro r v q hq
      by_contra ns
      obtain ⟨_,c,_⟩ := exists_pin hq
      exact hd (h.of_perm hn c (pin ih' ns))
    · intro i r e he
      by_contra ns
      obtain ⟨_,c⟩ := exists_spoke he
      exact hd (h.of_perm hn c (spoke ih' ns))

end OK
end Induct

open Induct Filter

public lemma Impl.accurate_board (S : Sense R p I)
    (h : B.WFAt p) (hr : S.Restr (B.scuts p) ps) :
    S.Accurate B.Fits ps B.Labels := by
  rintro x y d f M (⟨rfl,_⟩|⟨w,rfl,ha,hk⟩) hz
  · rfl
  have hF : ∀ᶠ F in atTop, ∀ a ∈ w.support, a.op.ReadsAt p S.n F :=
    (eventually_all_finite w.support.finite_toSet).mpr
      fun a hm => (ha a hm).ready.wfAt.eventually_readsAt _
  obtain ⟨F,hF⟩ := hF.exists
  have ho : OK w F B := ⟨h,fun a hm => (ha a hm).ready,hk,hF,hz⟩
  exact ho.down ho.done hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
