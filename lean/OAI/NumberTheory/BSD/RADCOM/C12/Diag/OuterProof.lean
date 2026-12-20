module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterBuild
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-! Witness characterization via cuts and clear representatives. -/

noncomputable section
universe u
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} [FreeUl U] [Pack.Theory.{u}]

namespace OuterData

variable (o : OuterData F L) {P Q : Pack F L}

omit [D.Here] [FreeUl U] [Pack.Theory] in
private theorem lift_price {y t} (h : P.Price y t) :
    ∃ x, x ≤ (o.link P).src.full ∧ (o.link P).cut x = y := by
  obtain ⟨X,hX,hx⟩ := UP.ob_lift (o.link P).src
  have e := (o.src_link P X).mpr ⟨hX,hx⟩
  obtain ⟨z,_,hz,-⟩ := h.exists_quote
  let x := fun i => W.nCut (X i).widen (z i)
  have hc : ∀ᶠ i in U, W.Clear (X i).widen (z i) := by
    filter_upwards [hz.clear,e] with i hi he
    rwa [← he]
  have hl : ∀ᶠ i in U, x i ≤ (X i).full :=
    hc.mono fun i hi => hi.nCut_le
  refine ⟨UP.cut U x, by rw [← hx]; exact UP.cut_le hX hl, ?_⟩
  have he : (fun i => F.g.cut (W.νη.cut (x i))) =ᶠ[U] fun i => F.g.cut (z i) :=
    hc.mono fun _ hi => congrArg _ hi.νη_nCut
  exact ((o.cut_link P e hl).congr he).eq.symm.trans hz.cut.eq

private theorem wit_iff (h : P.NL) {y} :
    P.Wit y ↔ ∃ x, x ≤ (o.link P).src.full ∧ (o.link P).cut x = y := by
  refine ⟨fun k => o.lift_price k.price, ?_⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨X,hX,hX'⟩ := UP.ob_lift (o.link P).src
  have e := (o.src_link P X).mpr ⟨hX,hX'⟩
  rw [← hX'] at hx
  obtain ⟨z,hz,rfl⟩ := UP.cut_lift_on hX hx
  refine h.wit_of_cut (xs := fun i => W.νη.cut (z i))
    (o.cut_link P e (.of_forall hz)) ?_
  filter_upwards [e] with i hi
  rw [hi]
  exact W.clear_νη (hz i)

omit [D.Here] [FreeUl U] [Pack.Theory] in
private theorem lift_graph {f} (h : P.Graph Q f) :
    ∃ e, (e :ₒ (o.link P).src ⟶ (o.link Q).src) ∧ (o.link P).arr (o.link Q) e = f := by
  obtain ⟨x,hx,e⟩ := o.lift_price h.wit.price
  rw [o.link_plus, Map.Link.src_plus] at hx
  rw [o.link_plus] at e
  have hf := h.on
  rw [← o.tgt_link, ← o.tgt_link] at hf
  have g := hf.isGraph
  rw [← e, Map.Link.isGraph_cut_iff _ _ hx] at g
  obtain ⟨a,ha,rfl⟩ := g.exists_arr
  exact ⟨a,ha,by rwₒ [← Arr.graph_inj, ← Map.Link.cut_graph, e]⟩

private theorem graph_iff (p : P.NL) (q : Q.NL) {f} :
    P.Graph Q f ↔ ∃ e, (e :ₒ (o.link P).src ⟶ (o.link Q).src) ∧
      (o.link P).arr (o.link Q) e = f := by
  refine ⟨o.lift_graph, ?_⟩
  rintro ⟨e,he,rfl⟩
  have h := Map.Link.arr_on (o.link P) (o.link Q) e
  rw [o.tgt_link, o.tgt_link] at h
  rw [p.graph_iff q h, o.wit_iff (p.plus q), o.link_plus, Map.Link.src_plus]
  exact ⟨e.graph, he.isGraph.1, by rwₒ [Map.Link.cut_graph]⟩

private theorem same (p : P.NL) (q : Q.NL) (h : o.link P = o.link Q) :
    P.Same Q := by
  apply Pack.Same.of_graph
  · rw [o.graph_iff p q, ← h, ← o.tgt_link]
    exact ⟨(o.link P).src.id, by wt, Map.Link.arr_id _⟩
  · rw [o.graph_iff q p, ← h, ← o.tgt_link]
    exact ⟨(o.link P).src.id, by wt, Map.Link.arr_id _⟩

include o in
private theorem exists_outer : Nonempty (Outer F L) := by
  have ex (l : o.g.Link) : ∃ P : Pack F L, P.NL ∧ o.link P = l := by
    obtain ⟨X,hX,e⟩ := UP.ob_lift l.src
    obtain ⟨P,h,hp,-⟩ := o.surj l hX e
    exact ⟨_,hp,h⟩
  choose R hR h using ex
  have unique {P : Pack F L} (p : P.NL) {l} (e : o.link P = l) :
      (R l).tgt = P.tgt :=
    (o.same (hR l) p ((h l).trans e.symm)).eq
  exact ⟨{
    toOuterData := o
    lift_price := o.lift_price
    lift_graph := o.lift_graph
    wit_iff := o.wit_iff
    graph_iff := o.graph_iff
    realize := R
    nl_realize := hR
    link_realize := h
    same := o.same
    obj := fun l => (R l).tgt
    neutral_obj l := (hR l).neutral
    eta_obj l := by
      change (R l).base = _
      rw [← o.tgt_link, h]
    obj_link p := unique p rfl
    obj_zero := unique Pack.NL.zero o.link_zero
    obj_one := unique Pack.NL.one o.link_one
    obj_plus l m := unique ((hR l).plus (hR m)) (by rw [o.link_plus, h, h])
    obj_mul l m := unique ((hR l).mul (hR m)) (by rw [o.link_mul, h, h]) }⟩

end OuterData
end OAI.NumberTheory.BSD.RADCOM.Diag

namespace OAI.NumberTheory.BSD.RADCOM.Diag

public theorem outerTheorem [Pack.Theory.{u}] : OuterTheorem.{u} where
  exists_outer F L :=
    (OuterBuild.exists_data F L).elim OuterData.exists_outer

end OAI.NumberTheory.BSD.RADCOM.Diag
