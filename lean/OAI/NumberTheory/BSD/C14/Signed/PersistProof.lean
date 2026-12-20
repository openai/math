module

public import OAI.NumberTheory.BSD.C14.Signed.Persistence

import OAI.NumberTheory.BSD.C14.Signed.BinaryCut
import OAI.NumberTheory.BSD.C14.Signed.Transport.Gaussian
import OAI.NumberTheory.BSD.C14.Signed.Transport.Stage
import OAI.NumberTheory.BSD.Cat.Ultra.Wiring
import OAI.NumberTheory.BSD.Cat.Ultra.Single
import OAI.NumberTheory.BSD.Cat.Scale

/-! # Proof of persistence -/

noncomputable section
namespace OAI.NumberTheory.BSD.Binary
open ShaFiniteness Stage Transport Link BinaryData Filter HeckeWeil.AR

variable {ι : Type*} {C : ι → Stage} {D : Stage}
  [∀ i, (C i).Tensor] [D.Tensor]
  {T : Transport C D} [T.Exact] [T.Monoidal]

lemma rel_tens {X Y : ∀ i, (C i).Obj} {x y}
    {l : T.Link X x} {m : T.Link Y y} {U V u v}
    (h : l.relCut U u) (k : m.relCut V v) :
    (l.tens m).relCut (fun i => U i ⊗ₛ V i) (u ⊗ₛ v) :=
  ((l.rel_incl h).tens (m.rel_incl k)).range

abbrev page {X : ∀ i, (C i).Obj} {x : D.Obj} (l : T.Link X x) (s : Finset ℕ) :
    T.Link (fun i => powObj (X i) s) (powObj x s) :=
  Link.tensor fun _ : s => l

section
variable [∀ i, (C i).Full] [D.Full]
  (B : ∀ i, Binary (C i)) (b : BinaryData D)
  (l : T.Link (fun i => (B i).bit) b.bit)
  {s t r : Finset ℕ}

omit [T.Exact] in
lemma merge_rel (d : Disjoint s t) (h : s ∪ t = r) :
    ((page l s).tens (page l t)).relIso (page l r)
      (fun i => (B i).merge d h) (b.merge d h) :=
  (rel_tensorSum (fun _ : s ⊕ t => l)).symm.trans
    (rel_tensorEquiv (unionEquiv d h) (fun _ => l))

variable {U : Ultrafilter ι} (H : T.Limit U)

abbrev conv (s : Finset ℕ) := (page l s).relF2 H

lemma act_rel (g)
    (ha : (page l s).relIso (page l s) (fun i => (B i).act s g) (b.act s g))
    {x y} (hx : conv B b l H s x y) :
    conv B b l H s (fun i => (B i).action s g (x i)) (b.action s g y) :=
  hx.grade (fun i => ((B i).act s g).embed.toGrade) (b.act s g).embed.toGrade
    tendsto_const_nhds fun V => (ha.hom.map ((page l s).rel_cut V)).eq

variable [∀ i, (C i).TensorVol] [D.TensorVol]

lemma left_rel (d : Disjoint s t) (h : s ∪ t = r) {x y} (hx : conv B b l H s x y) :
    conv B b l H r (fun i => (B i).left d h (x i)) (b.left d h y) := by
  refine hx.grade (fun i => ((B i).embed_left d h).toGrade)
    (b.embed_left d h).toGrade ?_ fun V =>
      ((merge_rel B b l d h).hom.map
        (rel_tens ((page l s).rel_cut V) (page l t).rel_top)).eq
  simpa only [Pi.one_apply, one_mul] using H.tendsto_vol (page l t)

lemma right_rel (d : Disjoint s t) (h : s ∪ t = r) {x y} (hx : conv B b l H t x y) :
    conv B b l H r (fun i => (B i).right d h (x i)) (b.right d h y) := by
  refine hx.grade (fun i => ((B i).embed_right d h).toGrade)
    (b.embed_right d h).toGrade ?_ fun V =>
      ((merge_rel B b l d h).hom.map
        (rel_tens (page l s).rel_top ((page l t).rel_cut V))).eq
  simpa only [Pi.one_apply, one_mul] using H.tendsto_vol (page l s)

omit [∀ i, (C i).TensorVol] [D.TensorVol] in
lemma unique {x y a c} (ha : (page l s).relF H x a) (hc : (page l s).relF H y c)
    (he : ∀ i, x i = y i) : a = c :=
  (ha.congr_all he).unique hc

lemma transfer
    (ha : ∀ s g, (page l s).relIso (page l s) (fun i => (B i).act s g) (b.act s g))
    (hp : ∀ s, conv B b l H s (fun i => (B i).P s) (b.P s))
    (hm : ∀ s, conv B b l H s (fun i => (B i).M s) (b.M s)) :
    b.Good where
  vol_bit := tendsto_nhds_unique (H.tendsto_vol l) (by
    simp_rw [Pi.one_apply, one_mul, (B _).good.vol_bit]
    exact tendsto_const_nhds)
  act_one s := (ha s 1).congr_eq (page l s).rel_refl (fun i => (B i).good.act_one s)
  act_mul s g k := (ha s _).congr_eq ((ha s k).trans (ha s g))
    fun i => (B i).good.act_mul ..
  act_addr s g e he := (ha s g).congr_eq (rel_tensorEquiv e fun _ => l)
    fun i => (B i).good.act_addr s g e he
  act_union {s t r} d h g k wg ek :=
    let mer := merge_rel B b l d h
    (((ha s g).tens (page l t).rel_refl).trans mer).congr_eq (mer.trans (ha r k))
      fun i => (B i).good.act_union d h g k wg ek
  P_law s := ((page l s).rMap H).FLim_zero.gaussian (hp s).toFLim
    (fun i => (B i).good.P_law s) tendsto_const_nhds
  P_act s g := unique B b l H
    (act_rel B b l H g (ha s g) (hp s)).toFLim (hp s).toFLim
    fun i => (B i).good.P_act s g
  P_union {s t r} d h := unique B b l H
    ((left_rel B b l H d h (hp s)).toFLim.cadd (right_rel B b l H d h (hp t)).toFLim)
    (hp r).toFLim fun i => (B i).good.P_union d h
  M_law s := ((page l s).rMap H).FLim_zero.gaussian (hm s).toFLim
    (fun i => (B i).good.M_law s) tendsto_const_nhds
  M_act s g := unique B b l H
    (act_rel B b l H g (ha s g) (hm s)).toFLim (hm s).toFLim
    fun i => (B i).good.M_act s g
  M_union {s t r} d h := unique B b l H
    ((left_rel B b l H d h (hm s)).toFLim.cadd (right_rel B b l H d h (hm t)).toFLim)
    (hm r).toFLim fun i => (B i).good.M_union d h
  antipode s := unique B b l H ((hp s).toFLim.cadd (hm s).toFLim)
    ((page l s).rMap H).FLim_zero fun i => (B i).good.antipode s
  P_control {s t r} d h g hg :=
    let hx := left_rel B b l H d h (hp s)
    unique B b l H (act_rel B b l H g (ha r g) hx).toFLim hx.toFLim
      fun i => (B i).good.P_control d h g hg
  P_displ {s t r} d h g :=
    let hx := left_rel B b l H d h (hp s)
    hx.gaussian (act_rel B b l H g (ha r g) hx) fun i => (B i).good.P_displ d h g

end

lemma under : UnderLimits := by
  intro ι C D _ _ _ _ _ _ _ _ T _ _ U H adm hB
  let B := fun i => (hB i).some
  have h := adm (fun i => (B i).bit) fun i => (B i).good.vol_bit
  let l := T.root h
  let b : BinaryData D :=
    { bit := T.obj h
      act := fun s g => (page l s).mapIso (page l s) (fun i => (B i).act s g)
      P := fun s => ((page l s).rMap H).flim fun i => (B i).P s
      M := fun s => ((page l s).rMap H).flim fun i => (B i).M s }
  refine ⟨b, transfer B b l H ?_ ?_ ?_⟩
  · exact fun s g => (page l s).rel_mapIso (page l s) (fun i => (B i).act s g)
  · exact fun s => (((page l s).rMap H).FLim2_marginal (fun i => (B i).good.P_law s)).1
  · exact fun s => (((page l s).rMap H).FLim2_marginal (fun i => (B i).good.M_law s)).1

public theorem persistProof : Persistence where
  ultra := under
  ultra1 := under
  map F _ _ _ h := under (F.transport_limit (pure ())) (fun _ _ => trivial) (fun _ => h)

end OAI.NumberTheory.BSD.Binary
