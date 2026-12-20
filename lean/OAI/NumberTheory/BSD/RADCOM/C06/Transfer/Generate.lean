module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateRight
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Connectivity
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Zero-deviation lanes generate
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP Arr Connectivity

variable {C : Sheet}

private structure Closed (p : C.Ob → Prop) : Prop where
  plus (X Y) : p X → p Y → p (X ⊞ Y)
  mono (i : C.Arr) : i.Mono → p i.tgt → p i.src
  epi (q : C.Arr) : q.Epi → p q.src → p q.tgt

private theorem Closed.gate {D : Sheet} {p} (h : Closed p)
    (F : C.Map D) [F.Total] [F.PP] [F.Reflects]
    {X Y Z} {i j} (a : i :ₒ X ⟶ Z) (b : j :ₒ Y ⟶ Z)
    (split : ((F.arr i).copair (F.arr j)).Iso) : p Z ↔ p X ∧ p Y := by
  have iso : (i.copair j).Iso := by
    rw [← F.iso_arr_iffT, ← F.copair_addatorT (a.tgt.trans b.tgt.symm)]
    exact split.comp (F.iso_addatorT ..) (by simp)
  have eq := a.copair b
  have e : p (i.copair j).tgt ↔ p (i.copair j).src :=
    ⟨h.mono _ iso.mono,h.epi _ iso.epi⟩
  rw [eq.src,eq.tgt] at e
  rw [e]
  exact ⟨fun v => ⟨h.mono _ (X.mono_inl Y) v, h.mono _ (X.mono_inr Y) v⟩,
    fun ⟨x,y⟩ => h.plus X Y x y⟩

private theorem Closed.spread {Q : Shape} {D : Sheet} [C.Length] [D.Length]
    {r : Rep Q C} {e : Rep Q D} (free : Free e r)
    {p} (h : Closed p) (lane : ∀ l, p (r.ob l)) (X) : p X := by
  have all (t) : p (r.obj t) := by
    induction t with
    | leaf l => simpa only [Rep.obj] using lane l
    | plus A B i j => simpa only [Rep.obj] using h.plus _ _ i j
  obtain ⟨t,Y,i,q,u,m,v,n⟩ := free.spans X
  have sub := h.mono i m
  rw [u.src,u.tgt] at sub
  rw [← v.tgt]
  apply h.epi q n
  rw [v.src]
  exact sub (all t)

private theorem Closed.zero {D : Sheet} {p} (h : Closed p)
    (F : C.Map D) [F.Total] [F.PP] [F.Reflects]
    {X Y} (y : p Y) (z : (F.ob X).full = ⊥) : p X := by
  have m : (X.zero Y).Mono := by
    rw [← F.mono_arr_iffT]
    exact bot_unique ((F.arr _).ker_le_full.trans (by rw [Map.src_arr]; exact le_of_eq z))
  exact h.mono _ m y

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
variable {M : Meter W} {d : State W P E} {r : Rep M.Q C}

open WallDom

section

variable (M) (a : Arity M.g) (y : M.S.Lane)

private def lane {A} (h : (rat a.axes).Valid A) : M.Q.Lane :=
  (⟨a,_,offset_width h,offset_on h⟩,y)

private def edge (i : M.S.Edge y y) {A} {p : Wall ℤ}
    (v : (rat a.axes).Valid A) (hp : (rat a.axes).Step p) :
    M.Q.Edge (lane M a y (v.back hp)) (lane M a y v) :=
  (⟨.wall p, allowed_of_step hp, hp.ray.cols, rfl, by
    show offset a.axes (A-p.wt) + p.wt = offset a.axes A
    rw [← offset_add, sub_add_cancel]⟩, i)

end

variable [PacketRF.Transport] [WallDetTheory]
variable [C.Ab] [C.Length] [C.Ranked]

private theorem lane_propagation (hd : d.Valid 1) (ids : IdEdges M.coeff)
    (free : Free (d.play M) r)
    {p} (h : Closed p) (base : ∀ X, Base r X → p X)
    (a : Arity M.g) (y : M.S.Lane) {A} (v : (rat a.axes).Valid A) :
    p (r.ob (lane M a y v)) := by
  obtain ⟨F, _,_,_,real⟩ := realization free (hd.play M)
  have := F.reflects_of_length
  have std := ((hd.right (M.coeff.ob y)).basic a.axes).wall
  let f (X) := ∀ w : (rat a.axes).Valid X, p (r.ob (lane M a y w))
  have eval {X} (w : (rat a.axes).Valid X) : f X = p (r.ob (lane M a y w)) :=
    propext ⟨fun t => t w, fun t _ => t⟩
  have init : f (.diagId a.axes) :=
    fun _ => base _ ⟨_,neg_add_cancel _,rfl⟩
  by_cases pd : A.PosDefOn a.axes
  swap
  · apply h.zero F (init (valid_diagId ..))
    rw [real.ob]
    exact std.zero_of_not_posDef v pd
  refine Splits.truth ?_ init v pd v
  intro X u t w pos hu ht alt e
  rw [eval w, eval (w.back hu), eval (w.back ht)]
  obtain ⟨i,hi⟩ := ids y
  apply propext
  refine h.gate F (free.valid (edge M a y i w hu)) (free.valid (edge M a y i w ht)) ?_
  rw [real.arr, real.arr]
  let arr (u : Wall ℤ) := d.arrow (.wall u) (offset a.axes (X-u.wt))
  change ((arr u ⋆[W.ract P] M.coeff.arr i).copair
    (arr t ⋆[W.ract P] M.coeff.arr i)).Iso
  rw [hi]
  exact std.split w pos hu ht alt e

public theorem generates_base (hd : d.Valid 1) (ids : IdEdges M.coeff)
    (free : Free (d.play M) r) : Generates (Base r) := by
  intro p base plus mono epi
  have h : Closed p := ⟨plus,mono,epi⟩
  apply h.spread free
  rintro ⟨x,y⟩
  have w : (rat x.arity.axes).Valid x.dev := ⟨x.support,x.valid⟩
  have v := (valid_diagId _ false).add w
  have e : lane M x.arity y v = (x,y) :=
    Prod.ext (Lane.ext rfl (neg_add_cancel_left ..)) rfl
  rw [← e]
  exact lane_propagation hd ids free h base _ _ v

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
