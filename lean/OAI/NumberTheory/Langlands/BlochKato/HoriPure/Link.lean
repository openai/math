module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Optic.Comparison

/-!
# Linking families by specialization

A family and a vertical specialization of it are linked in a room if they
match in evaluations (first at Q and second at P), and they compare at P
by the optics. Closure properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}
  {i : Bool} {q : Chart G ι} {r : Room A i q} {V : Viewer A F} {J : Set F}

theorem has_eval (r : Room A i q) (V : Viewer A F) (t) :
    r.I.Has (V.eval r.P t) :=
  r.box ▸ V.has ..

theorem d_q (r : Room A i q) (V : Viewer A F) {t} (dq : Apart q t) :
    Apart (V.eval r.P t) q :=
  (d_eval V r.p_q.symm dq).symm

structure Linked (V : Viewer A F) (r : Room A i q) (t y : F) : Prop where
  int : t ≤ F.scalar 0
  dt : Apart r.P t
  dq : Apart q t
  dy : Apart r.P y
  spec : V.eval r.Q t = V.eval r.P y
  cmp (o : Optic r) : o.Compares (V.eval r.P t) (V.eval r.P y)

namespace Linked

variable {t y t' y' : F}

theorem dt_Q (h : Linked V r t y) : Apart r.Q t :=
  r.apart_Q h.dt h.dq

private theorem same (ht : t ≤ F.scalar 0) (dt : Apart r.P t) (dq : Apart q t)
    (e : V.eval r.Q t = V.eval r.P t) : Linked V r t t := by
  have d : Apart r.p r.Q :=
    apart_post i r.hp.symm r.pq r.hq
  refine ⟨ht, dt, dq, dt, e, fun o =>
    .same o (has_eval ..) ?_ (d_q r V dq)⟩
  rw [← e]
  exact (d_eval V d (r.apart_p dt)).symm

theorem const {u} (hu : Ivl.unit.Has u) (du : Apart r.P u) (dq : Apart q u) :
    Linked V r (constant V u) (constant V u) := by
  refine same inf_le_left (d_constant V du) (d_constant V dq) ?_
  rw [eval_constant V hu (r.apart_Q du dq), eval_constant V hu du, r.box, r.box_Q]

theorem hslot (X) : Linked V r (V.slot i X) (V.slot i X) := by
  refine same (V.slot_le ..) (d_slot V r.P.supported _ _) (d_slot V q.supported _ _) ?_
  rw [V.eval_slot, V.eval_slot, r.slot_h, r.slot_h_Q]

theorem vslot (X) :
    Linked V r (V.slot (!i) X) (constant V (A.slot q X)) := by
  have d := r.seams.mobile.apart_slot r.p_q X
  have e := eval_constant V (r.passive_q X).has d
  rw [r.box] at e
  refine ⟨V.slot_le .., d_slot V r.P.supported _ _, d_slot V q.supported _ _,
    d_constant V d, ?_, ?_⟩
  · rw [e, V.eval_slot, r.slot_v_Q]
  · intro o
    rw [e, V.eval_slot, r.slot_v]
    exact .slot_pair o X

theorem inf (h : Linked V r t y) (h' : Linked V r t' y') :
    Linked V r (t ⊓ t') (y ⊓ y') where
  int := inf_le_left.trans h.int
  dt := d_inf h.dt h'.dt
  dq := d_inf h.dq h'.dq
  dy := d_inf h.dy h'.dy
  spec := by rw [V.eval_inf h.dt_Q h'.dt_Q, V.eval_inf h.dy h'.dy, h.spec, h'.spec]
  cmp o := by
    rw [V.eval_inf h.dt h'.dt, V.eval_inf h.dy h'.dy]
    exact (h.cmp o).sup (h'.cmp o) (has_eval ..)

theorem sup [Infinite ι] [T2Space G] (H : Straight V i J)
    (h : Linked V r t y) (h' : Linked V r t' y') (hy : y ∈ J) (hy' : y' ∈ J) :
    Linked V r (t ⊔ t') (y ⊔ y') where
  int := sup_le h.int h'.int
  dt := d_sup h.dt h'.dt
  dq := d_sup h.dq h'.dq
  dy := d_sup h.dy h'.dy
  spec := by
    rw [V.eval_sup h.dt_Q h'.dt_Q h.int h'.int,
      V.eval_sup h.dy h'.dy (H.int hy) (H.int hy'), h.spec, h'.spec]
  cmp o := by
    rw [V.eval_sup h.dt h'.dt h.int h'.int,
      V.eval_sup h.dy h'.dy (H.int hy) (H.int hy')]
    exact .inf H (h.cmp o) (h'.cmp o) (.intro hy h.dy) (.intro hy' h'.dy)

end Linked

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
