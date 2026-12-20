module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Thread
import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Bracket
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Sliding i in loop traces. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop Moves Shapes

section
variable (x y : QRow ℕ)

lemma turn_turn : turn (turn x) = -x := by
  unfold turn
  rw [← QMat.mul_assoc, ← QMat.scalar_mul, qi_mul_qi]
  simp

lemma turn_sq : (turn x).sq = x.sq := by
  apply HMat.ext
  rw [HMat.mat_sq,HMat.mat_sq]
  unfold turn
  rw [QMat.adj_mul,QMat.adj_scalar,QMat.mul_assoc, ← QMat.mul_assoc _ _ x,
    ← QMat.scalar_mul]
  simp

lemma ux_turn : ux (turn x) = ux x := by rw [ux,turn_sq]; rfl

lemma bra_turn : bra (turn x) y = -bra x (turn y) := by
  unfold turn; rw [bra_slide,star_qi]; simp

lemma bra_turn_turn : bra (turn x) (turn y) = bra x y := by
  rw [bra_turn, turn_turn, bra_neg_right, neg_neg]

lemma bra_self_turn : bra x (turn x) = 0 := by
  have h : bra x (turn x) = -bra x (turn x) := (bra_comm ..).trans (bra_turn ..)
  have : IsAddTorsionFree (DiffOp (HMat ℕ)) := .of_isTorsionFree ℝ _
  refine smul_right_injective _ (by decide : (2:ℕ) ≠ 0) ?_
  dsimp only
  rw [two_smul, smul_zero]
  exact eq_neg_iff_add_eq_zero.mp h

end

lemma Pick.sq (p : Pick) (e : Face) :
    (p.row e).sq = HMat.diagId {p.axis e} := by
  unfold row
  split
  · rw [turn_sq,QMat.sq_unitRow]
  · rw [QMat.sq_unitRow]

def Pick.lit : Pick → Pick
  | .a | .ia => .ia
  | .b | .ib => .ib

@[simp] lemma Pick.lit_axis (p : Pick) (e) : p.lit.axis e = p.axis e := by cases p <;> rfl

lemma Pick.lit_phased (p : Pick) : p.lit.phased = true := by cases p <;> rfl

lemma Pick.turn_row {p : Pick} {e : Face} (h : p.col e.shape = .M)
    (hp : p.phased = false) : p.lit.row e = turn (p.row e) := by
  rw [row,row,lit_axis, lit_phased, hp, axis_color,h]
  rfl

variable {κ : Type*}

/-- Add phase at output (used if output M and unphased). -/
def Move.lit (x : Move κ) : Move κ := ⟨x.edge,x.pin,x.pout.lit⟩

@[simp] lemma Move.lit_mk (k : κ) (i o) : (mk k i o).lit = mk k i o.lit := rfl

variable [Deck κ]

lemma Move.turn_out {x : Mark κ} (h : tgt x = .M) (hp : x.pout.phased = false) :
    x.lit.outRow = turn x.outRow :=
  Pick.turn_row (e := x.edge.face) (by rw [x.edge.shape_face]; exact h) hp

lemma lower_lit (x : Mark κ) (l : List (Mark κ)) :
    lower (x.lit :: l) = lower (x :: l) := by
  by_cases h : l = []
  · subst l; rfl
  · exact (lower_append (l:=[x.lit]) h).trans (lower_append (l:=[x]) h).symm

lemma thread_lit (x : Mark κ) (l : List (Mark κ)) :
    thread (x.lit :: l) = thread (x :: l) := by
  rw [thread,thread]
  rfl

namespace Skeleton

variable {P : Page κ} (h : Skeleton P)

include h

lemma zero_single (e : Tile κ) : P [e] 0 = 0 := by
  simpa [Face.diag] using h.diag e 0 0

lemma eval_pick (e : Tile κ) (p : Pick) :
    P [e] (p.row e.face).sq = 1 := by
  rw [p.sq]
  have a := h.diag e 1 0
  have b := h.diag e 0 1
  simp only [Face.diag,one_smul,zero_smul, add_zero,zero_add] at a b
  cases p <;> first | exact a | exact b

lemma ux_pick (e : Tile κ) (p : Pick) :
    (ux (p.row e.face) • P [e]) 0 = 1 := by
  have t := (h.shell (l:=[e]) (by simp)).along (p.ray e.face).tint
  rw [ux,t.d_eval,zero_add,h.zero_single,h.eval_pick,sub_zero]

private lemma slide_op (e : Tile κ) {x : Mark κ} {l} (pat : Pattern (e :: tiles (x :: l)))
    (he : (shape e.kind).src = .M)
    (w : Walk .M (x :: l) .M) (hp : x.pout.phased = false) :
    necklace (istep e :: x :: l) • P (e :: tiles (x :: l)) =
      (ux (Pick.ia.row e.face) * necklace (x.lit :: l)) • P (e :: tiles (x :: l)) := by
  let y := Pick.ia.row e.face
  have ye : y = turn (istep e).inRow :=
    Pick.turn_row (p := .a) (by rw [e.shape_face]; exact he) rfl
  have ue : upper (x.lit :: l) = turn (upper (x :: l)) :=
    x.turn_out (walk_cons.mp w).1.symm hp
  have hy : y.TintRay .M := by
    have z := (Pick.ia.ray e.face).tint
    rw [e.shape_face] at z
    exact (he ▸ z)
  have hu : (upper (x.lit :: l)).TintRay .M := by
    rw [ue]
    exact .mul (.scalar (Color.coeff_le_tintCoeff .M qi_mem_qRatI)) (upper_ray w)
  have bc : bra y (upper (x.lit :: l)) = bra (istep e).inRow (upper (x :: l)) := by
    rw [ye,ue,bra_turn_turn]
  have low : lower (istep e :: x :: l) = lower (x :: l) := lower_append
    (l:=[istep e]) (by simp)
  rw [necklace, thread_cons _ (by simp), ← bc, low,
      necklace,lower_lit,thread_lit, ← mul_assoc, ← mul_assoc (ux _),
      mul_smul, mul_smul (ux _ * _)]
  exact ((h.shell pat).op _).contract (lower_ray w) hy hu

private lemma slide_mark (b : κ) (hb : (shape b).src = .M) {x : Mark κ} {l}
    (pat : Pattern (tiles (x :: l))) (w : Walk .M (x :: l) .M)
    (hp : x.pout.phased = false) :
    trace P (istep b :: x.blue :: blue l) = trace P (x.blue.lit :: blue l) := by
  obtain ⟨e,rfl,d⟩ := Tile.fresh b (foot (tiles (x :: l)))
  have pt := pattern_cons.mpr ⟨d,pat⟩
  change trace P (blue (istep e :: x :: l)) = trace P (blue (x.lit :: l))
  rw [h.trace_eq (l := istep e :: x :: l) pt, h.trace_eq (l := x.lit :: l) pat,
      readout_eq _ (by simp), readout_eq _ (by simp)]
  have on : (ux (Pick.ia.row e.face)).On (foot [e]) := by
    simpa using ux_on (Pick.ia.cols e.face)
  have t := h.split_eval (x := [e]) pt on (necklace_on (x.lit :: l))
  change -( (necklace (istep e :: x :: l) • P (e :: tiles (x :: l))) 0) = _
  rw [h.slide_op e pt hb w hp]
  rw [h.ux_pick, one_mul] at t
  exact congrArg Neg.neg t

lemma slide {b : κ} (hb : (shape b).src = .M) {x : Move κ} {u}
    (w : Walk .M (x :: u) .M) (hp : x.pout.phased = false) :
    trace P (istep b :: x :: u) = trace P (x.lit :: u) := by
  obtain ⟨_ | ⟨m,l⟩,e,p,_⟩ := exists_fresh (x :: u) ∅
  · cases e
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact h.slide_mark b hb p (walk_blue.mp w) hp

lemma trace_rev (u) : trace P (rev u) = trace P u := by
  obtain ⟨l,rfl,p,_⟩ := exists_fresh u ∅
  rw [← blue_rev,h.trace_eq p,h.trace_eq]
  · exact h.read_rev p
  rw [tiles_rev]
  exact p.perm (List.reverse_perm _).symm

lemma trace_cyc (u v) : trace P (u ++ v) = trace P (v ++ u) := by
  obtain ⟨l,m,rfl,rfl,q⟩ := mark_pair u v
  rw [← blue_append, ← blue_append,h.trace_eq q,h.trace_eq q.rot]
  exact h.read_cyc q

lemma trace_one (m : Mark κ) :
    trace P [m.blue] = -((bra m.inRow m.outRow • P [m.edge]) 0) := by
  change trace P (blue [m]) = _
  rw [h.trace_eq (by simp [tiles])]
  change -(((bra m.inRow m.outRow * 1) • P [m.edge]) 0) = _
  rw [mul_one]

lemma trace_axis (b : κ) (p : Pick) : trace P [⟨b,p,p⟩] = 2 := by
  obtain ⟨e,rfl,_⟩ := Tile.fresh b ∅
  rw [← Move.blue_mk, h.trace_one, Move.inRow_mk, Move.outRow_mk,
      bra_self, two_mul, neg_smul, add_smul, Poly.neg_apply, Poly.add_apply,
      h.ux_pick]
  norm_num

lemma trace_i {b : κ} (hb : (shape b).src = .M) :
    trace P [istep b] = 0 := by
  obtain ⟨e,rfl,_⟩ := Tile.fresh b ∅
  unfold istep
  rw [← Move.blue_mk,h.trace_one,Move.inRow_mk,Move.outRow_mk,
      Pick.row_a,Pick.row_ia (by simpa), bra_self_turn]
  simp

lemma trace_i_back {b : κ} (hb : (shape b).src = .M) :
    trace P [rv (istep b), istep b] = 2 := by
  calc
    _ = trace P [istep b, rv (istep b)] := h.trace_cyc [_] [_]
    _ = trace P [⟨b,.ia,.ia⟩] := h.slide hb (by simp [istep,hb]) rfl
    _ = 2 := h.trace_axis ..

/-- Eliminate both i steps in a twisted backtrack. -/
lemma trace_twist {b i x : κ}
    (hb : shape b = ⟨.M,.M⟩) (hi : (shape i).src = .M)
    (hx : shape x = ⟨.M,.M⟩) :
    trace P [rv (fwd x), istep i, fwd b, rv (istep i)] =
      trace P [rv (fwd x), ⟨b,.ia,.ib⟩] := by
  calc
    _ = trace P [istep i, fwd b, rv (istep i), rv (fwd x)] :=
      h.trace_cyc [_] [_,_,_]
    _ = trace P [⟨b,.a,.ib⟩, rv (istep i), rv (fwd x)] :=
      h.slide hi (by simp [fwd,istep,hb,hi,hx]) rfl
    _ = trace P [fwd x, istep i, ⟨b,.ib,.a⟩] :=
      h.trace_rev [fwd x, istep i, ⟨b,.ib,.a⟩]
    _ = trace P [istep i, ⟨b,.ib,.a⟩, fwd x] := h.trace_cyc [_] [_,_]
    _ = trace P [⟨b,.ib,.ia⟩, fwd x] :=
      h.slide hi (by simp [fwd,hb,hx]) rfl
    _ = _ := h.trace_rev [rv (fwd x), ⟨b,.ia,.ib⟩]

lemma trace_two (x y : Mark κ) (d : Disjoint x.edge.supp y.edge.supp) :
    trace P [x.blue,y.blue] =
      -(((bra y.inRow x.outRow * bra x.inRow y.outRow) • P [x.edge,y.edge]) 0) := by
  change trace P (blue [x,y]) = _
  rw [h.trace_eq (by simp [tiles,d]),readout_eq _ (by simp)]
  rw [necklace,thread_cons _ (by simp)]
  have e : thread [y] = 1 := rfl
  rw [e,mul_one]
  rfl

lemma trace_three (x y z : Mark κ) (p : Pattern [x.edge,y.edge,z.edge]) :
    trace P [x.blue,y.blue,z.blue] =
      -(((bra z.inRow x.outRow *
        (bra x.inRow y.outRow * bra y.inRow z.outRow)) • P [x.edge,y.edge,z.edge]) 0) := by
  change trace P (blue [x,y,z]) = _
  rw [h.trace_eq (l:=[x,y,z]) p,readout_eq _ (by simp)]
  rw [necklace,thread_cons _ (by simp),thread_cons _ (by simp)]
  have e : thread [z] = 1 := rfl
  rw [e,mul_one]
  rfl

lemma trace_four (x y z w : Mark κ) (p : Pattern [x.edge,y.edge,z.edge,w.edge]) :
    trace P [x.blue,y.blue,z.blue,w.blue] =
      -(((bra w.inRow x.outRow *
        (bra x.inRow y.outRow * (bra y.inRow z.outRow * bra z.inRow w.outRow))) •
          P [x.edge,y.edge,z.edge,w.edge]) 0) := by
  change trace P (blue [x,y,z,w]) = _
  rw [h.trace_eq (l:=[x,y,z,w]) p,readout_eq _ (by simp)]
  rw [necklace,thread_cons _ (by simp),thread_cons _ (by simp),thread_cons _ (by simp)]
  have e : thread [w] = 1 := rfl
  rw [e,mul_one]
  rfl

/-- A label with phase added on output. -/
lemma val_lit {S : Token (Move κ)} (live : S.Live (trace P))
    {b : κ} (hb : (shape b).src = .M) (hi : S.i = istep b)
    {x : Move κ} (ho : tgt x = .M) (hp : x.pout.phased = false) :
    S.val (trace P) x.lit = qi * S.val (trace P) x := by
  apply live.val_eq
  intro w hw _
  have wa : Walk (src x) w .M := by
    have e : tgt x.lit = tgt x := by rcases x with ⟨_,_,_|_|_|_⟩ <;> rfl
    rw [e, ho] at hw
    exact hw
  have wb : Walk .M (x :: w) .M := walk_cons.mpr ⟨ho.symm,wa⟩
  rw [← h.slide hb wb hp, ← hi, mul_assoc, ← live.val_i,
      ← Token.eval_cons, ← Token.eval_cons,live.eval_re (a:=.M) (by simp [ho,wa])]

end Skeleton
end OAI.NumberTheory.BSD.RADCOM.Ori
