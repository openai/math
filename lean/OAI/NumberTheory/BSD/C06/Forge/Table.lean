module

public import OAI.NumberTheory.BSD.C06.Forge.Pairing
public import OAI.NumberTheory.BSD.C06.Orient.Trace
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.AG.FMat.Vec

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

open EP

variable {A : Scene} {i j k l : Color}

theorem pairing_def' (a b : A.Arr i j) (P) :
    pairing a b P = trace (a.comp b.rev) P := rfl

theorem Arr.turn_comp (a : A.Arr j .M) (b : A.Arr i j) :
    (a.comp b).turn = a.turn.comp b := rfl

theorem Arr.turn_fresh (a : A.Arr i .M) (avoid : Scope) :
    (a.fresh avoid).turn = a.turn.fresh avoid :=
  a.turn_rename _

@[simp] theorem Arr.op_turn (a : A.Arr i .M) : a.turn.op = a.op := rfl
@[simp] theorem Arr.turn_x (a : A.Arr i .M) : a.turn.x = a.x := rfl
@[simp] theorem Arr.turn_y (a : A.Arr i .M) : a.turn.y = Complex.I • a.y := rfl
@[simp] theorem Arr.turn_p (a : A.Arr i .M) : a.turn.p = a.p := rfl
@[simp] theorem Arr.turn_scope (a : A.Arr i .M) : a.turn.scope = a.scope := rfl

theorem opTrace_neg (a : Op) (p : Poly) : opTrace (-a) p = -opTrace a p := by
  rw [opTrace_apply,opTrace_apply,neg_smul, Poly.neg_apply,mul_neg]

theorem pairing_turn (a b : A.Arr i .M) (P) :
    pairing a.turn b P = -pairing a b.turn P := by
  rw [pairing_def,pairing_def,Arr.turn_scope, ← Arr.turn_fresh]
  have he (x y : MarkRow) : e (Complex.I • x) y = -e x (Complex.I • y) := by
    unfold e
    rw [crossW_smul_left_eq_right, show star Complex.I = -Complex.I by simp, neg_smul,
      crossW_neg_right,map_neg]
  simp only [rawPair, Arr.turn_x, Arr.turn_y, Arr.op_turn, Arr.turn_p,
    he, mul_neg,neg_mul, opTrace_neg]

theorem pairing_turn_turn (a b : A.Arr i .M) (P) :
    pairing a.turn b.turn P = pairing a b P := by
  rw [pairing_def,pairing_def,Arr.turn_scope, ← Arr.turn_fresh]
  have he (x y : MarkRow) : e (Complex.I • x) (Complex.I • y) = e x y := by
    rw [e,crossW_smul_left_eq_right,smul_smul, show star Complex.I * Complex.I = 1 by simp,
      one_smul]
    rfl
  simp [rawPair, he]

namespace Pair

@[simp] theorem rev_atA (x : A.Pair i j) : x.atA.rev = x.atA := rfl
@[simp] theorem rev_atB (x : A.Pair i j) : x.atB.rev = x.atB := rfl
@[simp] theorem rev_ids (x : A.Pair .E .M) : (x.ids i).rev = x.ids i := by cases i <;> rfl

end Pair

variable {P : A.Piece → Poly}

section rename
variable {s : Scope} {f : Axis → Axis} {L R : Poly}

theorem mapDomain_eq {x : MarkRow} (hx : x.support ⊆ s) (f : Axis → Axis) :
    x.mapDomain f = (graphW s f).vecMul x := by
  ext j
  rw [FMat.vecMul_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i hi => by simp [graphW, FMat.graph_apply, hx hi, Finsupp.single_apply]

private def Copies (s : Scope) (f : Axis → Axis) (L R : Poly) : Prop :=
  ∀ ⦃W : Width⦄, RealWidth W → R (pullW (graphW s f) W) = L W

private theorem Copies.byU (h : Copies s f L R) (hf : Renames s f)
    {x : MarkRow} (hx : RealRowIn s i x) :
    Copies s f (u x • L) (u (x.mapDomain f) • R) := by
  intro W hW
  rw [u_eq hx.1.sqRow, u_eq (rename_real hx hf).1.sqRow,
    sub_smul, sub_smul, one_smul, one_smul, Poly.sub_apply, Poly.sub_apply,
    shift_apply, shift_apply, mapDomain_eq hx.2, ← pullW_outer, ← pullW_add,
    h (hx.1.outer.add hW), h hW]

private theorem Copies.byE (h : Copies s f L R) (hf : Renames s f)
    {x y : MarkRow} (hx : RealRowIn s i x) (hy : RealRowIn s i y) :
    Copies s f (e x y • L) (e (x.mapDomain f) (y.mapDomain f) • R) := by
  have eq (x y : MarkRow) : e x y = u x + u y - u (x+y) := by
    rw [u_add, sub_sub_cancel]
  intro W hW
  rw [eq, eq, ← Finsupp.mapDomain_add]
  simp only [sub_smul, add_smul, Poly.sub_apply, Poly.add_apply]
  rw [h.byU hf hx hW, h.byU hf hy hW, h.byU hf (RealRowIn.add hx hy) hW]

private theorem Copies.byRun (h : Copies s f L R) (hf : Renames s f)
    (z : List Knot) (hz : ∀ x ∈ z, Knotted s x) :
    Copies s f (run z • L) (run (z.map (renameKnot f)) • R) := by
  induction z with
  | nil => simpa
  | cons x z ih =>
    simp only [List.forall_mem_cons] at hz
    obtain ⟨⟨_,hx,hy⟩,hz⟩ := hz
    rw [List.map_cons, run_cons, run_cons, mul_smul, mul_smul]
    exact (ih hz).byE hf hx hy

end rename

theorem Law.alpha (h : A.Law P) {a b : A.Arr i i} :
    Arr.Alpha a b → trace a P = trace b P := by
  rintro ⟨f,hf,rfl⟩
  have r : Copies a.scope f (P a.p) (P (A.rename a.p f)) := fun _ => h.rename hf
  have eq := (r.byRun hf a.knots a.knotted).byE hf a.xin a.yin RealWidth.zero
  rw [pullW_zero] at eq
  rw [trace_apply,trace_apply,opTrace_apply,opTrace_apply, mul_smul, mul_smul]
  exact congrArg _ eq.symm

theorem run_on {s : Scope} {z : List Knot} (hz : ∀ x ∈ z, Knotted s x) : (run z).On s := by
  induction z with
  | nil => exact .one
  | cons x z ih =>
    simp only [List.forall_mem_cons] at hz
    obtain ⟨⟨_,hx,hy⟩,hz⟩ := hz
    rw [run_cons]
    exact .mul (.e hx.2 hy.2) (ih hz)

theorem Arr.op_on (a : A.Arr i j) : a.op.On a.scope := run_on a.knotted

theorem Arr.trace_on (a : A.Arr i i) : (e a.x a.y * a.op).On a.scope :=
  .mul (.e a.xin.2 a.yin.2) a.op_on

theorem opTrace_add (a b : Op) (p : Poly) :
    opTrace (a+b) p = opTrace a p + opTrace b p := by
  simp only [opTrace_apply,add_smul, Poly.add_apply, mul_add]

/-- Resolve the two crossings by Plücker; then only split derivatives remain. -/
theorem Law.skein_raw (h : A.Law P) (a b : A.Arr i i) (d : Disjoint a.scope b.scope) :
    trace (a.raw b.rev d) P + trace (a.raw b d) P = 2 * trace a P * trace b P := by
  have r := plucker a.xin.1 a.yin.1 b.xin.1 b.yin.1
  rw [add_assoc, add_eq_zero_iff_neg_eq] at r
  have shuffle (x y z w : Op) : -(x*y)*z*w = -((x*z)*(y*w)) := by
    rw [neg_mul, neg_mul, mul_right_comm x y, mul_assoc]
  rw [trace_raw_rev, trace_raw, rawPair, ← opTrace_add, ← add_mul, ← add_mul, ← r, shuffle,
      opTrace_neg, opTrace_apply, ((h.split d).ops a.trace_on b.trace_on).zero,
      trace_apply, trace_apply, opTrace_apply, opTrace_apply]
  ring

theorem trace_repeat {p : A.Piece} {x : MarkRow} (hx : RealRowIn (A.scope p) i x) (P) :
    trace (Arr.bare p x x hx hx) P = (u x • P p) 0 := by
  change opTrace (e x x * 1) (P p) = _
  rw [mul_one, opTrace_apply, e_self, neg_mul, two_mul, neg_smul, add_smul,
      Poly.neg_apply, Poly.add_apply]
  ring

theorem Pair.Normalized.traceA {x : A.Pair i j} (nx : x.Normalized P) :
    trace x.atA P = 1 := by
  rw [Pair.atA, trace_repeat, u_eq x.a.sqRow, sub_smul, one_smul,
      Poly.sub_apply,shift_apply,add_zero, ← Axis.sq]
  have h₀ := nx 0 0
  have h₁ := nx 1 0
  simp only [one_smul,zero_smul,add_zero] at h₀ h₁
  rw [h₁,h₀,sub_zero]

theorem Pair.Normalized.traceB {x : A.Pair i j} (nx : x.Normalized P) :
    trace x.atB P = 1 := nx.rev.traceA

theorem Pair.Normalized.trace_ids {x : A.Pair .E .M} (nx : x.Normalized P) (i : Color) :
    trace (x.ids i) P = 1 := by
  cases i
  · exact nx.traceA
  · exact nx.traceB

namespace Law

variable (h : A.Law P)
include h

theorem trace_raw' (a : A.Arr i j) (b : A.Arr j i) (d : Disjoint a.scope b.scope) :
    trace (a.comp b) P = trace (a.raw b d) P :=
  h.alpha (a.comp_raw b d)

theorem trace_comm (a : A.Arr i j) (b : A.Arr j i) :
    trace (a.comp b) P = trace (b.comp a) P := by
  let e := b.alpha_fresh a.scope
  rw [h.alpha ((Arr.Alpha.refl a).comp_raw e (b.disjoint _).symm),
    h.alpha (e.comp_raw (Arr.Alpha.refl a) (b.disjoint _))]
  exact trace_raw_comm ..

theorem pairing_alpha {a a' b b' : A.Arr i j}
    (e : Arr.Alpha a a') (f : Arr.Alpha b b') :
    pairing a b P = pairing a' b' P :=
  h.alpha (e.comp f.rev)

theorem pairing_raw (a b : A.Arr i j) (d : Disjoint a.scope b.scope) :
    pairing a b P = rawPair P a b := by
  rw [pairing_def', h.trace_raw' a b.rev d, trace_raw_rev]

theorem pairing_comm (a b : A.Arr i j) : pairing a b P = pairing b a P := by
  rw [pairing_def', ← trace_rev, h.alpha (a.rev_comp b.rev), Arr.rev_rev, pairing_def']

theorem pairing_rev (a : A.Arr i j) (b : A.Arr j i) :
    pairing a.rev b P = pairing a b.rev P := by
  rw [h.pairing_comm, pairing_def', pairing_def', Arr.rev_rev, Arr.rev_rev]
  exact h.trace_comm ..

theorem pairing_comp (a : A.Arr j k) (b : A.Arr i j) (c : A.Arr i k) :
    pairing (a.comp b) c P = pairing b (a.rev.comp c) P := by
  rw [pairing_def', pairing_def', h.alpha (a.comp_assoc ..), h.trace_comm,
    h.alpha (b.comp_assoc ..),
    h.alpha ((Arr.Alpha.refl b).comp (a.rev.rev_comp c)), Arr.rev_rev]

theorem pairing_comp' (a : A.Arr j k) (b : A.Arr i j) (c : A.Arr i k) :
    pairing (a.comp b) c P = pairing a (c.comp b.rev) P := by
  rw [pairing_def', pairing_def', h.alpha (a.comp_assoc ..),
      h.alpha ((Arr.Alpha.refl a).comp (c.rev_comp b.rev)), Arr.rev_rev]

theorem skein (a b : A.Arr i i) :
    pairing a b P + pairing a b.rev P = 2 * trace a P * trace b P := by
  let e := b.alpha_fresh a.scope
  rw [pairing_def', pairing_def', Arr.rev_rev,
    h.alpha ((Arr.Alpha.refl a).comp_raw e.rev (b.disjoint _).symm),
    h.alpha ((Arr.Alpha.refl a).comp_raw e (b.disjoint _).symm), h.alpha e]
  exact h.skein_raw ..

theorem pairing_selfrev (a : A.Arr i i) {d : A.Arr i i} (e : d.rev = d) :
    pairing a d P = trace a P * trace d P := by
  have m := h.skein a d
  rw [e] at m
  linarith

theorem trace_comp_selfrev {d : A.Arr i i} (e : d.rev = d) (a : A.Arr i i) :
    trace (d.comp a) P = trace a P * trace d P := by
  rw [← h.pairing_selfrev a e, pairing_def', e, h.trace_comm]

theorem pairing_insert {d : A.Arr j j} (e : d.rev = d) (a b : A.Arr i j) :
    pairing (d.comp a) b P = pairing a b P * trace d P := by
  rw [pairing_def', pairing_def', h.alpha (d.comp_assoc ..), h.trace_comp_selfrev e]

theorem pairing_ids {x : A.Pair .E .M} (nx : x.Normalized P) (a : A.Arr i i) :
    pairing a (x.ids i) P = trace a P := by
  rw [h.pairing_selfrev a x.rev_ids, nx.trace_ids,mul_one]

/-- The paired trace table. One normalized pair between E and M suffices
to provide identity steps. Positivity and liveness are not needed yet. -/
def table (h : A.Law P) (x : A.Pair .E .M) (nx : x.Normalized P) : TraceActs Color where
  Arr := A.Arr
  one := x.ids
  comp := Arr.comp
  rev := Arr.rev
  ip a b := pairing a b P
  ip_comm := h.pairing_comm
  ip_rev_rev a b := by rw [h.pairing_rev, Arr.rev_rev]
  ip_rev := h.pairing_rev
  ip_comp := h.pairing_comp
  ip_rev_comp _ _ _ := h.pairing_alpha (Arr.rev_comp ..) (.refl _)
  ip_assoc _ _ _ _ := h.pairing_alpha (Arr.comp_assoc ..) (.refl _)
  ip_one_comp _ _ := by rw [h.pairing_insert x.rev_ids, nx.trace_ids,mul_one]
  ip_rev_one _ := by rw [x.rev_ids]
  ip_one_one _ := by rw [h.pairing_ids nx, nx.trace_ids]
  skein _ _ := by rw [h.skein, h.pairing_ids nx, h.pairing_ids nx]

section phase

variable {z : A.Pair j .M} (nz : z.Normalized P)
include nz

theorem phase_self : pairing z.phase z.phase P = 1 := by
  rw [Pair.phase, pairing_turn_turn, h.pairing_selfrev _ z.rev_atB, nz.traceB, one_mul]

theorem phase_trace : trace z.phase P = 0 := by
  have m := pairing_turn z.atB z.atB P
  rw [← Pair.phase, h.pairing_comm z.atB, h.pairing_selfrev _ z.rev_atB, nz.traceB] at m
  linarith

theorem phase_comp (a b : A.Arr i .M) :
    pairing (z.phase.comp a) b P = pairing a.turn b P := by
  rw [Pair.phase, ← Arr.turn_comp, pairing_turn, h.pairing_insert z.rev_atB,
    nz.traceB,mul_one, pairing_turn a]

theorem phase_comp' (a b : A.Arr .M i) :
    pairing (a.comp z.phase.rev) b P = pairing a.rev.turn.rev b P := by
  rw [h.pairing_rev]
  rw [← Arr.rev_rev b, ← h.pairing_rev,
    h.pairing_alpha (a.rev_comp z.phase.rev) (.refl _), Arr.rev_rev, h.phase_comp nz]
  simp

/-- Conjugation computes simultaneous rotation, hence the phase test on edges. -/
theorem phase_conj (a b : A.Arr .M .M) :
    pairing ((z.phase.comp a).comp z.phase.rev) b P =
      pairing a.turnBoth b P := by
  rw [h.pairing_alpha (z.phase.comp_assoc ..) (.refl _),
      h.phase_comp nz, pairing_turn, h.phase_comp' nz,
      Arr.turnBoth, pairing_turn]

/-- Independence of which normalized pair supplies the phase step. -/
theorem phase_pairing (a : A.Arr .M .M) :
    pairing z.phase a P = -trace a.turn P := by
  rw [Pair.phase, pairing_turn, h.pairing_comm,h.pairing_selfrev _ z.rev_atB,nz.traceB,mul_one]

theorem table_live (x : A.Pair .E .M) (nx : x.Normalized P)
    (X : A.Arr .E .M) (B : A.Arr .M .M)
    (hX : pairing X X P = 1)
    (hB : pairing B B P = 1)
    (hphase : pairing B.turnBoth B P < 1) :
    (h.table x nx).Live X B z.phase where
  ipX := hX
  ipB := hB
  ipI := h.phase_self nz
  pure := (h.pairing_ids nx z.phase).trans (h.phase_trace nz)
  live := (h.phase_conj nz B B).trans_lt hphase

end phase

end Law

end OAI.NumberTheory.BSD.C06.Scene
