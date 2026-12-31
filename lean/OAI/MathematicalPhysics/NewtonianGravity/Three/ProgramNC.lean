module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.PiRuns

/-!
# NC operations for digital programs

* Construct and manipulate the description of a pulse (addresses and finite truth table).
* NC steps: for a program with `Index`able pulses, we can compute the dynamics and commands
  in NC. This gives the sufficient access to the resulting Mealy machine (`Mealy.Easy`).
* Segment operations.
* NC bookkeeping for structures in the digital interface.

We add `nc` rules here for the pulse operations. Higher-level operations like Mealy
steps use `Access` (NC access to a function). This predicate is in principle usable
directly in the tactic; also see `Access.eval` for convenient evaluation in the identity
context and `Access.lift` for movement to new contexts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter

variable {ι κ A X Y : Type} {K d : ℕ} {C : Ctx ι} {D : Ctx κ} {p : κ → ι} {m : Mode}

namespace Mask

namespace Access
variable [Encode X] [Encode Y] {f : ι → X → Y}

theorem lift (h : Access C f) (e : Ext C D p) : Access D (fun i => f (p i)) :=
  fun _ _ _ e' _ hx => h (e.trans e') hx

/-- Evaluate in the identity extension (even at arguments computed in rate mode). -/
theorem eval (h : Access C f) {x} (hx : Runs m C x) :
    Runs m C (fun i => f i (x i)) :=
  hx.supply (h (Ext.more hx.small) (.extra))

end Access

namespace Mealy.Easy
variable [Encode A] {M : ι → Mealy K A}

theorem lift (h : Mealy.Easy C M) (e : Ext C D p) :
    Mealy.Easy D (fun i => M (p i)) where
  width := h.width.lift e
  small := e.poly h.small
  len := h.len.lift e
  short := e.polylog h.short
  fwd := h.fwd.lift e
  bwd := h.bwd.lift e
  emit := h.emit.lift e
  dep j := (h.dep j).lift e

theorem inc (h : Mealy.Easy C M) : Access C (fun i => (M i).inc) := by
  unfold Mealy.inc
  nc [h.len]

theorem dec (h : Mealy.Easy C M) : Access C (fun i => (M i).dec) := by
  unfold Mealy.dec
  nc [h.len]

theorem step (h : Mealy.Easy C M) : Access C (fun i => (M i).step) := by
  unfold Mealy.step
  nc [h.inc, h.fwd]

theorem back (h : Mealy.Easy C M) : Access C (fun i => (M i).back) := by
  unfold Mealy.back
  nc [h.dec, h.bwd]

end Mealy.Easy

namespace Recurrent.Easy
variable [Encode A] {R : ι → Recurrent A}

theorem lift (h : Recurrent.Easy C R) (e : Ext C D p) :
    Recurrent.Easy D (fun i => R (p i)) where
  fwd := h.fwd.lift e
  bwd := h.bwd.lift e
  emit := h.emit.lift e
  sample := h.sample.lift e

theorem toMealy (h : Recurrent.Easy C R) (K : ℕ)
    {w} (hw : Runs .nc C w) (sw : C.Poly w) :
    Mealy.Easy C (fun i => (R i).toMealy K (w i)) := by
  refine ⟨hw, sw, .const 1, IsPoly.const (1 : ℕ).size, ?_, ?_, ?_, ?_⟩
  · change Access C (fun i (s : State) => (R i).fwd s.2)
    nc [h.fwd]
  · change Access C (fun i (s : State) => (R i).bwd s.2)
    nc [h.bwd]
  · change Access C (fun i (s : State) => (R i).emit s.2)
    nc [h.emit]
  · intro j _ _ _ _ _ _
    exact Runs.const _

end Recurrent.Easy

/-! ## Pulses -/

private theorem runs_ofFn_iff {f : ι → Fin d → ℕ} :
    Runs m C (fun i => List.ofFn (f i)) ↔ Runs m C f := by
  refine ⟨fun hf => Runs.pi fun j => ?_, fun hf => Runs.ofFn_fixed hf.eval⟩
  simpa only [List.getElem_ofFn, Fin.eta] using
    hf.getElem_list (.const j.val) (hb := fun i => by rw [List.length_ofFn]; exact j.isLt)

namespace Pulse
variable [Finite A] {g : ι → Pulse d A} {x : ι → ℕ}

@[nc]
theorem runs_tuple (hg : Runs m C g) : Runs m C (fun i => (g i).tuple) :=
  hg

@[nc]
theorem runs_key (hg : Runs m C g) : Runs m C (fun i => (g i).key) :=
  (runs_tuple hg).snd

@[nc]
theorem runs_addr (hg : Runs m C g) : Runs m C (fun i => (g i).addr) :=
  runs_ofFn_iff.mp (runs_tuple hg).fst

theorem runs_of_key (ha : Runs m C (fun i => (g i).addr)) (hk : Runs m C (fun i => (g i).key)) :
    Runs m C g :=
  (runs_ofFn_iff.mpr ha).pair hk

/-- Arbitrary function on the finite truth table. -/
theorem runs_table [Encode Y] (hg : Runs m C g) (f : Table d A → Y) :
    Runs m C (fun i => f ((g i).gate, (g i).emit)) := by
  simpa only [key, Equiv.symm_apply_apply] using
    (runs_key hg).finite (fun k => f ((Finite.equivFin _).symm k))

@[nc]
theorem runs_gate (hg : Runs m C g) :
    Runs m C (fun i => ((g i).gate : Bits d → Bits d)) :=
  runs_table hg Prod.fst

@[nc]
theorem runs_gate_inv (hg : Runs m C g) :
    Runs m C (fun i => ((g i).gate.symm : Bits d → Bits d)) := by
  apply (runs_table hg (fun t => Function.invFun t.1)).congr
  refine Eventually.of_forall fun i => funext fun b => ?_
  apply (g i).gate.injective
  exact (Function.rightInverse_invFun (g i).gate.surjective b).trans
    ((g i).gate.apply_symm_apply b).symm

@[nc]
theorem runs_emit [Encode A] (hg : Runs m C g) :
    Runs m C (fun i => (g i).emit) :=
  runs_table hg Prod.snd

@[nc]
theorem runs_mk [Encode A] {addr : ι → Fin d → ℕ} {gate : ι → Equiv.Perm (Bits d)}
    {emit : ι → Bits d → A}
    (ha : Runs m C addr) (hg : Runs m C (fun i => (gate i : Bits d → Bits d)))
    (he : Runs m C emit) :
    Runs m C (fun i => Pulse.mk (addr i) (gate i) (emit i)) :=
  runs_of_key ha ((hg.pair he).finite (Finite.equivFin (Table d A)))

/-- Construct a pulse with truth table depending on a finite parameter. -/
theorem runs_mk_of_finite [Encode X] [Finite X]
    {addr : ι → Fin d → ℕ} (gate : X → Equiv.Perm (Bits d)) (emit : X → Bits d → A)
    (ha : ∀ j, Runs m C (fun i => addr i j)) {x} (hx : Runs m C x) :
    Runs m C (fun i => Pulse.mk (addr i) (gate (x i)) (emit (x i))) :=
  runs_of_key (Runs.pi ha) (hx.finite (fun a => Finite.equivFin (Table d A) (gate a, emit a)))

theorem runs_iff [Encode A] : Runs m C g ↔
    (∀ j, Runs m C (fun i => (g i).addr j)) ∧
    (∀ b j, Runs m C (fun i => (g i).gate b j)) ∧
    (∀ b, Runs m C (fun i => (g i).emit b)) := by
  constructor
  · intro hg
    exact ⟨(runs_addr hg).eval,
      fun b => ((runs_gate hg).eval b).eval,
      (runs_emit hg).eval⟩
  · rintro ⟨ha, hg, he⟩
    exact runs_mk (Runs.pi ha) (Runs.pi (fun b => Runs.pi (hg b))) (Runs.pi he)

@[nc]
theorem runs_skip [Encode A] (d : ℕ) {a : ι → A} (ha : Runs m C a) :
    Runs m C (fun i => skip d (a i)) :=
  ha.finite (skip d)

@[nc]
theorem runs_read (hg : Runs m C g) (hx : Runs m C x) :
    Runs m C (fun i => (g i).read (x i)) :=
  Runs.pi (fun j => hx.testBit ((runs_addr hg).eval j))

@[nc]
theorem runs_cmd [Encode A] (hg : Runs m C g) (hx : Runs m C x) :
    Runs m C (fun i => (g i).cmd (x i)) := by
  unfold cmd
  exact Runs.app (runs_emit hg) (runs_read hg hx)

@[nc]
theorem runs_bound (hg : Runs m C g) : Runs m C (fun i => (g i).bound) := by
  unfold bound
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact Runs.const _
  | @insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact ((runs_addr hg).eval j).succ.maxNat ih

@[nc]
theorem runs_mem_dep (hg : Runs m C g) (hx : Runs m C x)
    {j : ι → Fin K} (hj : Runs m C j) :
    Runs m C (fun i => j i ∈ (g i).dep K (x i)) := by
  simp only [dep, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Runs.finite_exists fun k => (Runs.div ((runs_addr hg).eval k) hx).eq hj.finVal

variable {b : ι → Bits d}

@[nc]
theorem runs_writeBits (hg : Runs m C g) (hx : Runs m C x) (hb : Runs m C b)
    {j} (hj : Runs m C j) :
    Runs m C (fun i => (g i).writeBits (x i) (b i) (j i)) := by
  unfold writeBits
  apply Runs.ite
  · exact Runs.finite_exists fun k => ((runs_addr hg).eval k).eq hj
  · apply Runs.decide
    exact Runs.finite_exists fun k =>
      (((runs_addr hg).eval k).eq hj).and ((hb.eval k).eq (.const true))
  · exact hx.testBit hj

@[nc]
theorem runs_write (hg : Runs m C g) (bg : C.Poly (fun i => (g i).bound))
    (hx : Runs m C x) (hb : Runs m C b) :
    Runs m C (fun i => (g i).write (x i) (b i)) := by
  unfold write
  nc [hx.polySize]

@[nc]
theorem runs_fwd (hg : Runs m C g) (bg : C.Poly (fun i => (g i).bound))
    (hx : Runs m C x) : Runs m C (fun i => (g i).fwd (x i)) := by
  unfold fwd
  exact runs_write hg bg hx (Runs.app (runs_gate hg) (runs_read hg hx))

@[nc]
theorem runs_bwd (hg : Runs m C g) (bg : C.Poly (fun i => (g i).bound))
    (hx : Runs m C x) : Runs m C (fun i => (g i).bwd (x i)) := by
  unfold bwd
  exact runs_write hg bg hx (Runs.app (runs_gate_inv hg) (runs_read hg hx))

end Pulse

namespace Program.Easy
variable [Finite A] {P : ι → Program d A}

theorem lift (h : Program.Easy C P) (e : Ext C D p) :
    Program.Easy D (fun i => P (p i)) where
  index := ⟨h.index.length.lift e, fun e' _ hx => h.index.query (e.trans e') hx⟩
  short := e.polylog h.short

theorem len (h : Program.Easy C P) : Runs .nc C (fun i => (P i).len) :=
  h.index.length

theorem pulse (h : Program.Easy C P) (blank : A) :
    Access C (fun i => (P i).pulse blank) := by
  intro _ _ _ e _ hx
  unfold Program.pulse
  exact (h.index.query e hx).getD (.const _)

omit [Finite A] in
private theorem bound_pulse {Q : Program d A} {cap} (ok : Q.OK cap) (blank : A) (j : ℕ) :
    (Q.pulse blank j).bound ≤ max cap d := by
  rcases lt_or_ge j Q.len with hj | hj
  · exact (ok.pulse blank hj).bound.trans (le_max_left ..)
  · rw [Program.pulse, List.getElem?_eq_none hj]
    exact (Pulse.ok_skip (le_max_right cap d) blank).bound

omit [Finite A] in
theorem poly_bound {cap} (ok : ∀ᶠ i in C.l, (P i).OK (cap i)) (small : C.Poly cap)
    (blank : A) (j : ι → ℕ) :
    C.Poly (fun i => ((P i).pulse blank (j i)).bound) :=
  (small.max (IsPoly.const d)).mono (ok.mono fun i hi => bound_pulse hi blank (j i))

theorem toMealy [Encode A] (h : Program.Easy C P) (blank : A)
    {w} (hw : Runs .nc C w) (sw : C.Poly w)
    (ok : ∀ᶠ i in C.l, (P i).OK (K * w i)) :
    Mealy.Easy C (fun i => (P i).toMealy K (w i) blank) := by
  have hb {κ : Type} {D : Ctx κ} {p} (e : Ext C D p) :=
    poly_bound (e.tendsto.eventually ok) (e.poly ((IsPoly.const K).mul sw)) blank
  refine ⟨hw, sw, h.len, h.short, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ e s hs
    exact Pulse.runs_fwd (h.pulse blank e hs.fst) (hb e _) hs.snd
  · intro _ _ _ e s hs
    exact Pulse.runs_bwd (h.pulse blank e hs.fst) (hb e _) hs.snd
  · intro _ _ _ e s hs
    exact Pulse.runs_cmd (h.pulse blank e hs.fst) hs.snd
  · intro j _ _ _ e _ hx
    exact Pulse.runs_mem_dep (h.pulse blank e hx) (hw.lift e) (.const j)

end Program.Easy

/-! ## Segment operations -/

@[nc]
theorem runs_seg {w j} (hw : Runs m C w) (hj : Runs m C j)
    {h : ∀ i, j i < K * w i} : Runs m C (fun i => seg (h i)) := by
  unfold seg
  exact (Runs.div hj hw).finMk

private theorem retain_eq_bits (w : ℕ) (s : Finset (Fin K)) (x : ℕ) :
    retain w s x = bits x.size (fun j =>
      if j < K * w ∧ ∃ k ∈ s, j / w = k.val then x.testBit j else false) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bits]
  by_cases hj : j < K * w
  · rw [testBit_retain hj]
    have h : (j < K * w ∧ ∃ k ∈ s, j / w = k.val) ↔ seg hj ∈ s :=
      ⟨fun ⟨_, k, hk, he⟩ => (show seg hj = k from Fin.ext he) ▸ hk,
        fun h => ⟨hj, seg hj, h, rfl⟩⟩
    simp only [h]
    by_cases h' : j < x.size
    · rw [ite_eq_left h']
    · rw [ite_eq_right h', testBit_of_size_le (le_of_not_gt h'), ite_self]
  · rw [testBit_of_size_le ((size_retain ..).trans (le_of_not_gt hj))]
    simp only [hj, false_and, ↓reduceIte, ite_self]

/-- Keep selected segments. Width need not be polynomial itself (we cut off at the number
of input bits). -/
@[nc]
theorem runs_retain {w x} (hw : Runs m C w) {s : ι → Finset (Fin K)}
    (hs : ∀ j, Runs m C (fun i => j ∈ s i)) (hx : Runs m C x) :
    Runs m C (fun i => retain (w i) (s i) (x i)) := by
  simp only [retain_eq_bits]
  apply Runs.bits hx.size hx.polySize
  intro _ _ _ e j hj _
  apply Runs.ite
  · apply Runs.and
    · nc
    · exact Runs.finite_exists fun k =>
        ((hs k).lift e).and ((Runs.div hj.up (hw.lift e)).eq (.const k.val))
  · nc
  · exact Runs.const _

end Mask

namespace Knobs

@[nc]
theorem runs_segWidth (k : Knobs) {n} (hn : Runs m C n) :
    Runs m C (fun i => k.segWidth (n i)) := by
  unfold segWidth lo
  nc

theorem segWidth_le (k : Knobs) (n) : k.segWidth n ≤ n := by
  rw [segWidth, Nat.ceil_le]
  have h : (1 : ℝ) ≤ k.segments := by
    exact_mod_cast (show 0 < k.segments by positivity)
  exact (div_le_self (by positivity) h).trans (mul_le_of_le_one_left n.cast_nonneg (k.lo_le_one _))

@[nc]
theorem poly_segWidth (k : Knobs) {l : Filter ι} {n x} (hx : IsPoly l n x) :
    IsPoly l n (fun i => k.segWidth (x i)) :=
  hx.mono (Eventually.of_forall (fun _ => segWidth_le ..))

end Knobs

namespace Mask

/-! ## Bookkeeping for the digital interface -/

variable {k : Knobs} {blank hatch : A} {R : ι → Recurrent A} {c : ι → Controller A}

theorem Journal.Easy.lift {j} (h : Journal.Easy C j) (e : Ext C D p) :
    Journal.Easy D (fun i => j (p i)) where
  len := h.len.lift e
  first := h.first.lift e
  last := h.last.lift e
  snap := h.snap.lift e

theorem Bridge.Easy.lift {b} (h : Bridge.Easy C b) (e : Ext C D p) :
    Bridge.Easy D (fun i => b (p i)) where
  len := h.len.lift e
  snap := h.snap.lift e
  flip := h.flip.lift e
  across := h.across.lift e
  charge := h.charge.lift e

theorem Controller.Easy.lift [Finite A] (h : Controller.Easy C c) (e : Ext C D p) :
    Controller.Easy D (fun i => c (p i)) where
  prog := h.prog.lift e
  journal := h.journal.lift e

theorem Input.lift [Encode A] (h : Input C k hatch R) (e : Ext C D p) :
    Input D k hatch (fun i => R (p i)) where
  tends := h.tends.comp e.tendsto |>.congr e.n
  easy := h.easy.lift e
  ok := (e.tendsto.eventually h.ok).mono (fun i hi => e.n i ▸ hi)
  reset := e.tendsto.eventually h.reset

theorem Output.lift [Finite A] (h : Output C k blank hatch c) (e : Ext C D p) :
    Output D k blank hatch (fun i => c (p i)) where
  easy := h.easy.lift e
  ok := (e.tendsto.eventually h.ok).mono (fun i hi => e.n i ▸ hi)

theorem Output.machine [Finite A] [Encode A] (h : Output C k blank hatch c) :
    Mealy.Easy C (fun i => (c i).machine k (C.n i) blank) :=
  h.easy.prog.toMealy blank (k.runs_segWidth .n) (k.poly_segWidth .self)
    (h.ok.mono fun _ hi => hi.prog)

end Mask

end OAI.MathematicalPhysics.NewtonianGravity.Three

end

/-!
## Context extension for machine calls

For easy machines `callCtx` allows arbitrary valid states and makes the state available
for computation. It extends the base and it is extended by any other extension making
a valid state available.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC Filter

variable {ι κ A : Type} {K : ℕ} {C : Ctx ι} {D : Ctx κ} {B : ι → Mealy K A}
  {p : κ → ι}

private theorem SmallState.runs (h : SmallState C B) :
    Runs .nc (callCtx C B) (fun z => (C.inp z.1, z.2)) := by
  have hi := Runs.inp (C := callCtx C B) (m := .nc)
  rw [h.inp] at hi
  exact hi

/-- First projection. -/
theorem callCtx_ext (C : Ctx ι) (B : ι → Mealy K A) :
    Ext C (callCtx C B) Prod.fst := by
  refine ⟨fun _ => rfl, calls_fst, ?_⟩
  by_cases h : SmallState C B
  · exact h.runs.fst
  · exact Runs.inp.congr (.of_forall (congrFun (show (callCtx C B).inp = _ from ite_eq_right h)))

theorem SmallState.runs_state (h : SmallState C B) : Runs .nc (callCtx C B) Prod.snd :=
  h.runs.snd

/-- Build a call from a computed state. -/
theorem mkCall_ext (e : Ext C D p) {s} (hs : Runs .nc D s)
    (h : ∀ᶠ i in D.l, (B (p i)).Valid (s i)) :
    Ext (callCtx C B) D (fun i => (p i, s i)) := by
  refine ⟨e.n, tendsto_calls.mpr ⟨e.tendsto, h⟩, ?_⟩
  by_cases hz : SmallState C B
  · rw [hz.inp]
    exact (e.inp.pair hs).encode
  · rw [show (callCtx C B).inp = _ from ite_eq_right hz]
    exact e.inp

namespace Mealy.Easy
variable [Encode A]

theorem smallState (h : Mealy.Easy C B) : SmallState C B := by
  have hb := (IsPoly.const 2).mul (h.len.polySize.max ((IsPoly.const K).mul h.small))
  refine (hb.pull calls_fst).mono ?_
  filter_upwards [calls_valid] with z hz
  exact (size_weave z.2.1 z.2.2).trans (Nat.mul_le_mul_left 2
    (max_le_max (Nat.size_le_size hz.1.le) hz.2))

theorem runs_state (h : Mealy.Easy C B) : Runs .nc (callCtx C B) Prod.snd :=
  h.smallState.runs_state

end Mealy.Easy
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
