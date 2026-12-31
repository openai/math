module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsR.LongSum
import OAI.MathematicalPhysics.NewtonianGravity.NC.Universal
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

open Filter NC Firmware

variable {d k : ℕ} {A : Alphabet d} {g : Whole A k}
variable {α : Type} {m : Mode} {C : Ctx α}

/-! ## Encoding -/

local instance : Encode (Node g) := .finite
local instance : Encode (Edge g) := .finite

namespace Stack

private def table (S : Stack d k) := List.ofFn (S.get ∘ (Finite.equivFin _).symm)

private theorem table_get (S : Stack d k) (x) :
    S.table[((Finite.equivFin _) x).val]? = some (S.get x) := by
  rw [table, List.getElem?_ofFn, dite_eq_left (Fin.isLt _)]
  simp

private theorem table_injective : Function.Injective (table (d := d) (k := k)) := by
  intro S T e
  refine Stack.ext fun x => Option.some.inj ?_
  rw [← table_get, ← table_get, e]

end Stack

open Stack in
local instance : Encode (Stack d k) := .via table table_injective

namespace Stack

private theorem bound (d k : ℕ) :
    ∃ K : ℕ, ∀ S : Stack d k, (code S).size ≤ K * (S.size + 1) := by
  obtain ⟨W, hW⟩ := (Set.finite_range (fun a : Glyph k => (code a).size)).bddAbove
  let n := Nat.card (Axis d)
  let b := 2 * (W + 1)
  refine ⟨2 * n * b, fun S => ?_⟩
  have hw : ∀ l ∈ S.table, (code l).size ≤ b * S.size := by
    intro l hl
    apply (size_code_list_le (fun a _ => hW ⟨a, rfl⟩)).trans
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    rw [Nat.mul_comm _ (W + 1), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (S.length_le _)
  apply (size_code_list_le hw).trans
  rw [table, List.length_ofFn, ← Nat.mul_assoc, Nat.mul_assoc (2 * n)]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (by unfold b; omega) _

variable {S : α → Stack d k}

private theorem read (h : Runs m C S) (x) : Runs m C (fun a => (S a).get x) :=
  let ht : Runs m C (fun a => (S a).table) := h
  (ht.getElem?_list (.const _)).of_some (Eventually.of_forall fun _ => table_get _ x)

private theorem make (h : ∀ x, Runs m C (fun a => (S a).get x)) : Runs m C S :=
  show Runs m C (fun a => (S a).table) from Runs.ofFn_fixed (fun _ => h _)

private theorem runs_push (h : Runs m C S) (x u) : Runs m C (fun a => (S a).push x u) := by
  apply make
  intro y
  by_cases e : y = x
  · simp only [e, get_push_self]
    exact (Runs.const u).cons (read h x)
  · simp only [get_push_other _ _ _ e]
    exact read h y

private theorem runs_pop (h : Runs m C S) (x) : Runs m C (fun a => (S a).pop x) := by
  apply make
  intro y
  by_cases e : y = x
  · simp only [pop, e, Function.update_self]
    exact (read h x).tail
  · simp only [pop, Function.update_of_ne e]
    exact read h y

private theorem runs_single {l : α → List (Glyph k)} {x : α → Axis d}
    (hx : Runs m C x) (hl : Runs m C l) :
    Runs m C (fun a => single (x a) (l a)) :=
  make (fun y => ((Runs.const y).eq hx).ite hl (.const []))

end Stack

/-! ## Local snapshot dynamics -/

private theorem size_snap [Space d] (g : Whole A k) :
    ∃ K, ∀ (s : Step A) i, (code (Replay.snap g s i)).size ≤ K * (s.w + 1) := by
  obtain ⟨p, hp⟩ := (Set.finite_range (fun x : Node g => (code x).size)).bddAbove
  obtain ⟨q, hq⟩ := Stack.bound d k
  refine ⟨2 * max p (q * 3), fun s i => (size_code_pair _ _).trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply max_le
  · exact (hp ⟨_, rfl⟩).trans ((le_max_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · apply (hq _).trans
    rw [Replay.snap_size]
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right ..))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left q (by unfold Dig.len; omega)

section

variable {S : α → Stack d k} {c : α → ℕ} {x : α → Snapshot g}

private theorem runs_lit (hc : Runs m C c) (hs : Runs m C S)
    (p : Mark d k) : Runs m C (fun a => p.Lit (c a) (S a)) := by
  cases p with
  | blank => exact .const _
  | expose => exact hc.eq (.const _)
  | tape x _ => exact (Stack.read hs x).head?.eq (.const _)

private theorem runs_select (hc : Runs m C c) (hx : Runs m C x) :
    Runs m C (fun a => select (c a) (x a)) := by
  have h (e : Edge g) : Runs m C (fun a => Enabled (c a) (x a) e) :=
    (hx.fst.eq (.const _)).and (runs_lit hc hx.snd _)
  apply Runs.finite_of_eq
  intro e
  simp only [select_iff]
  exact (h e).or (((Runs.finite_exists h).not).and (.const _))

private theorem runs_peel (p : Mark d k) (h : Runs m C S) :
    Runs m C (fun a => p.peel (S a)) := by
  cases p with
  | tape => exact Stack.runs_pop h _
  | _ => exact h

private theorem runs_cover (p : Mark d k) (h : Runs m C S) :
    Runs m C (fun a => p.cover (S a)) := by
  cases p with
  | tape => exact Stack.runs_push h _ _
  | _ => exact h

private theorem runs_update (hc : Runs m C c) (hx : Runs m C x) :
    Runs m C (fun a => update (c a) (x a)) :=
  (runs_select hc hx).finite_bind (g := fun a e => (e.dst, e.lab.next (x a).2))
    (fun _ => (Runs.const _).pair (runs_cover _ (runs_peel _ hx.snd)))

end

/-! ## Digit centers -/

private def term (u : List (Glyph k)) (i : ℕ) : ℝ :=
  (u[i]?.elim 0 digit : ℕ) * (D k (i + 1))⁻¹

private theorem expansion (u : List (Glyph k)) :
    center u = ∑ i ∈ Finset.range u.length, term u i := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [center, add_comm, div_eq_mul_inv, add_mul, ih, Finset.sum_mul,
      List.length_cons, Finset.sum_range_succ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => ?_)) rfl
    rw [term, term, List.getElem?_cons_succ, mul_assoc, D_add k (i + 1), mul_inv]

private theorem runs_center {u : α → List (Glyph k)} (h : Runs m C u) :
    RunsR m C (fun a => center (u a)) := by
  simp only [expansion]
  apply RunsR.sum_range h.length h.polyLength
  intro _ _ _ e _ hi hb
  have hip := ((h.lift e).polyLength).mono hb
  exact RunsR.mul (.natCast (((h.lift e).getElem?_list hi.up).finite (·.elim 0 digit)))
    (runs_pow_half ((Runs.const _).mul hi.up.succ) ((IsPoly.const _).mul hip))

private theorem runs_frame {S : α → Stack d k} (h : Runs m C S) :
    RunsLift m C (fun a => (S a).frame) := by
  have offset : RunsR m C (fun a => (S a).offset) :=
    .pi (fun x => (runs_center (Stack.read h x)).ofReal)
  unfold Stack.frame
  refine (RunsLift.translate offset).mul (runs_diag (fun i => ?_) (fun i => ?_))
  · exact ((Runs.const _).mul (Stack.read h (.inl i)).length).intNatCast.intNeg
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact (IsPoly.const _).mul (Stack.read h (.inl i)).polyLength

/-! ## Head/port computations -/

private theorem runs_aspect (k : ℕ) {w : α → ℕ} (h : Runs m C w) :
    Runs m C (fun a => aspect k (w a)) := by
  unfold aspect Dig.len
  nc

variable [Space d]

section
variable {i : α → Fin d} {w : α → ℕ} {u : ∀ a, Fin (w a) → Ink k}

private theorem runs_tape (hi : Runs m C i) (h : Runs m C (fun a => Dig.word (u a))) :
    Runs m C (fun a => tape (i a) (u a)) :=
  (hi.eq (.const _)).ite h h.reverse

private theorem runs_packed (hi : Runs m C i) (h : Runs m C (fun a => Dig.word (u a))) :
    RunsR m C (fun a => packed (i a) (u a)) := by
  apply RunsR.pi
  intro j
  simp only [packed, Pi.single_apply]
  exact .ite ((Runs.const j).eq hi) (runs_center (runs_tape hi h)) .zero

private theorem runs_marker (k : ℕ) (hi : Runs m C i) :
    RunsR m C (fun a => marker k (i a)) :=
  .switch (x := fun _ => marker k) (fun _ => .pi (fun _ => (marker_bits ..).isDyad.nc.runsR)) hi

private theorem runs_store (hi : Runs m C i) (h : Runs m C (fun a => Dig.word (u a))) :
    Runs m C (fun a => store (i a) (u a)) :=
  Stack.runs_single hi.inl (runs_tape hi h)
end

section

variable {b : α → Boot} {c : α → Clock} {p : α → Gateway A} {x : α → ℕ}

private theorem runs_dock (hp : Runs m C p) :
    Runs m C (fun a => dock A (p a).label) :=
  (Gateway.runs_label hp).finite _

private theorem runs_mainCenter (k : ℕ) (hb : Runs m C b) (hc : Runs m C c)
    (hx : Runs m C x) (hw : C.Poly (fun a => (b a).width)) :
    RunsR m C (fun a => (mainCenter k (b a) (c a) (x a) : Fin d → ℝ)) :=
  .ite ((Runs.const 0).lt (Boot.runs_width hb))
    (runs_packed (.const _) (runs_head k hb hc hx hw)) .zero

omit [Space d] in
private theorem runs_portCells (k : ℕ) (hb : Runs m C b) (hc : Runs m C c)
    (hp : Runs m C p) (hx : Runs m C x) (hw : C.Poly (fun a => (b a).width)) :
    Runs m C (fun a => Dig.word (portCells k (b a) (c a) (p a) (x a))) :=
  runs_stage k hb hc (runs_gateway (runs_aspect k (Boot.runs_width hb)) hp) hx hw

private theorem runs_portPad (k : ℕ) (hb : Runs m C b) (hc : Runs m C c)
    (hp : Runs m C p) (hx : Runs m C x) (hw : C.Poly (fun a => (b a).width)) :
    RunsR m C (fun a => portPad k (b a) (c a) (p a) (x a)) :=
  let hi := runs_dock hp
  .ite ((Runs.const 0).lt (Boot.runs_width hb))
    ((runs_packed hi (runs_portCells k hb hc hp hx hw)).sub (runs_marker k hi)) .zero

private theorem runs_quay_stack (k : ℕ) (hb : Runs m C b) (hc : Runs m C c)
    (hp : Runs m C p) (hx : Runs m C x) (hw : C.Poly (fun a => (b a).width)) :
    Runs m C (fun a => (quay k (b a) (c a) (p a) (x a)).stack) :=
  runs_store (runs_dock hp) (runs_portCells k hb hc hp (Gateway.runs_erase hp hx) hw)

private theorem runs_sail {n : α → ℕ} (hn : Runs m C n) (hp : Runs m C p)
    (hx : Runs m C x) (hm : C.Poly (fun a => (p a).mag)) (hs : C.Poly (fun a => (p a).slide)) :
    RunsLift m C (fun a => sail (n a) (p a) (x a)) := by
  unfold sail
  refine runs_place (Gateway.runs_shift hp hx hs) (fun i => ?_) (fun i => ?_)
  · have h := Gateway.runs_mag hp
    exact ((Runs.const i).eq (runs_dock hp)).ite (h.sub hn) h
  · apply hm.mono
    apply Eventually.of_forall
    intro a
    rw [splitAt]
    split
    · exact Nat.sub_le ..
    · exact le_rfl

private theorem runs_quay_pose (k : ℕ) (c : α → Clock) (hb : Runs m C b)
    (hp : Runs m C p) (hx : Runs m C x) (hw : C.Poly (fun a => (b a).width)) :
    RunsLift m C (fun a => (quay k (b a) (c a) (p a) (x a)).pose) := by
  have h := Boot.runs_width hb
  have h2 := h.pow (.const 2) (IsPoly.const _)
  have hc : Runs m C (fun a => clip (b a).width (p a)) :=
    Gateway.runs_mk (Gateway.runs_label hp)
      ((Gateway.runs_mag hp).minNat h2) ((Gateway.runs_slide hp).minNat h2)
  exact runs_sail (runs_aspect k h) hc hx
    ((hw.pow 2).mono (Eventually.of_forall (fun _ => min_le_right ..)))
    ((hw.pow 2).mono (Eventually.of_forall (fun _ => min_le_right ..)))

end

/-! ## Initial state -/

-- Which input do we start at? For an arrival also record the data
-- to rebuild a gateway given the input.
private def entry : Op A → End A × ℕ × ℕ
  | .inl _ => (.inl (), 0, 0)
  | .inr p => ((bif A.out p.label then .inl () else .inr p.label), p.mag, p.slide)

private def portOf (s : Step A) (l : A.Label) : Gateway A :=
  ⟨l, (entry s.op).2.1, (entry s.op).2.2⟩

private def initial (k : ℕ) (s : Step A) : End A → State d k
  | .inl _ => cabin k s.boot s.clock s.mem 1
  | .inr l => quay k s.boot s.clock (portOf s l) s.mem

private theorem source (k : ℕ) (s : Step A) :
    src k s = ((entry s.op).1, initial k s (entry s.op).1) := by
  rcases s with ⟨b, c, _ | p, m, wit⟩
  · rfl
  · dsimp only [src, entry]
    cases A.out p.label <;> rfl

variable {s : α → Step A}

omit [Space d] in
private theorem runs_flag {p : α → Gateway A} {x : α → ℕ}
    (hp : Runs m C p) (hx : Runs m C x) :
    Runs m C (fun a => flag (p a) (x a)) :=
  ((Alphabet.runs_slide (Gateway.runs_label hp)).isSome.eq (.const true)).ite
    (hx.testBit (.const 1)) (.const false)

omit [Space d] in
private theorem runs_cue (h : Runs m C s) : Runs m C (fun a => cue (s a)) := by
  apply (Step.runs_op h).sum_cases
  · intro _ _ _ e _ _ he
    exact ((Step.runs_wit h).lift e).congr (he.mono (fun _ ha => by rw [cue, ha]; rfl))
  · intro _ _ _ e _ hp he
    exact (runs_flag hp ((Step.runs_mem h).lift e)).bool_toNat.congr
      (he.mono (fun _ ha => by rw [cue, ha]; rfl))

omit [Space d] in
private theorem runs_entry (h : Runs m C s) : Runs m C (fun a => entry (s a).op) := by
  apply (Step.runs_op h).sum_cases
  · intro _ _ _ _ _ _ he
    exact (Runs.const _).congr (he.mono (fun _ ha => by rw [ha, entry]))
  · intro _ _ _ _ _ hp he
    have hl := Gateway.runs_label hp
    exact (((Alphabet.runs_out hl).cond (.const (.inl ())) hl.inr).pair
      ((Gateway.runs_mag hp).pair (Gateway.runs_slide hp))).congr
        (he.mono (fun _ ha => by rw [ha, entry]))

omit [Space d] in
private theorem runs_portOf (h : Runs m C s) (l) :
    Runs m C (fun a => portOf (s a) l) :=
  Gateway.runs_mk (.const l) (runs_entry h).snd.fst (runs_entry h).snd.snd

private theorem runs_snap_zero (g : Whole A k)
    (h : Runs m C s) (hw : C.Poly (fun a => (s a).w)) :
    Runs m C (fun a => Replay.snap g (s a) 0) := by
  simp only [Replay.snap, source]
  have he := (runs_entry h).fst
  refine (he.finite _).pair
    (he.finite_bind (g := fun a i => (initial k (s a) i).stack) ?_)
  have hb := Step.runs_boot h
  have hc := Step.runs_clock h
  have hx := Step.runs_mem h
  rintro (_ | l)
  · exact runs_store (.const _) (runs_head k hb hc hx hw)
  · exact runs_quay_stack k hb hc (runs_portOf h l) hx hw

private theorem runs_pose_zero (k : ℕ)
    (h : Runs m C s) (hw : C.Poly (fun a => (s a).w)) :
    RunsLift m C (fun a => (src k (s a)).2.pose) := by
  simp only [source]
  refine RunsLift.switch (A := fun a i => (initial k (s a) i).pose) ?_ (runs_entry h).fst
  rintro (_ | l)
  · exact .one
  · exact runs_quay_pose k _ (Step.runs_boot h) (runs_portOf h l) (Step.runs_mem h) hw

/-! ## Program specialization -/

private theorem specializes (L : Atlas g) {M : Machine} {K₀}
    (h : M.Universal K₀) (K C) : (L.engine M K C).Specializes := by
  intro α D b c op hn hi hw hl ho
  have pair : Runs .nc D (fun a => (b a, c a)) :=
    Runs.of_encode (Runs.inp.congr (hi.mono (fun _ ha => ha.2)))
  have w := Boot.runs_width pair.fst
  have hf : Runs .nc D (fun a => fmt A k (b a).width) :=
    Format.runs_mk w ((Runs.const _).mul w) (.const _)
  exact specialize h hn hi hw hl (runs_panel hf (runs_aspect k w) ho)

/-! ## Forecasting prefixes

A query has the raw data and a **bounded** slot index. One rate increment
suffices to obtain the stack snapshot and edge. A second suffices to sum
along queried prefixes. The exceptional-button adjustment uses a prefix
depending on results of such sums, hence we allow another two increments.
-/

private structure Ready (g : Whole A k) (C : Ctx α) (s : α → Step A) (i : α → ℕ)
    (r v : ℝ) (width : α → ℕ) : Prop where
  hr : 0 ≤ r
  hv : 0 ≤ v
  data : Runs (.rate r) C s
  poly : C.Poly (fun a => (s a).w)
  index : Runs (.rate r) C i
  rate : RateBound C.l C.n v width
  fits : ∀ᶠ a in C.l, (i a).size ≤ width a
  snaps : ∀ᶠ a in C.l, ∀ j, (code (Replay.snap g (s a) j)).size ≤ width a

namespace Ready

variable {i : α → ℕ} {r v : ℝ} {W : α → ℕ}

private theorem lift (q : Ready g C s i r v W)
    {β : Type} {D : Ctx β} {p} (e : Ext C D p) :
    Ready g D (fun b => s (p b)) (fun b => i (p b)) r v (fun b => W (p b)) :=
  ⟨q.hr, q.hv, q.data.lift e, e.poly q.poly, q.index.lift e, e.rate q.rate,
   e.tendsto.eventually q.fits, e.tendsto.eventually q.snaps⟩

private theorem atIndex (q : Ready g C s i r v W)
    {j t} (hj : Runs (.rate t) C j) (ht : r ≤ t) (le : ∀ᶠ a in C.l, j a ≤ i a) :
    Ready g C s j t v W :=
  ⟨q.hr.trans ht, q.hv, q.data.rate_mono ht, q.poly, hj, q.rate,
   (le.and q.fits).mono (fun _ h => (Nat.size_le_size h.1).trans h.2), q.snaps⟩

private theorem earlier (q : Ready g C s i r v W)
    {β : Type} {D : Ctx β} {p} (e : Ext C D p)
    {j} (hj : Runs .nc D j) (lt : ∀ᶠ b in D.l, j b < i (p b)) :
    Ready g D (fun b => s (p b)) j r v (fun b => W (p b)) :=
  (q.lift e).atIndex hj.up le_rfl (lt.mono fun _ => Nat.le_of_lt)

variable (q : Ready g C s i r v W)
include q

private theorem add : r ≤ r + 16 * v := by est [q.hv]

private theorem snap :
    Runs (.rate (r + 16 * v)) C (fun a => Replay.snap g (s a) (i a)) := by
  refine Runs.rate_iter _ q.index q.rate q.fits
    (q.snaps.mono fun _ h j _ => h j) (runs_snap_zero g q.data q.poly) ?_ q.hr
  intro _ _ _ e _ _ _ h
  simp only [Replay.snap]
  exact runs_update ((runs_cue q.data).lift e) h.up

private theorem edge :
    Runs (.rate (r + 16 * v)) C (fun a => Replay.edge g (s a) (i a)) :=
  runs_select ((runs_cue q.data).rate_mono q.add) q.snap

private theorem button :
    Runs (.rate (r + 16 * v)) C (fun a => (Replay.edge g (s a) (i a)).lab.button) :=
  q.edge.finite (fun e => e.lab.button)

private theorem virt :
    RunsLift (.rate (r + 16 * v)) C (fun a => Replay.virt g (s a) (i a)) := by
  have h := q.snap
  have h' := runs_update ((runs_cue q.data).rate_mono q.add) h
  have k := RunsLift.switch (A := fun _ (e : Edge g) => e.lab.act)
    (fun e => e.lab.kick.runs) q.edge
  simp only [Replay.virt, Replay.snap]
  exact (runs_frame h'.snd).inv.mul (k.mul (runs_frame h.snd))

private theorem deposit :
    RunsR (.rate (r + 16 * v)) C (fun a => Replay.deposit g (s a) (i a)) := by
  simp only [Replay.deposit, Bool.cond_eq_ite]
  exact .ite (q.button.eq (.const true)) .zero (q.virt.k .zero)

private theorem twice : r ≤ r + 16 * v + 16 * v := by est [q.hv]

private theorem cash :
    RunsR (.rate (r + 16 * v + 16 * v)) C (fun a => Replay.cash g (s a) (i a)) := by
  unfold Replay.cash
  refine RunsR.rate_sum_range (q.index.rate_mono q.add) (q.rate.mono q.fits) ?_
    (q.hr.trans q.add)
  intro _ _ _ e _ hj lt
  exact (q.earlier e hj lt).deposit

private theorem cut :
    Runs (.rate (r + 16 * v + 16 * v)) C (fun a => Replay.cut g (s a) (i a)) := by
  unfold Replay.cut Replay.serial
  refine Runs.minNat ?_ (q.index.rate_mono q.twice)
  refine Runs.rate_sum_nat (q.index.rate_mono q.add) (q.rate.mono q.fits) ?_
    (q.hr.trans q.add)
  intro _ _ _ e _ hj lt
  exact (q.earlier e hj lt).button.cond hj.succ.up (.const _)

private theorem net (x) :
    Runs (.rate (r + 16 * v + 16 * v)) C (fun a => Replay.net g (s a) (i a) x) := by
  unfold Replay.net
  refine Runs.rate_sum_int (q.index.rate_mono q.add) (q.rate.mono q.fits) ?_
    (q.hr.trans q.add)
  intro _ _ _ e _ hj lt
  exact (q.earlier e hj lt).edge.finite (fun e => e.lab.wt x)

private theorem diagonal :
    RunsLift (.rate (r + 16 * v + 16 * v)) C (fun a => diag (Replay.short g (s a) (i a))) := by
  have cap : Runs (.rate r) C (fun a => Replay.cap g (s a)) :=
    .mul (.const _) (.mul (.const _) ((Step.runs_w q.data).pow (.const _) (IsPoly.const _)))
  have poly : C.Poly (fun a => Replay.cap g (s a)) :=
    (IsPoly.const _).mul ((IsPoly.const _).mul (q.poly.pow 2))
  refine runs_diag (fun x => ?_) (fun x => ?_)
  · have h := q.net x
    exact (h.intNatAbs.le (cap.rate_mono q.twice)).ite h (.const _)
  · exact poly.mono (Eventually.of_forall fun _ => Replay.short_le ..)

omit q [Space d] in
private theorem ite_lift {p : α → Prop} [DecidablePred p]
    {f g : α → Lift d ℂ} (hp : Runs m C p)
    (hf : RunsLift m C f) (hg : RunsLift m C g) :
    RunsLift m C (fun a => if p a then f a else g a) := by
  have h := RunsLift.switch (A := fun a b => bif b then f a else g a)
    (Bool.rec hg hf) hp.decide
  simpa only [Bool.cond_eq_ite, decide_eq_true_eq] using h

omit q [Space d] in
private theorem widen {f : α → Lift d ℂ} {u t : ℝ}
    (h : RunsLift (.rate u) C f) (le : u ≤ t) : RunsLift (.rate t) C f :=
  h.mono le

private theorem adjustment :
    RunsLift (.rate (r + 16 * v + 16 * v)) C (fun a => Replay.adjustment g (s a) (i a)) := by
  have vv := (q.atIndex (q.index.sub (.const 1)) le_rfl
    (Eventually.of_forall fun _ => Nat.sub_le ..)).virt
  have dd := q.diagonal
  exact ite_lift ((q.index.rate_mono q.twice).eq (.const 0))
    .one (dd.inv.mul ((widen vv (by est [q.hv])).mul dd))

private theorem pose :
    RunsLift (.rate (r + 64 * v)) C (fun a => Replay.pose g (s a) (i a)) := by
  have adj := (q.atIndex q.cut q.twice (Eventually.of_forall fun _ => min_le_right ..)).adjustment
  have le : r + 16 * v + 16 * v ≤ r + 64 * v := by est [q.hv]
  have init := widen (runs_pose_zero k q.data q.poly) (q.twice.trans le)
  exact (widen (.central q.cash) le).mul
    ((widen q.diagonal le).mul ((widen adj (by est)).mul init))

private theorem forecast {L : Atlas g} (h : L.Valid) {t} (le : r + 64 * v ≤ t) :
    Runs (.rate t) C (fun a => L.tag (Replay.edge g (s a) (i a))) ∧
    RunsLift (.rate t) C (fun a => L.absolute (Replay.state g (s a) (i a))) := by
  have le' : r + 16 * v ≤ t := by est [le, q.hv]
  refine ⟨(q.edge.rate_mono le').finite _, ?_⟩
  have snap := q.snap.rate_mono le'
  have base := RunsLift.switch (A := fun _ n => qtrans (L.base n))
    (fun n => (Kickable.qtrans _ (h.binary n)).runs) snap.fst
  exact base.mul ((runs_frame snap.snd).mul (widen q.pose le))

end Ready

/-! ## Header storage -/

open List in
private theorem center_read {l m : List (Glyph k)} (hl : l.length ≤ m.length)
    (e : D k l.length * ‖center l - center m‖ < 1 / 2) : l <+: m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp at hl
    | cons b m =>
      rw [length_cons, D_add, mul_assoc, ← Real.norm_of_nonneg (D_pos k 1).le,
        ← norm_mul, mul_sub, mul_center_cons, mul_center_cons] at e
      have h : |(digit a : ℝ) - digit b| < 1 := by
        est [e, norm_center_le l, norm_center_le m, one_le_D k l.length]
      rw [abs_lt, lt_sub_iff_add_lt, neg_add_eq_sub, sub_lt_iff_lt_add,
        sub_lt_iff_lt_add] at h
      norm_cast at h
      have hd : a = b := digit_injective (by omega)
      subst b
      rw [add_sub_add_left_eq_sub] at e
      exact cons_prefix_cons.mpr ⟨rfl, ih (by simpa using hl) e⟩

private theorem delimiter {w} (i : Fin d) (u : Fin w → Ink k) :
    let a : Glyph k := .inl (some (decide (i = home)))
    ∃ l, tape i u = l ++ [a] ∧ a ∉ l := by
  dsimp only
  unfold tape Dig.word
  split
  · rename_i h
    simp only [h, decide_true]
    exact ⟨_, rfl, by simp [Dig.blanks]⟩
  · rename_i h
    simp only [h, decide_false, List.reverse_append, List.reverse_singleton,
      ← List.append_assoc]
    exact ⟨_, rfl, by simp [Dig.blanks]⟩

open List in
private theorem packed_read {w w'} (hw : 0 < w) (le : w ≤ w')
    {i : Fin d} {u : Fin w → Ink k} {v : Fin w' → Ink k}
    (e : 2 ^ (coeff k * w) * ‖packed i u - packed i v‖ < 1 / 2) :
    w = w' ∧ Dig.word u = Dig.word v := by
  rw [packed, packed, ← Pi.single_sub, Pi.norm_single] at e
  have hl : (tape i u).length ≤ (tape i v).length := by
    rw [length_tape, length_tape]; unfold Dig.len; omega
  have h : D k (tape i u).length ≤ 2 ^ (coeff k * w) := by
    rw [length_tape, D, ← aspect, aspect_pos_width k hw]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right w (Nat.le_add_right ..))
  have p := center_read hl ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt e)
  have t : tape i u = tape i v := by
    apply p.eq_of_length_le
    obtain ⟨l, el, -⟩ := delimiter i u
    obtain ⟨m, em, hm⟩ := delimiter i v
    rw [el, em] at p ⊢
    by_contra! lt
    have q := prefix_of_prefix_length_le p (prefix_append m _)
      (by simpa using lt)
    exact hm (q.subset (by simp))
  have eq := congrArg List.length t
  rw [length_tape, length_tape] at eq
  refine ⟨by unfold Dig.len at eq; omega, ?_⟩
  unfold tape at t
  split at t <;> simpa using t

private theorem nat_eq {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w)
    (e : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  simpa [Nat.mod_eq_of_lt (Nat.size_le.mp ha), Nat.mod_eq_of_lt (Nat.size_le.mp hb)]
    using congrArg BitVec.toNat e

private theorem data (hi : Function.Injective (ink (X := (stageTrack A).Cell) k))
    {b b' : Boot} (hb : b.Fits) (hb' : b'.Fits)
    (hp : 0 < b.width) (hl : b.width ≤ b'.width)
    {c c'} {p p' : Gateway A} {m m'} (hg : p.label = p'.label)
    (e : 2 ^ (coeff k * b.width) * ‖portPad k b c p m - portPad k b' c' p' m'‖ < 1 / 2) :
    b = b' := by
  rw [portPad, portPad, ite_eq_left hp, ite_eq_left (hp.trans_le hl), hg, sub_sub_sub_cancel_right] at e
  obtain ⟨w, t⟩ := packed_read hp hl e
  cases b; cases b'; cases w
  rw [Dig.word, Dig.word, List.append_cancel_right_eq, List.append_cancel_right_eq,
    List.append_cancel_left_eq] at t
  have f := funext fun j => Sum.inr.inj (congrFun (List.ofFn_injective t) j)
  unfold portCells stage at f
  have eq := (stageTrack A).inj hp (hi.comp_left f)
  congr 1
  · exact nat_eq hb.1 hb'.1 (congrArg (fun p => p.1.1.1.1) eq)
  · exact nat_eq hb.2.1 hb'.2.1 (congrArg (fun p => p.1.1.2.1) eq)
  · exact nat_eq hb.2.2 hb'.2.2 (congrArg (fun p => p.1.1.2.2) eq)

/-! ## Assembly -/

attribute [local irreducible] Atlas.absolute in -- help elaboration speed
private theorem make (A : Alphabet d) : ∃ E : Engine A, E.Spec := by
  obtain ⟨M, _, hU⟩ := Machine.exists_universal
  obtain ⟨k, ⟨g, hg⟩, hi⟩ := ((exists_whole A M).and
    (eventually_ink_injective (X := (stageTrack A).Cell))).exists
  obtain ⟨L, hL⟩ := atlas_exists g
  obtain ⟨K₀, hv⟩ := Atlas.valid_large M hL hg

  have cost := cost_duration A M
  obtain ⟨p, hp⟩ := cost.bound
  obtain ⟨q, hq⟩ := size_snap g
  let b := max (p + 1) q
  let K := max K₀ (64 * b)
  obtain ⟨C, valid⟩ := hv K (le_max_left ..)

  refine ⟨L.engine M K C, valid, data hi, specializes L hU K C,
    fun hw => cost.runs hw, fun hb => runs_mainCenter k hb, fun hb => runs_portPad k hb, ?_⟩
  intro α D s j r ν hr hν hs hj hw
  have time := cost.runs (Step.runs_w hs) hw.poly
  let i := fun a => min (j a) (duration A M (s a).w)
  let width := fun a => b * ((s a).w + 1)

  have ready : Ready g D s i r (b * ν) width := by
    refine ⟨hr, by est [hν], hs, hw.poly, hj.minNat time,
      (hw.add_zero (.const 1)).nsmul b, ?_, ?_⟩
    · apply Eventually.of_forall
      intro a
      apply Nat.size_le.mpr
      apply ((min_le_right ..).trans (hp _)).trans_lt
      exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right
        (show p < b from le_max_left (p + 1) q) (Nat.succ_pos _))
    · exact Eventually.of_forall fun _ _ =>
        (hq _ _).trans (Nat.mul_le_mul_right _ (le_max_right ..))

  have hK : 64 * (b : ℝ) ≤ K := by exact_mod_cast (le_max_right K₀ (64 * b))
  exact ready.forecast hL (show r + 64 * (b * ν) ≤ r + K * ν by est [hν, hK])

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

/-- Header engine theorem. -/
public theorem contract : Contract := by
  intro d hd A
  let : Phys.Space d := ⟨hd⟩
  exact Phys.make A

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB
