module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
import OAI.MathematicalPhysics.NewtonianGravity.NC.RAM.Light
import OAI.MathematicalPhysics.NewtonianGravity.NC.Backend.Shallow

set_option autoImplicit false

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter RAM

/-- Random bit access to a circuit-description field (using all three
initial registers for size, field index and bit address respectively;
empty set of permitted input reads). Values have polynomial magnitude;
space linear in total input bit length, hence logarithmic at polynomial
indices and addresses. -/
@[expose] public def Uniform.Indexable (f : ℕ → ℕ → ℕ) :=
  (∃ k : ℕ, ∀ n j, f n j ≤ (n+j+2)^k) ∧
    ∃ (M : Machine) (k : ℕ), ∀ (n j i : ℕ),
      M.Halts (fun _ => false) (k * (n.size + j.size + i.size + 1)) ∅
        (M.init n j i) ((f n j).testBit i)

private theorem indexable_of_quick {f} (h : Backend.Q2 f) : Uniform.Indexable f := by
  constructor
  · let s (a : ℕ × ℕ) := a.1 + a.2
    have h1 : IsPoly ⊤ s Prod.fst :=
      IsPoly.self.mono (Eventually.of_forall fun _ => Nat.le_add_right ..)
    have h2 : IsPoly ⊤ s Prod.snd :=
      IsPoly.self.mono (Eventually.of_forall fun _ => Nat.le_add_left ..)
    obtain ⟨k, hk⟩ := h.poly h1 h1 h2
    exact ⟨k, fun n j => eventually_top.mp hk (n, j)⟩
  · let n : ℕ × ℕ × ℕ → ℕ := Prod.fst
    let j (a : ℕ × ℕ × ℕ) := a.2.1
    let i (a : ℕ × ℕ × ℕ) := a.2.2
    let z a := (n a).size + (j a).size + (i a).size + 1
    let E := start ⊤ z (fun _ => Nat.succ_pos _) (fun _ _ => false) (fun _ => ∅) n j i
    have hs : Thin E z := Thin.scale
    have hn : Light E n := .resident .in0 (hs.mono (Eventually.of_forall fun _ =>
      by unfold z; omega))
    have hj : Light E j := .resident .in1 (hs.mono (Eventually.of_forall fun _ =>
      by unfold z; omega))
    have hi : Light E i := .resident .in2 (hs.mono (Eventually.of_forall fun _ =>
      by unfold z; omega))
    have ht : Light E (fun a => ((f (n a) (j a)).testBit (i a)).toNat) :=
      (Can.quick h hn hn hj).testBit hi
    obtain ⟨M, k, hk⟩ := ht.compileSmall hn.small hj.small hi.small
    refine ⟨M, k, fun n j i => ?_⟩
    have he := eventually_top.mp hk (n, j, i)
    rw [zero_add] at he
    exact he

/-- Description indexing. Besides width and depth, access the three gate fields;
index `j` is layer times width plus gate (layer numbered from zero). -/
public theorem Uniform.indexable {F : ℕ → Circuit} (h : Uniform F) :
    Indexable (fun n _ => (F n).width) ∧
    Indexable (fun n _ => (F n).depth) ∧
    Indexable (fun n j => (F n).left (j / (F n).width) (j % (F n).width)) ∧
    Indexable (fun n j => (F n).right (j / (F n).width) (j % (F n).width)) ∧
    Indexable (fun n j => (F n).op (j / (F n).width) (j % (F n).width)) :=
  let d := Quick.div .j h.width
  let r := Backend.qmod .j h.width
  ⟨indexable_of_quick h.width, indexable_of_quick h.depth,
    indexable_of_quick (Backend.qcomp h.left .n d r),
    indexable_of_quick (Backend.qcomp h.right .n d r),
    indexable_of_quick (Backend.qcomp h.op .n d r)⟩

namespace DFS

/-- A continuation frame, saved for after a child computation.
`tag = 0`: waiting for left. `tag = 1 + b`: waiting for right,
with saved left value `b`. `d j`: address of the parent gate.
`k`: remaining stack (zero empty). -/
def frame (tag d j k : ℕ) :=
  cell tag (cell d (cell j k))

def enter (c : Circuit) (d j k : ℕ) :=
  frame 0 d (min j c.width) k + 2

def ret (b k : ℕ) := cell (b+1) k + 2

def gate (op a b : ℕ) :=
  if op = 0 then 0 else if op = 1 then a else 1 - a*b

theorem gate_eq (op : ℕ) (a b : Bool) :
    gate op a.toNat b.toNat = (Circuit.gate op a b).toNat := by
  unfold gate Circuit.gate
  split
  · rfl
  split
  · rfl
  cases a <;> cases b <;> rfl

def down (c : Circuit) (O : Bits) (d j k : ℕ) :=
  if j < c.width then
    if d = 0 then ret (O j).toNat k
    else enter c (d-1) (c.left (d-1) j) (frame 0 (d-1) j k)
  else ret 0 k

def up (c : Circuit) (b tag d j k : ℕ) :=
  if tag = 0 then enter c d (c.right d j) (frame (b+1) d j k)
  else ret (gate (c.op d j) (tag-1) b) k

def step (c : Circuit) (O : Bits) (x : ℕ) :=
  let tag := front (x-2)
  let t := rest (x-2)
  if tag = 0 then
    down c O (front t) (front (rest t)) (rest (rest t))
  else if t = 0 then tag-1
  else up c (tag-1) (front t) (front (rest t)) (front (rest (rest t)))
    (rest (rest (rest t)))

theorem step_enter (c O d j k) :
    step c O (enter c d j k) = down c O d (min j c.width) k := by
  simp only [step, enter, frame, Nat.add_sub_cancel, front_cell, rest_cell, ite_true]

theorem step_ret (c O b tag d j k) :
    step c O (ret b (frame tag d j k)) = up c b tag d j k := by
  simp only [step, ret, frame, Nat.add_sub_cancel, front_cell, rest_cell,
    ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (cell_ne _ _)]

theorem step_final (c O b) :
    step c O (ret b 0) = b := by
  simp only [step, ret, Nat.add_sub_cancel, front_cell, rest_cell,
    ite_eq_right (Nat.succ_ne_zero _), ite_true]

def slot (c : Circuit) := 12 + 2*c.depth.size + 2*c.width.size

def stackBound (c : Circuit) := (c.depth+1)*slot c

section
variable {c : Circuit} {O : Bits} {d j : ℕ}

theorem frame_fit (hd : d ≤ c.depth) (hj : j ≤ c.width) (k) {tag} (ht : tag ≤ 2) :
    (frame tag d j k).size + 3 ≤ k.size + slot c := by
  have := Nat.size_le_size hd
  have := Nat.size_le_size hj
  have : tag.size ≤ 2 := (size_le_self _).trans ht
  have := size_cell tag (cell d (cell j k))
  have := size_cell d (cell j k)
  have := size_cell j k
  unfold frame slot
  omega

theorem size_add_two (n : ℕ) : (n+2).size ≤ n.size + 3 := by
  have h := size_add n 2
  rw [show (2 : ℕ).size = 2 by decide] at h
  omega

theorem enter_fit (hd : d ≤ c.depth) (j k) :
    (enter c d j k).size ≤ k.size + slot c :=
  (size_add_two _).trans (frame_fit hd (min_le_right ..) _ (by decide))

theorem ret_fit (c : Circuit) (b : Bool) (k) :
    (ret b.toNat k).size ≤ k.size + slot c := by
  apply (size_add_two _).trans
  have := size_cell (b.toNat+1) k
  have : (b.toNat+1).size ≤ 2 := by cases b <;> decide
  unfold slot
  omega

theorem dispatch (c O d j k) :
    step c O (enter c d j k) =
      if j < c.width ∧ d ≠ 0 then
        enter c (d-1) (c.left (d-1) j) (frame 0 (d-1) j k)
      else ret (c.eval O d j).toNat k := by
  rw [step_enter, down]
  by_cases hj : j < c.width
  · rw [min_eq_left hj.le, ite_eq_left hj]
    split
    · subst d
      rw [Circuit.eval, ite_eq_left hj, ite_eq_right (by simp)]
    · rw [ite_eq_left (And.intro hj ‹_›)]
  · have he := Nat.le_of_not_gt hj
    rw [min_eq_right he, ite_eq_right (lt_irrefl _), ite_eq_right (fun h => hj h.1), c.eval_high he]
    rfl

abbrev Run (c : Circuit) (O : Bits) :=
  Trace (step c O) (fun _ => True) (stackBound c)

def Room (c : Circuit) (d k : ℕ) := k.size + (d+1)*slot c ≤ stackBound c

theorem room_initial (c) : Room c c.depth 0 := by
  unfold Room stackBound
  rw [Nat.size_zero, Nat.zero_add]

variable {k z : ℕ}

theorem room_slot (h : Room c d k) : k.size + slot c ≤ stackBound c :=
  le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)) _) h

theorem room_push (hd : d ≤ c.depth) (hj : j ≤ c.width)
    (h : Room c (d+1) k) {tag} (ht : tag ≤ 2) : Room c d (frame tag d j k) := by
  unfold Room at *
  have := frame_fit hd hj k ht
  rw [Nat.add_mul, one_mul] at h
  omega

theorem eval_trace (hd : d ≤ c.depth) (hr : Room c d k)
    (h : Run c O (step c O (ret (c.eval O d j).toNat k)) z) :
    Run c O (enter c d j k) z := by
  induction d using Nat.strong_induction_on generalizing j k with
  | h d ih =>
    have retOK : Run c O (ret (c.eval O d j).toNat k) z :=
      .next ((ret_fit ..).trans (room_slot hr)) (Nat.le_add_left ..) trivial h
    refine .next ((enter_fit hd ..).trans (room_slot hr)) (Nat.le_add_left ..) trivial ?_
    rw [dispatch]
    split
    case isFalse => exact retOK
    case isTrue hj =>
      obtain _ | d := d
      · exact False.elim (hj.2 rfl)
      rw [Nat.add_sub_cancel]
      have hd' := Nat.le_of_succ_le hd
      apply ih d (Nat.lt_succ_self _) hd' (room_push hd' hj.1.le hr (by decide))
      rw [step_ret, up, ite_eq_left rfl]
      have tag (b : Bool) : b.toNat+1 ≤ 2 := by cases b <;> decide
      apply ih d (Nat.lt_succ_self _) hd' (room_push hd' hj.1.le hr (tag _))
      rw [step_ret, up, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, gate_eq]
      rw [Circuit.eval, ite_eq_left hj.1] at retOK
      exact retOK

theorem trace (c O i) : Run c O (enter c c.depth i 0) (c.run O i).toNat := by
  apply eval_trace le_rfl (room_initial c)
  rw [step_final]
  unfold Circuit.run
  refine .done ((size_bit _).trans ?_) ?_
  · have h := room_slot (room_initial c)
    unfold slot at h
    omega
  · cases c.eval O c.depth i <;> decide

end

/-! A transition is computable on light values. -/

variable {α : Type} {E : Env α}
variable {F : ℕ → Circuit} {n tag d j k b : α → ℕ}

theorem frame_light (ht : Light E tag) (hd : Light E d) (hj : Light E j) (hk : Light E k) :
    Light E (fun a => frame (tag a) (d a) (j a) (k a)) :=
  ht.cell (hd.cell (hj.cell hk))

theorem ret_light (hb : Light E b) (hk : Light E k) :
    Light E (fun a => ret (b a) (k a)) :=
  (hb.inc.cell hk).add (Can.const _)

variable (hF : Uniform F) (hn : Light E n)
include hF hn

theorem width_light : Light E (fun a => (F (n a)).width) :=
  Can.quick hF.width hn hn hn

theorem enter_light (hd : Light E d) (hj : Light E j) (hk : Light E k) :
    Light E (fun a => enter (F (n a)) (d a) (j a) (k a)) :=
  (frame_light Can.zero hd (hj.min (width_light hF hn)) hk).add (Can.const _)

theorem up_light (hb : Light E b) (ht : Light E tag)
    (hd : Light E d) (hj : Light E j) (hk : Light E k) :
    Light E (fun a => up (F (n a)) (b a) (tag a) (d a) (j a) (k a)) := by
  have ho := Can.quick hF.op hn hd hj
  exact ht.isZero.ite
    (enter_light hF hn hd (Can.quick hF.right hn hd hj) (frame_light hb.inc hd hj hk))
    (ret_light (ho.isZero.ite Can.zero ((ho.eq (Can.const 1)).ite ht.dec
      ((Can.const 1).sub (ht.dec.mul hb)))) hk)

variable (hr : ∀ a, E.reads a = Set.Iio (F (n a)).width)
include hr

theorem down_light (hd : Light E d) (hj : Light E j) (hk : Light E k) :
    Light E (fun a => down (F (n a)) (E.o a) (d a) (j a) (k a)) := by
  let S := {a | j a < (F (n a)).width}
  apply (hj.lt (width_light hF hn)).cases
  · have ask : Light (E.on S) (fun a => (E.o a (j a)).toNat) :=
      (hj.on S).ask (E.mem_on.mono fun a h => (hr a).symm ▸
        (show j a ∈ Set.Iio (F (n a)).width from h))
    have next := enter_light hF hn hd.dec (Can.quick hF.left hn hd.dec hj)
      (frame_light Can.zero hd.dec hj hk)
    apply ((hd.on S).isZero.ite (ret_light ask (hk.on S)) (next.on S)).congr
    exact E.mem_on.mono fun _ h => (ite_eq_left h).symm
  · exact (ret_light Can.zero (hk.on _)).congr (E.mem_on.mono fun _ h => (ite_eq_right h).symm)

theorem step_light {x} (hx : Light E x) :
    Light E (fun a => step (F (n a)) (E.o a) (x a)) := by
  have h := hx.sub (Can.const 2)
  have t := h.rest
  have v := h.front
  exact v.isZero.ite
    (down_light hF hn hr t.front t.rest.front t.rest.rest)
    (t.isZero.ite v.dec
      (up_light hF hn v.dec t.front t.rest.front t.rest.rest.front t.rest.rest.rest))

end DFS

private theorem stack_polylog {F} (h : Uniform F) :
    Polylog ⊤ id (fun n => DFS.stackBound (F n)) :=
  (h.shallow.add (IsPoly.const _)).mul
    (((IsPoly.const _).add ((IsPoly.const _).mul h.shallow.size)).add
      ((IsPoly.const _).mul h.poly.size_polylog))

/-- A uniform circuit family is bit-computable using space polynomial
in the bit lengths of `n` and the requested output address. -/
public theorem Uniform.machine {F : ℕ → Circuit} (h : Uniform F) :
    ∃ (M : Machine) (k : ℕ), ∀ n i O,
      M.Halts O ((Nat.size n + Nat.size i + 2)^k) (Set.Iio (F n).width)
        (M.init n i 0) ((F n).run O i) := by
  let n : ℕ × ℕ × Bits → ℕ := Prod.fst
  let i (a : ℕ × ℕ × Bits) := a.2.1
  let base a := (n a).size + (i a).size
  let w a := DFS.stackBound (F (n a))
  let z a := w a + base a + 1
  let E := start ⊤ z (fun _ => Nat.succ_pos _) (fun a => a.2.2)
    (fun a => Set.Iio (F (n a)).width) n i (fun _ => 0)
  have hs : Thin E z := Thin.scale
  have hn : Light E n := .resident .in0 (hs.mono (Eventually.of_forall fun _ =>
    by unfold z base; omega))
  have hi : Light E i := .resident .in1 (hs.mono (Eventually.of_forall fun _ =>
    by unfold z base; omega))
  have hw : Thin E w := hs.mono (Eventually.of_forall fun _ => by unfold z; omega)
  have hd := Can.quick h.depth hn hn hn
  have eval : Light E (fun a => ((F (n a)).run (E.o a) (i a)).toNat) := by
    apply Can.trace (step := fun a => DFS.step (F (n a)) (E.o a)) (ok := fun _ _ => True)
      (DFS.enter_light h hn hd hi Can.zero) hw (fun _ => DFS.trace ..)
    intro _ _ _ e _ hx _
    exact (DFS.step_light h (hn.lift e) (fun a => (e.reads a).symm) hx).congr
      (Eventually.of_forall fun _ => by simp only [e.o])
  obtain ⟨M, k, hk⟩ := eval.compileSmall hn.small hi.small (Small.const 0)
  have pw : IsPoly ⊤ base w :=
    (IsPoly.self.mono (Eventually.of_forall (fun a => show (n a).size ≤ base a from
      Nat.le_add_right ..))).trans
        ((stack_polylog h).pull (show Tendsto n ⊤ ⊤ from tendsto_top))
  have p : IsPoly ⊤ base (fun a => 0 + k*z a) :=
    (IsPoly.const _).add ((IsPoly.const _).mul ((pw.add IsPoly.self).add (IsPoly.const _)))
  obtain ⟨j, hj⟩ := p
  exact ⟨M, j, fun n i O => (eventually_top.mp hk (n, i, O)).mono
    (eventually_top.mp hj _) (fun _ => id)⟩

public theorem Runs.rate_of_shallow {α β : Type*} [Encode β] {C : Ctx α} {x : α → β}
    (h : Runs .nc C x) (r : ℝ) : Runs (.rate r) C x := by
  obtain ⟨k, hk⟩ := h.small
  rw [Runs, Computes] at h
  rw [Runs, Computes]
  obtain ⟨F, hF, eF⟩ := h
  obtain ⟨M, t, hM⟩ := hF.machine
  obtain ⟨j, hj⟩ := hF.poly
  let cost a := ((C.n a).size + ((C.n a + 2)^k).size + 2)^t
  have pc : Polylog C.l C.n cost :=
    ((IsPoly.self.add (IsPoly.base k).size_polylog).add (IsPoly.const _)).pow _
  refine ⟨M, k, j, cost, pc.rate.of_le (le_max_left ..), ?_⟩
  filter_upwards [hk, eF] with a ha ea
  refine ⟨ha, fun i hi => ?_⟩
  rw [← ea]
  exact (hM ..).mono
    (Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.size_le_size hi.le)) le_rfl) _)
    (Set.Iio_subset_Iio (eventually_top.mp hj _))

end OAI.MathematicalPhysics.NewtonianGravity.NC

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Backend.Rate

open Filter RAM

universe u v

section Access

variable {α β : Type v} {E : Env α} {F : Env β} {p : β → α}
variable {x y b d : α → ℕ}

/-- Uniform bit access to `x` on demand in any extending environment where
the desired bit address is light. -/
def Access (E : Env α) (b x : α → ℕ) : Prop :=
  ∀ ⦃β : Type v⦄ ⦃F : Env β⦄ ⦃p⦄, Extends E F p →
    ∀ ⦃i⦄, Light F i → Can F (fun a => b (p a)) (fun a => ((x (p a)).testBit (i a)).toNat)

theorem Access.lift (h : Access E b x) (e : Extends E F p) :
    Access F (fun a => b (p a)) (fun a => x (p a)) :=
  fun _ _ _ e' => h (e.trans e')

theorem Access.read (h : Access E b x) {i} (hi : Light E i) :
    Can E b (fun a => ((x a).testBit (i a)).toNat) :=
  h (.refl _) hi

theorem Access.of_le (h : Access E b x) (hle : Le E b d) : Access E d x :=
  fun _ _ _ e _ hi => (h e hi).of_le (hle.lift e)

theorem Access.weave (hx : Access E b x) (hy : Access E b y) :
    Access E b (fun a => weave (x a) (y a)) := by
  intro _ _ _ e _ hi
  apply ((hi.mod (Can.const 2)).isZero.up.ite (hx e hi.half) (hy e hi.half)).congr
  refine Eventually.of_forall fun _ => ?_
  dsimp only
  rw [testBit_weave]
  split <;> rfl

theorem Access.prop {P : α → Prop} (h : Access E b (fun a => code (P a))) :
    Can E b (fun a => flag (P a)) :=
  (h.read Can.zero).isTrue.flag_congr (Eventually.of_forall fun _ => Shallow.propBit _)

theorem access (hx : Can E b x) : Access E (fun a => b a + b a) x :=
  fun _ _ _ e _ hi => (hx.lift e).testBit hi

end Access

variable {α : Type u} {C : Ctx α} {β γ : Type*} [Encode β] {x : α → β} {r s t : ℝ}

/-- We usually charge nothing to read the current context. -/
structure Base (C : Ctx α) {δ : Type v} (E : Env δ) (p : δ → α) : Prop where
  tendsto : Tendsto p E.l C.l
  n : Light E (fun a => C.n (p a))
  inp : Access E (fun _ => 0) (fun a => C.inp (p a))

/-- Solver interface with a precise budget at each instance. -/
def Service (C : Ctx α) (b : α → ℕ) (x : α → ℕ) : Prop :=
  ∀ ⦃δ : Type v⦄ ⦃E : Env δ⦄ ⦃p⦄, Tendsto p E.l C.l →
    Light E (fun a => C.n (p a)) →
    ∀ ⦃d⦄, Access E d (fun a => C.inp (p a)) →
      Access E (fun a => b (p a) + d a) (fun a => x (p a))

variable {b : α → ℕ}

section
variable {δ : Type v} {E : Env δ} {p : δ → α}

theorem Base.lift (h : Base C E p) {ι : Type v} {F : Env ι} {q} (e : Extends E F q) :
    Base C F (fun a => p (q a)) :=
  ⟨h.tendsto.comp e.tendsto, h.n.lift e, h.inp.lift e⟩

theorem Base.on (h : Base C E p) (S : Set α) :
    Base (C.on S) (E.on (p ⁻¹' S)) p :=
  let h' := h.lift (.on E (p ⁻¹' S))
  ⟨tendsto_inf.mpr ⟨h'.tendsto, tendsto_principal.mpr E.mem_on⟩, h'.n, h'.inp⟩

theorem Service.free {w} (h : Service.{_, v} C b w) (hp : Base C E p) :
    Access E (fun a => b (p a)) (fun a => w (p a)) :=
  h hp.tendsto hp.n hp.inp

theorem cap {n} (hn : Light E n) (k : ℕ) : Light E (fun a => (n a + 2)^k) :=
  Can.quick (qbase k) hn hn hn

theorem read_cut {n i w d : δ → ℕ} (hn : Light E n) (hi : Light E i)
    {k : ℕ} (hw : ∀ᶠ a in E.l, (w a).size ≤ (n a+2)^k)
    (h : ∀ {j}, Light E j → (∀ᶠ a in E.l, j a < (n a + 2)^k) →
      Can E d (fun a => ((w a).testBit (j a)).toNat)) :
    Can E d (fun a => ((w a).testBit (i a)).toNat) := by
  have hc := cap hn k
  have hr := h (hi.mod hc) (Eventually.of_forall fun _ =>
    Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _)))
  apply ((hi.lt hc).up.ite hr Can.zero).congr
  refine hw.mono fun _ ha => ?_
  dsimp only
  split
  · rw [Nat.mod_eq_of_lt ‹_›]
  · rw [testBit_of_size_le (ha.trans (le_of_not_gt ‹_›))]
    rfl

end

abbrev Bound (C : Ctx α) (r : ℝ) := RateBound C.l C.n (max 0 r)

/-- A solver becomes a service. -/
theorem service (h : Runs (.rate r) C x) :
    ∃ b, Bound C r b ∧ Service.{u, v} C b (fun a => code (x a)) := by
  rw [Runs, Computes] at h
  obtain ⟨M, k, t, b, hb, hm⟩ := h
  refine ⟨b, hb, ?_⟩
  intro δ E p hp hn d hx ι F q e i hi
  have he := (hp.comp e.tendsto).eventually hm
  refine read_cut (hn.lift e) hi (he.mono fun _ h => h.1) ?_
  intro j hj hlt
  apply Can.call M ((he.and hlt).mono fun _ h => h.1.2 _ h.2) (hn.lift e) hj
  intro _ _ _ e' _ hl hr
  have sc := (cap (hn.lift (e.trans e')) t).small
  exact hx (e.trans e') (Can.resident hr (sc.smaller (hl.mono fun _ => Nat.le_of_lt)))

/-- To produce a solver it suffices to answer one bit query in an arbitrary
base environment; apply this with the actual inputs and `z` logarithmic. -/
theorem build {k : ℕ} (sx : ∀ᶠ a in C.l, (code (x a)).size ≤ (C.n a+2)^k)
    (hb : Bound C r b)
    (h : ∀ {δ : Type u} {E : Env δ} {p}, Base C E p →
      ∀ {i}, Light E i → (∀ᶠ a in E.l, i a < (C.n (p a)+2)^k) →
      Can E (fun a => b (p a)) (fun a => ((code (x (p a))).testBit (i a)).toNat)) :
    Runs (.rate r) C x := by
  obtain ⟨t, ht⟩ := C.small
  let l := (C.fiber fun a i => i < (C.n a+2)^k).l
  let z a := (C.n a).size + 1
  let E := start l (fun a => z a.1) (fun _ => Nat.succ_pos _)
    (fun a => (C.inp a.1).testBit) (fun a => Set.Iio ((C.n a.1+2)^t))
    (fun a => C.n a.1) Prod.snd (fun _ => 0)
  have hp : Tendsto Prod.fst E.l C.l := tendsto_comap.mono_left inf_le_left
  have hn : Light E (fun a => C.n a.1) :=
    Can.resident .in0 (Thin.scale.mono (Eventually.of_forall fun _ => Nat.le_succ _))
  have hbse : Base C E Prod.fst := by
    refine ⟨hp, hn, ?_⟩
    intro _ F q e _ hi
    refine read_cut (hn.lift e) hi ((hp.comp e.tendsto).eventually ht) ?_
    intro j hj hlt
    have hm : ∀ᶠ a in F.l, j a ∈ F.reads a :=
      hlt.mono fun _ h => by rw [← e.reads]; exact h
    exact (hj.ask hm).congr (Eventually.of_forall fun _ => by dsimp only; rw [← e.o]; rfl)
  have hi : ∀ᶠ a in E.l, a.2 < (C.n a.1+2)^k :=
    (C.eventually_fiber (r := fun a i => i < (C.n a+2)^k)).mpr (Eventually.of_forall fun _ _ => id)
  have ci : Light E Prod.snd :=
    Can.resident .in1 ((cap hn k).small.smaller (hi.mono fun _ => le_of_lt))
  obtain ⟨M, j, hj⟩ := (h hbse ci hi).compileSmall hn.small ci.small (Small.const 0)
  have hz : Polylog C.l C.n (fun a => j * z a) :=
    (IsPoly.const j).mul (IsPoly.self.add (IsPoly.const _))
  rw [Runs, Computes]
  exact ⟨M, k, t, _, hb.add_zero hz.rate, sx.and (C.eventually_fiber.mp hj)⟩

theorem solve (sx : C.Small x) (hb : Bound C r b)
    (h : ∀ {δ : Type u} {E : Env δ} {p}, Base C E p →
      ∀ {i}, Light E i →
      Can E (fun a => b (p a)) (fun a => ((code (x (p a))).testBit (i a)).toNat)) :
    Runs (.rate r) C x := by
  obtain ⟨_, hk⟩ := sx
  exact build hk hb (fun hp _ hi _ => h hp hi)

/-! ### Pair and branch -/

public theorem pair [Encode γ] {y : α → γ} (hx : Runs (.rate r) C x) (hy : Runs (.rate r) C y) :
    Runs (.rate r) C (fun a => (x a, y a)) := by
  obtain ⟨_, hb, X⟩ := service.{u, u} hx
  obtain ⟨_, hd, Y⟩ := service.{u, u} hy
  refine solve (hx.small.weave hy.small) (hb.maximum hd) ?_
  intro _ _ _ hp _ hi
  exact (((X.free hp).of_le (.of_le (Eventually.of_forall fun _ => le_max_left ..))).weave
    ((Y.free hp).of_le (.of_le (Eventually.of_forall fun _ => le_max_right ..)))).read hi

theorem branch {d} {P : α → Prop} [DecidablePred P]
    (hb : Bound (C.on {a | P a}) r b) (hd : Bound (C.on {a | ¬ P a}) r d) :
    Bound C r (fun a => if P a then b a else d a) := by
  intro ε he
  obtain ⟨j, hj⟩ := hb ε he
  obtain ⟨k, hk⟩ := hd ε he
  refine ⟨max j k, ?_⟩
  filter_upwards [C.eventually_on.mp hj, C.eventually_on.mp hk] with a hj hk
  split
  · exact (hj ‹_›).trans (add_le_add_right (le_max_left ..) _)
  · exact (hk ‹_›).trans (add_le_add_right (le_max_right ..) _)

public theorem cases {P : α → Prop} (hp : Runs (.rate r) C P)
    (ht : Runs (.rate r) (C.on {a | P a}) x)
    (hf : Runs (.rate r) (C.on {a | ¬ P a}) x) :
    Runs (.rate r) C x := by
  classical
  obtain ⟨_, hb, G⟩ := service.{u, u} hp
  obtain ⟨_, hj, T⟩ := service.{u, u} ht
  obtain ⟨_, hk, F⟩ := service.{u, u} hf
  apply solve (Shallow.branch_bound ht.small hf.small) (hb.maximum (branch hj hk))
  intro _ E _ h _ hi
  apply ((G.free h).prop.of_le (.of_le (Eventually.of_forall fun _ => le_max_left ..))).cases
  · apply ((T.free (h.on _)).read (hi.on _)).of_le
    exact .of_le (E.mem_on.mono fun _ h => by rw [ite_eq_left (show P _ from h)]; exact le_max_right ..)
  · apply ((F.free (h.on _)).read (hi.on _)).of_le
    exact .of_le (E.mem_on.mono fun _ h => by rw [ite_eq_right h]; exact le_max_right ..)

/-! ### Composition

The inner solver expects its size in a register; we can afford to keep it
resident since we have polynomial growth. Its bits come from an outer solver.
-/

public theorem feed {ι : Type v} {D : Ctx ι}
    (h : Runs (.rate r) C x) {p : ι → α}
    (hp : Tendsto p D.l C.l) (hb : RateBound D.l D.n t (fun a => C.n (p a)))
    (hn : Runs (.rate s) D (fun a => C.n (p a)))
    (hi : Runs (.rate s) D (fun a => C.inp (p a)))
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Runs (.rate (s + r*t)) D (fun a => x (p a)) := by
  obtain ⟨b, bb, X⟩ := service.{u, v} h
  obtain ⟨m, bm, N⟩ := service.{v, v} hn
  obtain ⟨d, bd, I⟩ := service.{v, v} hi
  have b' := hb.trans ((bb.pull hp).of_le (max_le hr le_rfl)) hr
  have m' := (bm.maximum bd).of_le (max_le hs le_rfl)
  apply solve (hb.poly.trans (h.small.pull hp)) ((m'.add b').of_le (le_max_right ..))
  intro _ E q hq j hj
  obtain ⟨k, hk⟩ := hb.poly
  have c := cap hq.n k
  have le := hq.tendsto.eventually hk
  let n a := C.n (p (q a))
  have sn : Small E n := c.small.smaller le
  have cn : Can E (fun a => m (q a)) n :=
    Can.word sn c (le.mono fun _ h => (size_le_self _).trans h) (fun e _ hh => N.free hq e hh)
  refine (cn.of_le (.of_le (Eventually.of_forall fun _ =>
    (le_max_left ..).trans (Nat.le_add_right ..)))).bindSmall sn ?_
  have e := Extends.give E n
  have yn := Can.resident (.given E n) (sn.lift e)
  have hX := X (hp.comp (hq.lift e).tendsto) yn (I.free (hq.lift e))
  apply (hX.read (hj.lift e)).of_le
  exact .of_le (Eventually.of_forall fun _ =>
    (Nat.add_comm ..).trans_le (Nat.add_le_add_right (le_max_right ..) _))

/-! ### Batches -/

abbrev fiber (C : Ctx α) (len : α → ℕ) := C.fiber (fun a i => i < len a)

variable {len : α → ℕ}

theorem batch_bound {d} (h : Bound (fiber C len) r d) :
    ∃ b, Bound C r b ∧ ∀ a i, i < len a → d (a, i) ≤ b a := by
  refine ⟨fun a => (Finset.range (len a)).sup (fun i => d (a, i)), ?_,
    fun a _ h => Finset.le_sup (f := fun i => d (a, i)) (Finset.mem_range.mpr h)⟩
  intro ε he
  obtain ⟨k, hk⟩ := h ε he
  refine ⟨max 0 k, (C.eventually_fiber.mp hk).mono fun a ha => ?_⟩
  dsimp only
  rcases (Finset.range (len a)).eq_empty_or_nonempty with heq|hne
  · rw [heq, Finset.sup_empty, show (⊥ : ℕ) = 0 by rfl, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (add_nonneg (le_max_left ..) he.le)
      (Nat.cast_nonneg _)) (le_max_left ..)
  · obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup _ hne (fun i => d (a, i))
    rw [e]
    exact (ha i (Finset.mem_range.mp hi)).trans (add_le_add_right (le_max_right ..) _)

theorem batch [Encode γ] {v} {hv : (fiber C len).Small (β := γ) v} {y : α × ℕ → β}
    (h : Runs (.rate r) ((fiber C len).more v hv) y) :
    ∃ b, Bound C r b ∧
      ∀ {δ : Type u} {E : Env δ} {p}, Base C E p →
        ∀ {i : δ → ℕ}, (∀ᶠ a in E.l, i a < len (p a)) →
        ∀ {d}, Access E d (fun a => code (v (p a, i a))) →
        Access E (fun a => b (p a) + d a) (fun a => code (y (p a, i a))) := by
  obtain ⟨c, hc, S⟩ := service.{u, u} h
  obtain ⟨b, hb, hle⟩ := batch_bound (show Bound (fiber C len) r c from hc)
  refine ⟨b, hb, ?_⟩
  intro _ E p hp i hi _ h
  have t : Tendsto (fun a => (p a, i a)) E.l (fiber C len).l :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hp.tendsto, tendsto_principal.mpr hi⟩
  apply (S t hp.n ((hp.inp.of_le .zero).weave h)).of_le
  exact .of_le (hi.mono fun _ h => Nat.add_le_add_right (hle _ _ h) _)

public theorem tabulate {k : ℕ} (sx : ∀ᶠ a in C.l, (code (x a)).size ≤ (C.n a+2)^k)
    (h : Runs (.rate r) (C.over _ (IsPoly.base k).size)
      (fun a => (code (x a.1)).testBit a.2)) :
    Runs (.rate r) C x := by
  obtain ⟨_, hb, B⟩ := batch h
  apply build sx hb
  intro _ _ _ hp _ hi hlt
  exact ((B hp hlt (access hi)).read Can.zero).congr (Eventually.of_forall fun _ =>
    congrArg Bool.toNat (Shallow.boolBit _ 0))

/-! ### Feedback

Run the loop with a single payload register of width `w`. We don't store
the index. At each step, a service called with bit access to that register
can provide

* the done flag;
* the next state on demand; use this access to assemble a new register.

Space accounting (additive to the service's own budget `B`):

* `2*w` for bit access goal (we may temporarily copy the word, shift, etc.);
* `4*w` after assembly by the word procedure;
* `5*w` after reserving space for the state throughout.

It's convenient to give a little slack in the statement.
-/

theorem available {v : α × ℕ → β} (hv : (fiber C len).Small v) :
    let D := (fiber C len).more v hv
    Ext C D Prod.fst ∧ (∀ᶠ a in D.l, a.2 < len a.1) ∧ Runs .nc D v := by
  intro D
  have h : Runs .nc D (fun a => (C.inp a.1, v a)) := Shallow.inp (C := D)
  obtain ⟨hi, hr⟩ := Shallow.unpair h
  exact ⟨⟨fun _ => rfl, tendsto_comap.mono_left inf_le_left, hi⟩,
    (C.eventually_fiber (r := fun a i => i < len a)).mpr (Eventually.of_forall fun _ _ => id), hr⟩

theorem Access.assemble {δ : Type u} {E : Env δ} {p} (hp : Base C E p)
    {w : α → ℕ} (hw : C.Poly w) {c y : δ → ℕ} (h : Access E c y)
    (sy : ∀ᶠ a in E.l, (y a).size ≤ w (p a)) :
    Can E (fun a => c a + w (p a) + w (p a)) y := by
  obtain ⟨k, hk⟩ := hw
  exact Can.word (.of_le sy) (cap hp.n k)
    ((sy.and (hp.tendsto.eventually hk)).mono fun _ h => h.1.trans h.2)
    (fun e _ hi => h e hi)

/-- Final read within budget. -/
theorem finish {δ : Type u} {E : Env δ} {w b y i : δ → ℕ}
    (hy : Can E (fun a => w a + (b a + 4*w a)) y)
    (sy : ∀ᶠ a in E.l, (y a).size ≤ w a) (hi : Light E i) :
    Can E (fun a => b a + 8*w a) (fun a => ((y a).testBit (i a)).toNat) := by
  have e := Extends.give E y
  have c := Can.resident (.given E y) ((Le.of_le sy).lift e)
  exact hy.bind (c.testBit (hi.lift e)) (.of_le (Eventually.of_forall fun _ => by omega))
    (.of_le (sy.mono fun _ _ => by omega))

public theorem loop (x : α → ℕ → β) (len : α → ℕ) {w : α → ℕ}
    (bw : RateBound C.l C.n s w)
    (bx : ∀ᶠ a in C.l, ∀ i ≤ len a, (code (x a i)).size ≤ w a)
    (hs : Runs (.rate r) C (fun a => x a 0))
    (hdone : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i : γ → ℕ},
      (∀ᶠ a in D.l, i a ≤ len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs (.rate r) D (fun a => i a = len (p a)))
    (hstep : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i : γ → ℕ},
      (∀ᶠ a in D.l, i a < len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs (.rate r) D (fun a => x (p a) (i a+1)))
    (hr : 0 ≤ r) :
    Runs (.rate (r + 8*s)) C (fun a => x a (len a)) := by
  -- instantiate the step and done hypotheses, with state supplied
  let v (a : α × ℕ) := x a.1 a.2
  let len' a := len a + 1
  have sv : (fiber C len').Small v := by
    obtain ⟨k, hk⟩ := bw.poly
    exact ⟨k, C.eventually_fiber.mpr ((bx.and hk).mono fun _ h _ hi =>
      (h.1 _ (Nat.le_of_lt_succ hi)).trans h.2)⟩
  have sv' : (fiber C len).Small v :=
    sv.filter_mono (inf_le_inf_left _ (principal_mono.mpr
      (fun _ => Nat.lt_succ_of_lt)))
  obtain ⟨e, hi, hv⟩ := available sv
  obtain ⟨d, bd, D⟩ := batch (hdone e (hi.mono fun _ => Nat.le_of_lt_succ) hv)
  obtain ⟨e', hi', hv'⟩ := available sv'
  obtain ⟨n, bn, N⟩ := batch (hstep e' hi' hv')
  obtain ⟨m, bm, I⟩ := service.{u, u} hs
  let b a := max (m a) (max (d a) (n a))
  have bb : RateBound C.l C.n r b :=
    (bm.maximum (bd.maximum bn)).of_le (max_le hr le_rfl)
  have bound : RateBound C.l C.n (r + 8*s) (fun a => b a + 8*w a) := by
    simpa only [Nat.cast_ofNat] using bb.add (bw.nsmul 8)
  apply solve (bw.poly.mono (bx.mono fun _ h => h _ le_rfl)) (bound.of_le (le_max_right ..))

  -- run the loop in a base environment
  intro δ E p hp j hj
  have sx := hp.tendsto.eventually bx
  apply finish _ (sx.mono fun _ h => h _ le_rfl) hj
  apply Can.loop (fun a => len (p a)) (fun a i => code (x (p a) i)) (fun _ _ => 0)
    (Width.of_bound Le.refl sx) (fun _ _ _ _ _ _ => Small.const 0) _ Can.zero
  · intro _ _ _ e _ hi hx _
    have h := (D (hp.lift e) (hi.mono fun _ => Nat.lt_succ_of_le) (access hx)).prop
    apply (h.not.flag_congr (hi.mono fun _ hi => (lt_iff_le_and_ne.trans
      (and_iff_right hi)).symm)).of_le
    exact .of_le (Eventually.of_forall fun _ => by unfold b; omega)
  · intro _ _ _ e _ hi hx _
    have h := N (hp.lift e) hi (access hx)
    refine ⟨(h.assemble (hp.lift e) bw.poly ?_).of_le ?_, Can.zero⟩
    · exact ((e.tendsto.eventually sx).and hi).mono fun _ h => h.1 _ h.2
    · exact .of_le (Eventually.of_forall fun _ => by unfold b; omega)
  · apply ((I.free hp).assemble hp bw.poly (sx.mono fun _ h => h _ (Nat.zero_le _))).of_le
    exact .of_le (Eventually.of_forall fun _ => by unfold b; omega)

end OAI.MathematicalPhysics.NewtonianGravity.NC.Backend.Rate
