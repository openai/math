module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.DispatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLExpansion
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Rev.Main
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Universal

noncomputable section

/-!
## Universal circuit layouts (§CL)

A universal machine, clocked and space bounded, interprets gate-bit queries
with program number supplied in the setting. Thus the layout has low-rate
indexed access as required; specialization is immediate.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL
open NC Filter

/-! ### Decoding gates from bit queries -/

def readWire (w : ℕ) (v : ℕ) : Rev.Wire :=
  .ofNumber (v % (2 ^ w + 2))

def readGate (w : ℕ) (bit : ℕ → Bool) : Rev.Gate :=
  ⟨bits w (fun i => bit (2 * i)),
   readWire w (bits (w + 2) fun i => bit (2 * (2 * i) + 1)),
   readWire w (bits (w + 2) fun i => bit (2 * (2 * i + 1) + 1))⟩

def width (w : ℕ) := 4 * (w + 2)

lemma readWireFits (w v : ℕ) : (readWire w v).Fits (2 ^ w) := by
  unfold readWire
  generalize he : v % _ = z
  have hz : z < 2 ^ w + 2 := he ▸ Nat.mod_lt _ (Nat.zero_lt_succ _)
  match z with
  | 0 | 1 => trivial
  | _ + 2 => exact Set.mem_Iio.mpr (Nat.lt_of_add_lt_add_right hz)

lemma readGateFits (w : ℕ) (bit : ℕ → Bool) : (readGate w bit).Fits (2 ^ w) :=
  ⟨Set.mem_Iio.mpr (Nat.size_le.mp (size_bits w (fun i => bit (2 * i)))),
    readWireFits .., readWireFits ..⟩

lemma bits_eq {v w} {bit : ℕ → Bool} (hv : v < 2 ^ w)
    (h : ∀ i < w, bit i = v.testBit i) : bits w bit = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bits]
  split
  · exact h _ ‹_›
  · exact (testBit_of_size_le ((Nat.size_le.mpr hv).trans (le_of_not_gt ‹_›))).symm

lemma readWire_eq {w} {x : Rev.Wire} (hx : x.Fits (2 ^ w))
    {bit : ℕ → Bool} (h : ∀ i < w + 2, bit i = x.number.testBit i) :
    readWire w (bits (w + 2) bit) = x := by
  have hv : x.number < 2 ^ w + 2 := by
    rcases x with ⟨_ | _⟩ | _
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
    · exact Nat.add_lt_add_right hx _
  have hv' : x.number < 2 ^ (w + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos w
    omega
  rw [readWire, bits_eq hv' h, Nat.mod_eq_of_lt hv, Rev.Wire.ofNumber_number]

lemma readGate_eq {w} {g : Rev.Gate} (hg : g.Fits (2 ^ w))
    {bit : ℕ → Bool} (h : ∀ i < width w, bit i = (code g).testBit i) :
    readGate w bit = g := by
  change ∀ i < 4 * (w + 2), bit i = (weave g.target (weave g.x.number g.y.number)).testBit i at h
  apply Rev.Gate.tuple_injective
  simp only [readGate, Rev.Gate.tuple]
  refine congrArg₂ Prod.mk (bits_eq (Set.mem_Iio.mp hg.1) ?_) (congrArg₂ Prod.mk
    (readWire_eq hg.2.1 ?_) (readWire_eq hg.2.2 ?_))
  all_goals
    intro i hi
    rw [h _ (by omega)]
    simp only [testBit_weave_left, testBit_weave_right]

lemma fits_gate {w} {c : Rev.Circuit} (h : c.Fits (2 ^ w)) (i) :
    (c.gate i).Fits (2 ^ w) := by
  unfold Rev.Circuit.gate
  by_cases hi : i < c.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (le_of_not_gt hi)]
    exact ⟨Set.mem_Iio.mpr (Nat.two_pow_pos w), trivial, trivial⟩

lemma padded {c : Rev.Circuit} {len} {g : ℕ → Rev.Gate} (hl : c.length ≤ len)
    (h : ∀ i < len, g i = c.gate i) :
    ∃ m, Rev.Circuit.make len g = c ++ List.replicate m .skip := by
  use len - c.length
  refine List.ext_getElem ?_ ?_
  · rw [Rev.Circuit.length_make, List.length_append, List.length_replicate,
      Nat.add_sub_cancel' hl]
  · intro i hi _
    have hi' := (Rev.Circuit.length_make ..) ▸ hi
    simp only [Rev.Circuit.make, List.getElem_ofFn]
    rw [h i hi', Rev.Circuit.gate]
    by_cases h : i < c.length
    · rw [List.getElem?_eq_getElem h, List.getElem_append_left h]
      rfl
    · rw [List.getElem?_eq_none (le_of_not_gt h), List.getElem_append_right (le_of_not_gt h),
        List.getElem_replicate]
      rfl

/-! ### Interpreting layouts -/

variable {D : Dim} {α : Type} {C : Ctx α}

section
variable (U : Machine) (k : Knobs)

def budget (n : ℕ) := ⌈k.lo 18500 * n⌉₊

def eval (n : ℕ) (s : Setting D) (i j : ℕ) : Bool :=
  U.evalBudget (budget k n) (code (s, i)).testBit (U.init n j s.head.prog)

def interpret (n : ℕ) (s : Setting D) (i : ℕ) :=
  readGate (n ^ 2) (eval U k n s i)

def circuit : Virtual D := fun n s =>
  Rev.Circuit.make (k.virtualLen n) (interpret U k n s)

end

variable {U : Machine} {k : Knobs}

lemma runs_eval (hk : U.evalCost * k.lo 18500 < k.lo 18400)
    {s : α → Setting D} {i j : α → ℕ}
    (hs : Runs .nc C s) (hi : Runs .nc C i) (hj : Runs .nc C j) :
    Runs (.rate (k.lo 18400)) C (fun a => eval U k (C.n a) (s a) (i a) (j a)) := by
  unfold eval budget
  apply Runs.rate_mono (r := 0 + U.evalCost * k.lo 18500) _ (by rw [zero_add]; exact hk.le)
  exact Runs.evalBudget U (by nc) (by nc) (by nc) (by nc) (by nc)
    (.ceil_mul (by positivity)) le_rfl

lemma runs_interpret (hk : U.evalCost * k.lo 18500 < k.lo 18400)
    {s : α → Setting D} {i : α → ℕ} (hs : Runs .nc C s) (hi : Runs .nc C i) :
    Runs (.rate (k.lo 18400)) C (fun a => interpret U k (C.n a) (s a) (i a)) := by
  have he {β : Type} {E : Ctx β} {p : β → α} (e : Ext C E p) {j} (hj : Runs .nc E j) :
      Runs (.rate (k.lo 18400)) E (fun a => eval U k (C.n (p a)) (s (p a)) (i (p a)) (j a)) := by
    simp only [e.n]; exact runs_eval hk (hs.lift e) (hi.lift e) hj
  unfold interpret readGate readWire
  nc

lemma index_circuit (hk : U.evalCost * k.lo 18500 < k.lo 18400)
    {s : α → Setting D} (hs : Runs .nc C s) :
    Index (.rate (k.lo 18400)) C (fun a => circuit U k (C.n a) (s a)) := by
  refine Index.ofFn (k.runs_virtualLen Runs.n IsPoly.self) ?_
  intro _ _ _ e i hi _
  simp only [e.n]
  exact runs_interpret hk (hs.lift e) hi

lemma works {K} (u : U.Universal K)
    (hk : U.evalCost * k.lo 18500 < k.lo 18400) (hk' : K * k.prog < k.lo 18500) :
    VirtualFor k (circuit (D := D) U k) where
  length _ _ := Rev.Circuit.length_make ..
  wires n s _ hg := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact readGateFits ..
  index := index_circuit hk
  specialize := by
    intro α C s c hn inp len fits query
    have hl : C.Small (fun a => k.virtualLen (C.n a)) := k.rate_virtualLen.poly
    let E := C.over _ hl
    have hw : E.Poly (fun a => width ((E.n a) ^ 2)) := by unfold width; nc
    obtain ⟨p, _, space, rate, halt⟩ := (query.over hl).universal_pad u hw
    rw [max_eq_right (by positivity)] at rate
    have hE : Tendsto E.n E.l atTop := hn.comp (Ext.over hl).tendsto
    refine ⟨p, ?_⟩
    filter_upwards [len, fits, C.eventually_over.mp
      (halt.and (rate.eventually_lt_mul hE hk'))] with a hl hf h e
    refine padded hl fun i hi => readGate_eq (fits_gate hf i) fun j hj => ?_
    obtain ⟨halt, small⟩ := h i hi
    have input : code (s a, i) = E.inp (a, i) := congrArg (weave · i) (inp a).symm
    have small' : space (a, i) ≤ budget k (C.n a) :=
      Nat.cast_le.mp (small.le.trans (Nat.le_ceil _))
    rw [eval, e, input]
    exact (halt j hj).evalBudget small'

theorem virtual_of_universal {K} (u : U.Universal K) : VirtualTheorem := by
  intro D
  have h : ∀ᶠ k : Knobs in hierarchy,
      U.evalCost * k.lo 18500 < k.lo 18400 ∧ K * k.prog < k.lo 18500 := by knobs
  exact h.mono fun k h => ⟨circuit U k, works u h.1 h.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL

/-!
## Scheduling by a reversible script with private clock

We package the basic construction of the letter scheduler (§CL). Assume one
reversible circuit per letter for preparing the command (on clean input, its
run must give the command code). Construct the recurrent machine executing
their script; its state is a natural number encoding private clock and bits.

The script and thus the transitions may depend on all the setting words;
the physical implementation of course has to access those words.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL
open NC Mask

variable {A : Type} [Encode A]

open Classical in
def decode (blank : A) (x : ℕ) : A :=
  if h : ∃ a : A, code a = x then h.choose else blank

lemma decode_code (blank a : A) : decode blank (code a) = a := by
  have h : ∃ b : A, code b = code a := ⟨a, rfl⟩
  rw [decode, dite_eq_left h]
  exact Encode.inj h.choose_spec

/-- One instruction: apply a Toffoli gate; emit a fixed letter or one read
from the entering state. -/
abbrev Op (A : Type) := Rev.Gate × Option A

def Op.emit (o : Op A) (blank : A) (x : ℕ) : A :=
  o.2.getD (decode blank x)

inductive Exec (blank : A) : List (Op A) → ℕ → List A → ℕ → Prop
  | nil (x) : Exec blank [] x [] x
  | cons {o : Op A} {x l script y} : Exec blank script (o.1.act x) l y →
      Exec blank (o :: script) x (o.emit blank x :: l) y

namespace Exec

lemma append {blank : A} {x y z s t l m}
    (h : Exec blank s x l y) (h' : Exec blank t y m z) :
    Exec blank (s ++ t) x (l ++ m) z := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact cons (ih h')

lemma quiet (blank : A) (c : Rev.Circuit) (x : ℕ) :
    Exec blank (c.map fun g => (g, some blank)) x (List.replicate c.length blank) (c.run x) := by
  induction c generalizing x with
  | nil => exact nil _
  | cons _ _ ih =>
    rw [List.length_cons, List.replicate_succ, List.map_cons]
    exact cons (ih _)

end Exec

structure Cycle (A : Type) where
  blank : A
  script : List (Op A)
  width : ℕ

namespace Cycle

section

variable (P : Cycle A)

def len := P.script.length

def bound := P.len * 2 ^ P.width

def pack (i y : ℕ) := P.len * y + i

def op (i : ℕ) := P.script[i]?.getD (.skip, none)

def fwd (x : ℕ) :=
  let i := x % P.len
  if x < P.bound then
    P.pack ((i + 1) % P.len) ((P.op i).1.act (x / P.len))
  else x

def bwd (x : ℕ) :=
  let i := x % P.len
  let j := if i = 0 then P.len - 1 else i - 1
  if x < P.bound then P.pack j ((P.op j).1.act (x / P.len)) else x

def loop : Recurrent A where
  fwd := P.fwd
  bwd := P.bwd
  emit x :=
    if x < P.bound then (P.op (x % P.len)).emit P.blank (x / P.len)
    else decode P.blank (x - P.bound)
  sample a := P.bound + code a

structure Good : Prop where
  pos : 0 < P.len
  fits : ∀ o ∈ P.script, o.1.target < P.width

end

omit [Encode A] in
lemma pack_zero (P : Cycle A) : P.pack 0 0 = 0 := by simp only [pack, mul_zero, add_zero]

variable {P : Cycle A}

section
omit [Encode A]

lemma pack_mod {i} (hi : i < P.len) (y : ℕ) : P.pack i y % P.len = i :=
  (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hi)

lemma pack_div {i} (hi : i < P.len) (y : ℕ) : P.pack i y / P.len = y := by
  rw [pack, Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.add_zero]

lemma pack_lt {i y} (hi : i < P.len) (hy : y < 2 ^ P.width) : P.pack i y < P.bound := by
  rw [bound, mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hi), pack_div hi]
  exact hy

lemma fwd_pack {i y} (hi : i < P.len) (hy : y < 2 ^ P.width) :
    P.fwd (P.pack i y) = P.pack ((i + 1) % P.len) ((P.op i).1.act y) := by
  simp only [fwd, pack_mod hi, pack_div hi, ite_eq_left (pack_lt hi hy)]

lemma act_lt (g : Rev.Gate) {y w} (ht : g.target < w) (hy : y < 2 ^ w) : g.act y < 2 ^ w := by
  unfold Rev.Gate.act Rev.toggle
  cases g.ctrl y
  · exact hy
  · exact Nat.xor_lt_two_pow hy (Nat.pow_lt_pow_right (by decide) ht)

lemma Good.act_lt (h : P.Good) {i y} (hi : i < P.len) (hy : y < 2 ^ P.width) :
    (P.op i).1.act y < 2 ^ P.width := by
  apply Cycle.act_lt _ (h.fits _ _) hy
  rw [op, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

lemma roll {i} (hi : i < P.len) :
    (if (i + 1) % P.len = 0 then P.len - 1 else (i + 1) % P.len - 1) = i := by
  rcases (show i + 1 ≤ P.len from hi).eq_or_lt with h | h
  · rw [← h, Nat.mod_self, ite_eq_left rfl, Nat.add_sub_cancel]
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]

lemma bwd_pack {i y} (hi : i < P.len) (hy : y < 2 ^ P.width) :
    P.bwd (P.pack ((i + 1) % P.len) y) = P.pack i ((P.op i).1.act y) := by
  have hj := Nat.mod_lt (i + 1) (Nat.zero_lt_of_lt hi)
  simp only [bwd, pack_mod hj, pack_div hj, roll hi, ite_eq_left (pack_lt hj hy)]

lemma pack_exists {x} (hp : 0 < P.len) (hx : x < P.bound) :
    ∃ i y, i < P.len ∧ y < 2 ^ P.width ∧ P.pack i y = x := by
  refine ⟨_, _, Nat.mod_lt x hp, ?_, Nat.div_add_mod x P.len⟩
  exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; exact hx)

lemma prev {j} (hj : j < P.len) :
    ∃ i < P.len, (i + 1) % P.len = j := by
  cases j with
  | zero =>
    refine ⟨P.len - 1, Nat.pred_lt hj.ne', ?_⟩
    rw [Nat.sub_add_cancel hj, Nat.mod_self]
  | succ j => exact ⟨j, Nat.lt_of_succ_lt hj, Nat.mod_eq_of_lt hj⟩

lemma Good.forward (h : P.Good) (x : ℕ) :
    (P.fwd x < P.bound ∨ P.fwd x = x) ∧ P.bwd (P.fwd x) = x := by
  by_cases hx : x < P.bound
  · obtain ⟨i, y, hi, hy, rfl⟩ := pack_exists h.pos hx
    rw [fwd_pack hi hy, bwd_pack hi (h.act_lt hi hy), Rev.Gate.act_act]
    exact ⟨.inl (pack_lt (Nat.mod_lt _ h.pos) (h.act_lt hi hy)), rfl⟩
  · simp [fwd, bwd, hx]

lemma Good.backward (h : P.Good) (x : ℕ) :
    (P.bwd x < P.bound ∨ P.bwd x = x) ∧ P.fwd (P.bwd x) = x := by
  by_cases hx : x < P.bound
  · obtain ⟨j, y, hj, hy, rfl⟩ := pack_exists h.pos hx
    obtain ⟨i, hi, rfl⟩ := prev hj
    rw [bwd_pack hi hy, fwd_pack hi (h.act_lt hi hy), Rev.Gate.act_act]
    exact ⟨.inl (pack_lt hi (h.act_lt hi hy)), rfl⟩
  · simp [fwd, bwd, hx]

end

lemma Good.ok (h : P.Good) {cap} (hc : ∀ a : A, (P.bound + code a).size ≤ cap) :
    P.loop.OK cap := by
  have aux {x y : ℕ} (hy : y < P.bound ∨ y = x) (hx : x.size ≤ cap) : y.size ≤ cap := by
    rcases hy with hy | rfl
    · exact (Nat.size_le_size (hy.le.trans (Nat.le_add_right ..))).trans (hc P.blank)
    · exact hx
  exact {
    size_fwd := fun _ hx => aux (h.forward _).1 hx
    size_bwd := fun _ hx => aux (h.backward _).1 hx
    bwd_fwd := fun _ _ => (h.forward _).2
    fwd_bwd := fun _ _ => (h.backward _).2
    size_sample := hc
    emit_sample := fun a => by
      dsimp only [loop]
      rw [ite_eq_right (Nat.le_add_right ..).not_gt, Nat.add_sub_cancel_left, decode_code]
  }

lemma emit_pack {i y} (hi : i < P.len) (hy : y < 2 ^ P.width) :
    P.loop.emit (P.pack i y) = (P.op i).emit P.blank y := by
  dsimp only [loop]
  rw [ite_eq_left (pack_lt hi hy), pack_mod hi, pack_div hi]

lemma suffix (h : P.Good) {i s x l y}
    (hs : P.script.drop i = s) (hi : i ≤ P.len)
    (he : Exec P.blank s x l y) (hx : x < 2 ^ P.width) :
    P.loop.Trace (P.pack (i % P.len) x) l (P.pack 0 y) := by
  induction he generalizing i with
  | nil =>
    rw [hi.antisymm (List.drop_eq_nil_iff.mp hs), Nat.mod_self]
    exact Recurrent.trace_nil.mpr rfl
  | @cons o x l s y _ ih =>
    have hil : i < P.len := lt_of_not_ge fun h => by
      rw [List.drop_eq_nil_of_le h] at hs
      cases hs
    rw [List.drop_eq_getElem_cons hil] at hs
    obtain ⟨eo, hs⟩ := List.cons.inj hs
    have : P.op i = o := by rw [op, List.getElem?_eq_getElem hil, eo]; rfl
    rw [← this] at ih ⊢
    rw [Nat.mod_eq_of_lt hil, Recurrent.trace_cons, emit_pack hil hx]
    rw [show P.loop.fwd = P.fwd from rfl, fwd_pack hil hx]
    exact ⟨rfl, ih hs hil (h.act_lt hil hx)⟩

lemma Good.trace (h : P.Good) {l} (he : Exec P.blank P.script 0 l 0) : P.loop.Trace 0 l 0 := by
  simpa only [Nat.zero_mod, pack_zero] using
    suffix h List.drop_zero (Nat.zero_le _) he (Nat.two_pow_pos _)

end Cycle

/-! ### Letter programs -/

/-- Frame implementing a letter whose preparation circuit is `c`. -/
def window (blank : A) (c : Rev.Circuit) : List (Op A) :=
  c.map (fun g => (g, some blank)) ++ [(.skip, none)] ++
    c.reverse.map (fun g => (g, some blank))

/-- `cs`: sequence of preparation circuits. -/
def schedule (blank hatch : A) (width : ℕ) (cs : List Rev.Circuit) : Cycle A where
  blank := blank
  script := (.skip, some hatch) :: cs.flatMap (window blank)
  width := width

section
variable {k : Knobs} {n width : ℕ} {c : Rev.Circuit} {cs : List Rev.Circuit}

omit [Encode A] in
lemma window_length (blank : A) (hc : c.length = k.flank n) :
    (window blank c).length = k.frameLen n := by
  simp only [window, List.length_append, List.length_map, List.length_singleton,
    List.length_reverse, hc]
  rfl

lemma window_exec (blank : A) {a} (hc : c.length = k.flank n) (hr : c.run 0 = code a) :
    Exec blank (window blank c) 0 (k.frame n blank a) 0 := by
  have hend := Exec.quiet blank c.reverse (c.run 0)
  rw [List.length_reverse, Rev.Circuit.run_reverse_run] at hend
  have hmid : Exec blank [(.skip, none)] (c.run 0) [a] (c.run 0) := by
    have h : Op.emit (.skip, none) blank (c.run 0) = a := by rw [hr]; exact decode_code ..
    exact h ▸ Exec.cons (Exec.nil _)
  rw [Knobs.frame, ← hc]
  exact ((Exec.quiet blank c 0).append hmid).append hend

lemma schedule_exec (blank hatch : A) (width : ℕ) {w : List A}
    (hl : ∀ c ∈ cs, c.length = k.flank n)
    (hr : List.Forall₂ (fun c : Rev.Circuit => fun a => c.run 0 = code a) cs w) :
    Exec blank (schedule blank hatch width cs).script 0
      (hatch :: w.flatMap (k.frame n blank)) 0 := by
  unfold schedule
  suffices Exec blank (cs.flatMap (window blank)) 0 (w.flatMap (k.frame n blank)) 0 from
    Exec.cons (o := (.skip, some hatch)) this
  induction hr with
  | nil => exact .nil _
  | cons h _ ih =>
    exact (window_exec blank (hl _ List.mem_cons_self) h).append
      (ih fun _ hm => hl _ (List.mem_cons_of_mem _ hm))

omit [Encode A] in
lemma schedule_length (blank hatch : A) (width : ℕ)
    (hl : ∀ c ∈ cs, c.length = k.flank n) :
    (schedule blank hatch width cs).len = cs.length * k.frameLen n + 1 :=
  congrArg (· + 1) (UniformBlocks.length (fun _ h => window_length blank (hl _ h)))

omit [Encode A] in
lemma schedule_good (blank hatch : A) (hw : 0 < width)
    (ht : ∀ c ∈ cs, ∀ g : Rev.Gate, g ∈ c → g.target < width) :
    (schedule blank hatch width cs).Good := by
  refine ⟨Nat.zero_lt_succ _, ?_⟩
  unfold schedule
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · exact hw
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp ho
  rcases List.mem_append.mp hm with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨_, hg, rfl⟩ := List.mem_map.mp m
      exact ht c hc _ hg
    · obtain rfl := List.mem_singleton.mp m
      exact hw
  · obtain ⟨_, hg, rfl⟩ := List.mem_map.mp m
    exact ht c hc _ (List.mem_reverse.mp hg)

lemma schedule_emit (blank hatch : A) (width : ℕ) (cs : List Rev.Circuit) :
    (schedule blank hatch width cs).loop.emit 0 = hatch := by
  let P := schedule blank hatch width cs
  change P.loop.emit _ = _
  rw [← P.pack_zero, Cycle.emit_pack (Nat.zero_lt_succ _) (Nat.two_pow_pos _)]
  rfl

end

/-! ### Letter preparation with ordinary bit queries -/

/-- Fixed parameters of one instance of the scheduler. -/
structure Device (A : Type) [Encode A] where
  k : Knobs
  blank : A
  hatch : A
  t : ℕ
  bound (a : A) : (code a).size ≤ t
  M : Machine
  comp : Rev.Compiler M

namespace Device

variable (d : Device A) {D : Dim}

def space (n : ℕ) := ⌈d.k.lo 17500 * n⌉₊
def work (n : ℕ) := d.comp.K * (d.space n + 1)
def width (n : ℕ) := d.t + d.work n + 1

/-- One output bit j of the letter at position i. -/
def bit (n : ℕ) (s : Setting D) (i j : ℕ) : Rev.Circuit :=
  d.comp.compile (d.space n) n j s.head.microcode j (d.t + ·)
    (fun b => .const ((code (s, i)).testBit b))

def raw (n : ℕ) (s : Setting D) (i : ℕ) : Rev.Circuit :=
  (List.range d.t).flatMap (d.bit n s i)

def prep (n : ℕ) (s : Setting D) (i : ℕ) : Rev.Circuit :=
  fit (d.k.flank n) .skip (d.raw n s i)

def plan (n : ℕ) (s : Setting D) : Cycle A :=
  schedule d.blank d.hatch (d.width n) ((List.range (d.k.slots n)).map (d.prep n s))

def run : Sequencer D A := fun n s => (d.plan n s).loop

lemma raw_length (n) (s : Setting D) (i) : (d.raw n s i).length = d.t * 2 ^ (d.work n) := by
  have u : UniformBlocks (List.range d.t) (d.bit n s i) (2 ^ (d.work n)) :=
    fun _ _ => d.comp.length ..
  exact u.length.trans (by rw [List.length_range])

lemma prep_length (n) (s : Setting D) (i) : (d.prep n s i).length = d.k.flank n :=
  length_fit ..

lemma lengths (n) (s : Setting D) :
    ∀ c ∈ (List.range (d.k.slots n)).map (d.prep n s), c.length = d.k.flank n := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact d.prep_length ..

lemma plan_length (n) (s : Setting D) :
    (d.plan n s).len = d.k.slots n * d.k.frameLen n + 1 :=
  (schedule_length _ _ _ (d.lengths _ _)).trans (by rw [List.length_map, List.length_range])

lemma prep_targets (n) (s : Setting D) (i) :
    ∀ g ∈ d.prep n s i, g.target < d.width n := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp
      (List.mem_of_mem_take (l := (List.range d.t).flatMap _) hg)
    have h : (d.bit n s i j).On (Set.Iio (d.width n)) Set.univ := by
      apply d.comp.on
      · exact Set.mem_Iio.mpr <| (List.mem_range.mp hj).trans_le
          ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      · exact fun _ h => ⟨Set.mem_Iio.mpr
          ((Nat.add_lt_add_left h _).trans (Nat.lt_succ_self _)), trivial⟩
      · exact fun _ _ => trivial
    exact (h _ hg).1
  · obtain rfl := (List.mem_replicate.mp hg).2
    exact Nat.zero_lt_succ _

lemma plan_good (n) (s : Setting D) : (d.plan n s).Good := by
  apply schedule_good _ _ (Nat.zero_lt_succ _)
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact d.prep_targets n s i

/-- Correctness of all relevant calls at a position. -/
def Correct (n : ℕ) (s : Setting D) (i : ℕ) (a : A) : Prop :=
  ∀ j < d.t, d.M.Halts (code (s, i)).testBit (d.space n) Set.univ
    (d.M.init n j s.head.microcode) ((code a).testBit j)

variable {n i : ℕ} {s : Setting D} {a : A}

lemma bit_run (h : d.Correct n s i a) {j} (hj : j < d.t) :
    let f := (code a).testBit
    (d.bit n s i j).run (bits j f) = bits (j + 1) f := by
  intro f
  trans Rev.toggle (bits j f) j (f j)
  · apply d.comp.correct (h _ hj)
    · exact fun _ _ _ _ => Nat.add_left_cancel
    · exact fun _ _ => (hj.trans_le (Nat.le_add_right ..)).ne
    · exact fun _ _ =>
        testBit_of_size_le ((size_bits ..).trans (hj.le.trans (Nat.le_add_right ..)))
    · exact fun _ _ => trivial
    · exact fun _ _ => rfl
  · apply Nat.eq_of_testBit_eq
    intro b
    rw [Rev.testBit_toggle, testBit_bits, testBit_bits]
    rcases lt_trichotomy b j with e | rfl | e
    · simp [e, e.ne, e.trans (Nat.lt_succ_self _)]
    · simp
    · simp [e.ne', e.not_gt, Nat.not_lt_of_ge e]

lemma raw_run (h : d.Correct n s i a) : (d.raw n s i).run 0 = code a := by
  have calcBits (j) (hj : j ≤ d.t) :
      Rev.Circuit.run ((List.range j).flatMap (d.bit n s i)) 0 = bits j (code a).testBit := by
    induction j with
    | zero =>
      exact Nat.eq_of_testBit_eq (by intro b; rw [testBit_bits]; simp)
    | succ j ih =>
      rw [List.range_succ, List.flatMap_append, Rev.Circuit.run_append,
        ih (Nat.le_of_succ_le hj), List.flatMap_singleton]
      exact d.bit_run h hj
  rw [raw, calcBits _ le_rfl]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_bits]
  split
  · rfl
  · exact (testBit_of_size_le ((d.bound _).trans (le_of_not_gt ‹_›))).symm

lemma prep_run (hw : d.t * 2 ^ (d.work n) ≤ d.k.flank n)
    (h : d.Correct n s i a) : (d.prep n s i).run 0 = code a := by
  have hl : (d.raw n s i).length ≤ d.k.flank n := (d.raw_length ..).trans_le hw
  rw [prep, fit_of_le hl, Rev.Circuit.run_append, d.raw_run h]
  suffices ∀ j, Rev.Circuit.run (List.replicate j .skip) (code a) = code a from this _
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ]; exact ih

lemma trace (hw : d.t * 2 ^ (d.work n) ≤ d.k.flank n)
    (w : List A) (hl : w.length = d.k.slots n)
    (h : ∀ i (hi : i < w.length), d.Correct n s i w[i]) :
    (d.run n s).Trace 0 (d.hatch :: w.flatMap (d.k.frame n d.blank)) 0 := by
  apply (d.plan_good n s).trace
  refine schedule_exec _ _ _ (d.lengths n s) ?_
  rw [List.forall₂_map_left_iff, List.forall₂_iff_get]
  refine ⟨by rw [List.length_range, hl], fun i _ hi => ?_⟩
  rw [List.get_eq_getElem, List.getElem_range]
  exact d.prep_run hw (h i hi)

/-! ### Capacity -/

open Filter

lemma rate_space {α : Type*} {l : Filter α} {n : α → ℕ} :
    RateBound l n (d.k.lo 17500) (fun x => d.space (n x)) :=
  .ceil_mul (by positivity)

lemma rate_work {α : Type*} {l : Filter α} {n : α → ℕ} :
    RateBound l n (d.comp.K * d.k.lo 17500) (fun x => d.work (n x)) :=
  (d.rate_space.add_zero (.const 1)).nsmul _

lemma rate_width {α : Type*} {l : Filter α} {n : α → ℕ} :
    RateBound l n (d.comp.K * d.k.lo 17500) (fun x => d.width (n x)) := by
  unfold width
  simpa only [zero_add] using
    ((RateBound.const d.t).add (d.rate_work (l := l) (n := n))).add_zero (.const 1)

lemma eventually_preps (hk : d.comp.K * d.k.lo 17500 < d.k.pad / 2) :
    ∀ᶠ n : ℕ in atTop, d.t * 2 ^ (d.work n) ≤ d.k.flank n := by
  have hr := (RateBound.const d.t.size).size_mul
    (d.rate_work (l := atTop) (n := id)).size_two_pow
  rw [zero_add] at hr
  refine (hr.eventually_lt_exp tendsto_id hk).mono fun n hn => ?_
  exact Nat.cast_le.mp (hn.le.trans (d.k.flank_ge n))

lemma eventually_ok (D : Dim)
    (hk : (d.k.symRate + d.k.sch / 2) + d.k.pad / 2 + d.comp.K * d.k.lo 17500 < d.k.mem) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Setting D) c, ⌈d.k.mem * n⌉₊ ≤ c → (d.run n s).OK c := by
  let prod n := d.k.slots n * d.k.frameLen n + 1
  let size n := prod n * 2 ^ (d.width n) + 2 ^ d.t
  have hr : RateBound atTop id
      ((d.k.symRate + d.k.sch / 2) + d.k.pad / 2 + d.comp.K * d.k.lo 17500)
      (fun n => (size n).size) :=
    (((d.k.rate_slots.size_mul d.k.rate_frameLen).size_add
      ((RateBound.const _).of_le (by positivity))).size_mul d.rate_width.size_two_pow).size_add
      ((RateBound.const _).of_le (by positivity))
  refine (hr.eventually_lt_mul tendsto_id hk).mono fun n hn s c hc =>
    (d.plan_good n s).ok fun a => ?_
  have h : (d.plan n s).bound + code a ≤ size n := by
    rw [Cycle.bound, d.plan_length]
    exact Nat.add_le_add_left (Nat.size_le.mp (d.bound a)).le _
  exact (Nat.size_le_size h).trans ((Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _))).trans hc)

end Device
end OAI.MathematicalPhysics.NewtonianGravity.Three.CL

/-!
## The sequencer (§CL.1)

Compile bit-query algorithms for indexing a letter schedule into the
protected memory machine, as in `Cycle`. We verify NC access to the
machine. Using a universal interpreter allows us to specialize it
to any such schedule by fixing a field to a constant (the program).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL
open Mask NC Filter

variable {A : Type} [Encode A] {α : Type} {C : Ctx α}

/-! ### Access to the recurrent machine -/

lemma decode_eq_iff (b : A) (v : ℕ) (a : A) :
    decode b v = a ↔ code a = v ∨ (¬(∃ w : A, code w = v) ∧ b = a) := by
  by_cases h : ∃ w : A, code w = v
  · obtain ⟨w, rfl⟩ := h
    rw [decode_code, Encode.inj.eq_iff]
    exact ⟨fun e => .inl e.symm, fun
      | .inl e => e.symm
      | .inr h => (h.1 ⟨_, rfl⟩).elim⟩
  · rw [decode, dite_eq_right h, and_iff_right h, or_iff_right (show code a ≠ v from fun e => h ⟨_, e⟩)]

@[local nc] lemma runs_decode [Finite A] {b : α → A} {v : α → ℕ} (hb : Runs .nc C b)
    (hv : Runs .nc C v) : Runs .nc C (fun x => decode (b x) (v x)) := by
  refine Runs.finite_of_eq fun a => ?_
  have exists_code : Runs .nc C (fun x => ∃ a : A, code a = v x) :=
    Runs.finite_exists (q := fun a x => code a = v x) (by nc)
  simp only [decode_eq_iff]
  nc

namespace Cycle

variable {P : α → Cycle A}

/-- All we need is indexed access to the script and a short tape. -/
structure Fast (C : Ctx α) (P : α → Cycle A) : Prop where
  good (x) : (P x).Good
  script : Index .nc C (fun x => (P x).script)
  blank : Runs .nc C (fun x => (P x).blank)
  width : Runs .nc C (fun x => (P x).width)
  poly : C.Poly (fun x => (P x).width)

lemma Fast.lift (h : Fast C P) {β : Type} {E : Ctx β} {p} (e : Ext C E p) :
    Fast E (fun x => P (p x)) :=
  ⟨fun _ => h.good _, h.script.lift e, h.blank.lift e, h.width.lift e, e.poly h.poly⟩

@[local nc] lemma runs_len (h : Fast C P) :
    Runs .nc C (fun x => (P x).len) := h.script.length

@[local nc] lemma runs_bound (h : Fast C P) :
    Runs .nc C (fun x => (P x).bound) := by
  unfold bound; nc [h.width, h.poly]

variable {i x : α → ℕ}

@[local nc] lemma runs_op (h : Fast C P) (hi : Runs .nc C i) :
    Runs .nc C (fun a => (P a).op (i a)) := by
  unfold op; nc [h.script.getElem? hi]

omit [Encode A] in
lemma Good.target {P : Cycle A} (h : P.Good) (i) :
    (P.op i).1.target ≤ P.width := by
  by_cases hi : i < P.script.length
  · rw [op, List.getElem?_eq_getElem hi]
    exact (h.fits _ (List.getElem_mem hi)).le
  · rw [op, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

@[local nc 2000] lemma runs_act (h : Fast C P) (hi : Runs .nc C i) (hx : Runs .nc C x) :
    Runs .nc C (fun a => ((P a).op (i a)).1.act (x a)) :=
  Rev.Gate.runs_act (runs_op h hi).fst hx
    (h.poly.mono (Eventually.of_forall fun a => (h.good a).target _))

lemma runs_fwd (h : Fast C P) (hx : Runs .nc C x) :
    Runs .nc C (fun a => (P a).fwd (x a)) := by
  unfold fwd pack; nc

lemma runs_bwd (h : Fast C P) (hx : Runs .nc C x) :
    Runs .nc C (fun a => (P a).bwd (x a)) := by
  unfold bwd pack; nc

lemma runs_emit [Finite A] (h : Fast C P) (hx : Runs .nc C x) :
    Runs .nc C (fun a => (P a).loop.emit (x a)) := by
  simp only [loop, Op.emit]; nc [h.blank]

lemma Fast.easy [Finite A] (h : Fast C P) : Recurrent.Easy C (fun a => (P a).loop) where
  fwd _ _ _ e _ hx := runs_fwd (h.lift e) hx
  bwd _ _ _ e _ hx := runs_bwd (h.lift e) hx
  emit _ _ _ e _ hx := runs_emit (h.lift e) hx
  sample _ _ _ e _ hx := (runs_bound (h.lift e)).add hx.encode

end Cycle

/-! ### Indexing the script -/

@[local nc] lemma index_window (blank : A) {c : α → Rev.Circuit} (hc : Index .nc C c) :
    Index .nc C (fun x => window blank (c x)) := by
  unfold window; nc

variable {D : Dim}

namespace Device

variable (d : Device A) {n i j : α → ℕ} {s : α → Setting D}

@[local nc] lemma runs_space (hn : Runs .nc C n) :
    Runs .nc C (fun x => d.space (n x)) := by
  unfold space; nc

@[local nc] lemma poly_space (hn : C.Poly n) :
    C.Poly (fun x => d.space (n x)) := hn.trans d.rate_space.poly

@[local nc] lemma runs_work (hn : Runs .nc C n) :
    Runs .nc C (fun x => d.work (n x)) := by
  unfold work; nc

@[local nc] lemma poly_work (hn : C.Poly n) :
    C.Poly (fun x => d.work (n x)) := hn.trans d.rate_work.poly

lemma index_bit (hn : Runs .nc C n) (hp : C.Poly n)
    (hs : Runs .nc C s) (hi : Runs .nc C i) (hj : Runs .nc C j) :
    Index .nc C (fun x => d.bit (n x) (s x) (i x) (j x)) := by
  unfold bit
  apply d.comp.index <;> nc

lemma index_raw (hn : Runs .nc C n) (hp : C.Poly n)
    (hs : Runs .nc C s) (hi : Runs .nc C i) :
    Index .nc C (fun x => d.raw (n x) (s x) (i x)) := by
  have hw : Runs .nc C (fun x => 2 ^ d.work (n x)) := by nc
  refine Index.flatMap_nc (by nc) hw (Eventually.of_forall fun _ _ _ => d.comp.length ..) ?_
  exact fun e _ hj _ => d.index_bit (hn.lift e) (e.poly hp) (hs.lift e) (hi.lift e) hj

@[local nc] lemma index_prep (hn : Runs .nc C n) (hp : C.Poly n)
    (hs : Runs .nc C s) (hi : Runs .nc C i) :
    Index .nc C (fun x => d.prep (n x) (s x) (i x)) :=
  (d.index_raw hn hp hs hi).fit (by nc) (.const _)

lemma fast (hs : Runs .nc C s) : Cycle.Fast C (fun x => d.plan (C.n x) (s x)) where
  good _ := d.plan_good ..
  script := by
    simp only [plan, schedule, List.flatMap_map]
    apply Index.cons (.const _)
    refine Index.flatMap_nc (by nc) (d.k.runs_frameLen Runs.n IsPoly.self)
      (Eventually.of_forall fun _ _ _ => window_length _ (d.prep_length ..)) ?_
    nc
  blank := .const _
  width := by simp only [plan, schedule, width]; nc
  poly := d.rate_width.poly

/-! ### Installing the microcode -/

lemma code_exists {K} (hu : d.M.Universal K) (hk : K * d.k.symRate < d.k.lo 17500)
    (hn : Tendsto C.n C.l atTop) (hs : ∀ x, C.inp x = code (s x))
    {w : α → List A} (h : Index (.rate d.k.symRate) C w) :
    ∃ σ, ∀ᶠ x in C.l, (s x).head.microcode = σ →
      ∀ i (hi : i < (w x).length), d.Correct (C.n x) (s x) i (w x)[i] := by
  let E := C.over _ h.length.small
  have hw : Runs (.rate d.k.symRate) E (fun a => (w a.1)[a.2]?.getD d.blank) :=
    h.over.getD (.const _)
  obtain ⟨σ, _, space, rate, halt⟩ := hw.universal_pad hu (IsPoly.const d.t)
  rw [max_eq_right (by positivity)] at rate
  have hE : Tendsto E.n E.l atTop := hn.comp (Ext.over h.length.small).tendsto
  refine ⟨σ, ?_⟩
  filter_upwards [C.eventually_over.mp (halt.and (rate.eventually_lt_mul hE hk))]
    with x hx e i hi j hj
  obtain ⟨halt, small⟩ := hx i hi
  have small' : space (x, i) ≤ d.space (C.n x) :=
    Nat.cast_le.mp (small.le.trans (Nat.le_ceil _))
  have inp : E.inp (x, i) = code (s x, i) := congrArg (weave · i) (hs x)
  rw [List.getElem?_eq_getElem hi, inp] at halt
  rw [e]
  exact (halt j hj).mono small' (Set.subset_univ _)

lemma works (D : Dim) [Finite A] {K} (hu : d.M.Universal K)
    (hk : K * d.k.symRate < d.k.lo 17500)
    (hpad : d.comp.K * d.k.lo 17500 < d.k.pad / 2)
    (hmem : (d.k.symRate + d.k.sch / 2) + d.k.pad / 2 + d.comp.K * d.k.lo 17500 < d.k.mem) :
    SequencerFor d.k d.blank d.hatch (d.run (D := D)) where
  easy hs := (d.fast hs).easy
  ok := d.eventually_ok D hmem
  emit _ _ := schedule_emit ..
  specialize valid w index := by
    let ok : ℕ × Setting D → Prop := fun a => a.2.Fits d.k a.1 ∧ valid a.1 a.2
    let l := comap Prod.fst atTop ⊓ principal {a | ok a}
    have ho : ∀ᶠ a in l, ok a :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)
    let C : Ctx (ℕ × Setting D) :=
      ⟨Prod.fst, l, fun a => code a.2, Setting.poly (ho.mono fun _ h => h.1)⟩
    have hn : Tendsto C.n C.l atTop := tendsto_comap.mono_left inf_le_left
    have hw := index hn (s := Prod.snd) Runs.inp ho
    obtain ⟨σ, hσ⟩ := d.code_exists hu hk hn (s := Prod.snd) (fun _ => rfl) hw
    refine ⟨σ, ?_⟩
    filter_upwards [eventually_comap.mp (eventually_inf_principal.mp hσ),
      d.eventually_preps hpad] with n h h' s fs vs e hl
    exact d.trace h' (w n s) hl (h (n, s) rfl ⟨fs, vs⟩ e)

end Device

theorem sequencer_of_compilers (compiler : Rev.CompilerTheorem)
    {M : Machine} {K} (hu : M.Universal K) :
    SequencerTheorem := by
  intro D A _ _ blank hatch
  obtain ⟨comp⟩ := compiler M
  have : ∃ t, ∀ a : A, (code a).size ≤ t :=
    (Set.finite_range (fun a : A => (code a).size)).bddAbove.imp fun _ h a =>
      h (Set.mem_range_self a)
  obtain ⟨t, ht⟩ := this
  have : ∀ᶠ k : Knobs in hierarchy, K * k.symRate < k.lo 17500 ∧
      comp.K * k.lo 17500 < k.pad / 2 ∧
      (k.symRate + k.sch / 2) + k.pad / 2 + comp.K * k.lo 17500 < k.mem := by knobs
  refine this.mono fun k hk => ?_
  let d : Device A := ⟨k, blank, hatch, t, ht, M, comp⟩
  exact ⟨d.run, d.works D hu hk.1 hk.2.1 hk.2.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL

/-!
## Dispatching protected schedules (§CL)

Combining the virtual computer and sequencer with gate and letter schedules.
No matter which layouts were ultimately chosen for those expansions (as long
as they meet the cost bounds), their composition with the virtual computer
has low-rate indexed access. Thus it can be requested of the sequencer simply
by installing a constant microcode.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

/-! ### Request lists -/

namespace CL
namespace PacketLayout

variable {d : ℕ} {P : PacketLayout d}

theorem Good.small (hP : P.Good) (n : ℕ) (c : Rev.Circuit) (extra : ℕ) :
    ∀ g ∈ P.plan n c extra, g.Small := by
  intro g hg
  rw [plan, List.mem_append, List.mem_flatMap, List.mem_replicate] at hg
  rcases hg with ⟨b, -, h⟩ | ⟨-, rfl⟩
  · exact hP.small_packet _ _ _ h
  · exact VGate.small_idle

theorem ceil_pad {r : ℝ} (hr : r ≤ 1) (n : ℕ) :
    2 ^ ⌈r * n⌉₊ ≤ (2 : ℕ) ^ n :=
  Nat.pow_le_pow_right (by decide) (Nat.ceil_le.mpr
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hr))

theorem Good.pads (hP : P.Good) {k : Knobs} (hk : k.prog < k.symRate) :
    ∀ᶠ n in atTop, ∀ c : Rev.Circuit, c.length = k.virtualLen n →
      (P.plan n c (P.extra k n)).length = k.pulses n := by
  have hw : RateBound atTop id 0 (fun n => (P.width n).size) :=
    (Polylog.rate ((IsPoly.self.add (.const 2)).pow P.degree)).size_two_pow
  have h := k.rate_virtualLen.size_mul hw
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_exp tendsto_id hk] with n hn
  have hm := Nat.cast_le.mp (hn.le.trans (k.pulses_ge n))
  intro c hc
  rw [hP.length, hc, extra]
  exact Nat.add_sub_cancel' hm

end PacketLayout
end CL

/-! ### Extracting boundary states -/

namespace Mask.Recurrent

variable {A B : Type} {R : Recurrent A} {x y cap : ℕ}

theorem Trace.blocks {w : List B} {f : B → List A}
    (h : R.Trace x (w.flatMap f) y) (ok : R.OK cap) (hx : x.size ≤ cap) :
    ∃ s : ℕ → ℕ, (∀ i, (s i).size ≤ cap) ∧ s 0 = x ∧ s w.length = y ∧
      ∀ i, ∀ hi : i < w.length, R.Trace (s i) (f w[i]) (s (i + 1)) := by
  induction w generalizing x with
  | nil =>
    exact ⟨fun _ => x, fun _ => hx, rfl, trace_nil.mp h,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons b w ih =>
    obtain ⟨z, h₀, h'⟩ := trace_append.mp h
    obtain ⟨s, hsize, rfl, hy, hstep⟩ := ih h' (h₀.valid ok hx)
    refine ⟨(fun | 0 => x | i + 1 => s i), ?_, rfl, hy, ?_⟩
    · rintro (_ | i)
      · exact hx
      · exact hsize i
    · rintro (_ | i) hi
      · exact h₀
      · exact hstep i (Nat.lt_of_succ_lt_succ hi)

end Mask.Recurrent

namespace CL
open Mask

variable {D : Dim} {d : ℕ} {k : Knobs} {F : CH.Compiler d}

/-- Letters to issue (converted to commands). -/
def issue (F : CH.Compiler d) (n : ℕ) (pl : List (VGate d)) : List (Cmd d) :=
  (pl.zipIdx.flatMap fun gi => F n gi.2 gi.1).map Cmd.letter

def Ready (k : Knobs) (n : ℕ) (pl : List (VGate d)) : Prop :=
  pl.length = k.pulses n ∧ ∀ g ∈ pl, g.Small

theorem Ready.valid {n : ℕ} {pl : List (VGate d)} (h : Ready k n pl) {gi}
    (hm : gi ∈ pl.zipIdx) : gi.2 < k.pulses n ∧ gi.1.Small := by
  rcases gi with ⟨g, i⟩
  obtain ⟨_, hi, hg⟩ := List.mem_zipIdx hm
  rw [zero_add, h.1] at hi
  rw [hg]
  exact ⟨hi, h.2 _ (List.getElem_mem _)⟩

theorem blocks_issue (hf : F.Easy k) :
    ∀ᶠ n in atTop, ∀ pl, Ready k n pl →
      UniformBlocks pl.zipIdx (fun gi => F n gi.2 gi.1) (k.letters n) :=
  hf.length.mono fun _ h _ hr _ hgi => h _ _ (hr.valid hgi).1 (hr.valid hgi).2

theorem length_issue (hf : F.Easy k) :
    ∀ᶠ n in atTop, ∀ pl, Ready k n pl → (issue F n pl).length = k.slots n := by
  filter_upwards [blocks_issue hf] with n hn pl hr
  rw [issue, List.length_map, (hn _ hr).length, List.length_zipIdx, hr.1]
  rfl

theorem dispatched_of_trace {n : ℕ} {R : Recurrent (Cmd d)} {pl : List (VGate d)}
    (ok : R.OK ⌈k.mem * n⌉₊)
    (hr : Ready k n pl)
    (ht : R.Trace 0 (.hatch :: (issue F n pl).flatMap (k.frame n Cmd.blank)) 0) :
    Dispatched k n F R pl := by
  obtain ⟨he, ht⟩ := Recurrent.trace_cons.mp ht
  rw [issue, List.flatMap_map, List.flatMap_assoc] at ht
  have hz : Nat.size 0 ≤ ⌈k.mem * n⌉₊ := by rw [Nat.size_zero]; exact Nat.zero_le _
  obtain ⟨s, hsize, hstart, hstop, hgate⟩ := ht.blocks ok (ok.size_fwd hz)
  rw [List.length_zipIdx] at hstop
  have mk (i) (hi : i < pl.length) :
      ∃ w : Spell k n R (F n i pl[i]), w.state 0 = s i ∧
        w.state (F n i pl[i]).length = s (i + 1) := by
    have h := hgate i (by rwa [List.length_zipIdx])
    simp only [List.getElem_zipIdx, zero_add] at h
    obtain ⟨t, hr, h₀, h₁, hletter⟩ := h.blocks ok (hsize i)
    exact ⟨⟨t, hr, hletter⟩, h₀, h₁⟩
  exact ⟨hr.1, hr.2, he, ⟨⟨s, hsize, hstart, hstop, fun i hi => (mk i hi).choose,
    fun i hi => (mk i hi).choose_spec.1, fun i hi => (mk i hi).choose_spec.2⟩⟩⟩

/-! ### Combining layout algorithms -/

variable {P : PacketLayout d} {V : Virtual D}

noncomputable def plan (k : Knobs) (P : PacketLayout d) (V : Virtual D) (n : ℕ) (s : Setting D) :=
  P.plan n (V n s) (P.extra k n)

lemma index {α : Type} {C : Ctx α} {s : α → Setting D}
    (hk : k.lo 18400 < k.symRate) (hp : P.Good) (hf : F.Easy k) (hv : VirtualFor k V)
    (hn : Tendsto C.n C.l atTop) (hs : Runs .nc C s)
    (hr : ∀ᶠ x in C.l, Ready k (C.n x) (plan k P V (C.n x) (s x))) :
    Index (.rate k.symRate) C
      (fun x => issue F (C.n x) (plan k P V (C.n x) (s x))) := by
  have hw : Runs .nc C (fun a => P.width (C.n a)) := by
    unfold PacketLayout.width
    nc [show C.Poly (fun a => (C.n a).size) from IsPoly.self.size]
  have hip : Index (.rate k.symRate) C (fun a => plan k P V (C.n a) (s a)) := by
    unfold plan PacketLayout.plan PacketLayout.extra
    refine Index.append ?_ (by nc)
    apply ((hv.index hs).rate_mono hk.le).flatMap_nc hw
      (Eventually.of_forall fun _ _ _ => hp.length_packet ..)
    intro _ E p e g hg _
    simp only [e.n]
    exact hp.index_packet (by rw [← funext e.n]; exact hn.comp e.tendsto) hg
  refine Index.map ?_ fun _ _ h _ => h.finite Cmd.letter
  apply (hip.zipIdx (.const 0)).flatMap_nc (k.runs_letters Runs.n IsPoly.self)
    (((hn.eventually (blocks_issue hf)).and hr).mono fun _ h => h.1 _ h.2)
  intro _ E p e gi hgi hm
  simp only [e.n]
  refine hf.index (by rw [← funext e.n]; exact hn.comp e.tendsto) hgi.snd hgi.fst ?_
  rw [← funext e.n]
  exact (e.tendsto.eventually hr).mono fun a h => h.valid (hm a)

public theorem dispatchTheorem : DispatchTheorem := by
  have : ∀ᶠ k in hierarchy, k.prog < k.symRate ∧ k.lo 18400 < k.symRate := by knobs
  filter_upwards [this] with k hk D d V P F R hv hp hf hR
  have hr : ∀ᶠ n in atTop, ∀ s, Ready k n (plan k P V n s) :=
    (hp.pads hk.1).mono fun _ h _ => ⟨h _ (hv.length ..), hp.small _ _ _⟩
  let w := fun n s => issue F n (plan k P V n s)
  obtain ⟨σ, hσ⟩ := hR.specialize (fun _ _ => True) w (fun hn hs _ =>
    index hk.2 hp hf hv hn hs ((hn.eventually hr).mono fun _ h => h _))
  use σ
  filter_upwards [hr, hσ, hR.ok, length_issue hf] with n hpl run ok len s fit hmicro
  exact ⟨(hv.length n s).le.trans (PacketLayout.ceil_pad (k.lo_le_one _) _),
    (Nat.sub_le ..).trans (PacketLayout.ceil_pad (k.lo_le_one _) _),
    dispatched_of_trace (ok s _ le_rfl) (hpl s)
      (run s fit trivial hmicro (len _ (hpl s)))⟩

end CL
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Conclusion -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL
open NC

public theorem virtualTheorem : VirtualTheorem := by
  obtain ⟨_, _, u⟩ := Machine.exists_universal
  exact virtual_of_universal u

public theorem sequencerTheorem : SequencerTheorem := by
  obtain ⟨_, _, u⟩ := Machine.exists_universal
  exact sequencer_of_compilers Rev.compilerTheorem u

public theorem expansionTheorem : ExpansionTheorem := by
  obtain ⟨_, _, u⟩ := Machine.exists_universal
  exact expansion_of_compilers Rev.compilerTheorem u

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL
