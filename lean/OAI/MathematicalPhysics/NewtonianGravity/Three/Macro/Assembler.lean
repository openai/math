module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.MacroCore
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Exec
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate

/-!
# The bit-query assembler (§CC, §CD)

See `Assembler`. We want a procedure predicting tablet plan execution at
*arbitrary* indices, even including shuttling subroutines. Use the reversible
circuit compiler of `Rev.CompilerTheorem`, with the operand-read routines of
the problem implementing oracle gates.

* Replay virtual circuit with space charged only on its local state.
* Translate each gate to a physical plan: fetch two oracle bits (potentially
  unused) to temporary memory; execute; un-fetch.
* Stitch these executions. Fetch is the only operation contracting out to the
  supplied operand-read routines, predicted with memory known as of their call.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro
open CB NC Filter Rev

variable {d : ℕ} {M : Machine} {α : Type} {C : Ctx α} {m : NC.Mode}

namespace Request

attribute [local nc] Public.q Public.n Public.addr Public.prog Public.target Public.base
  Public.bits Public.pad

theorem Public.lift {r : α → Request}
    {β : Type} {D : Ctx β} {p : β → α}
    (pub : Public C r) (e : Ext C D p) :
    Public D (fun a => r (p a)) :=
  ⟨pub.q.lift e, pub.n.lift e, pub.addr.lift e, pub.prog.lift e, pub.target.lift e,
    pub.base.lift e, pub.bits.lift e, pub.pad.lift e⟩

private theorem size_toggle {v i n : ℕ} (h : v.size ≤ n) (hi : i < n) (b : Bool) :
    (toggle v i b).size ≤ n :=
  Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun _ hj =>
    (testBit_toggle_of_ne (hi.trans_le hj).ne' ..).trans (testBit_of_size_le (h.trans hj)))

private theorem xor_toggle (v o i : ℕ) (b : Bool) :
    o ^^^ toggle v i b = toggle (o ^^^ v) i b := by
  cases b <;> simp [toggle, Nat.xor_assoc]

/-! ## Virtual replay

Virtual addresses from zero: answer toggle, work, oracle word. The virtual
answer bit carries the *displacement* from the value on entry and can start
clear; there are only `w` bits through the work area.
-/

section
variable (r : Request)

def w (K : ℕ) : ℕ := K * (r.q + 1) + 1

def suffixWord (K o : ℕ) := o <<< r.w K

def full (K o v : ℕ) := r.suffixWord K o ^^^ v

def next (K o : ℕ) (g : Gate) (v : ℕ) : ℕ :=
  toggle v g.target (g.ctrl (r.full K o v))

abbrev Uses (K : ℕ) (g : Gate) : Prop :=
  g.On (Set.Iio (r.w K)) {i | 0 < i}

variable (P : Compiler M)

def circuit : Rev.Circuit :=
  P.compile r.q r.n r.addr r.prog 0 Nat.succ (fun i => .bit (r.w P.K + i))

theorem length_circuit : (r.circuit P).length = 2 ^ (P.K * (r.q + 1)) := P.length ..

def snap (o i : ℕ) : ℕ :=
  let suff := r.suffixWord P.K o
  suff ^^^ Rev.Circuit.run ((r.circuit P).take i) suff

theorem snap_zero (o : ℕ) : r.snap P o 0 = 0 := by simp [snap]

variable {r P}

theorem uses_gate {i} (hi : i < (r.circuit P).length) :
    r.Uses P.K ((r.circuit P).gate i) := by
  have hc : (r.circuit P).On (Set.Iio (r.w P.K)) {i | 0 < i} :=
    P.on _ _ _ _ _ _ _ (Nat.zero_lt_succ _)
      (fun _ h => ⟨Nat.succ_lt_succ h, Nat.zero_lt_succ _⟩)
      (fun _ _ => Nat.add_pos_left (Nat.zero_lt_succ _) _)
  rw [Rev.Circuit.gate, List.getElem?_eq_getElem hi]
  exact hc _ (List.getElem_mem hi)

theorem snap_succ {i} (hi : i < (r.circuit P).length) (o : ℕ) :
    r.snap P o (i + 1) = r.next P.K o ((r.circuit P).gate i) (r.snap P o i) := by
  rw [Rev.Circuit.gate, List.getElem?_eq_getElem hi]
  simp only [snap, List.take_succ_eq_append_getElem hi, Rev.Circuit.run_append,
    Rev.Circuit.run_cons, Rev.Circuit.run_nil, Gate.act, next, full, Option.getD_some]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, xor_toggle]

theorem size_snap {i} (hi : i ≤ (r.circuit P).length) (o : ℕ) :
    (r.snap P o i).size ≤ r.w P.K := by
  induction i with
  | zero => rw [snap_zero]; simp
  | succ i ih =>
    rw [snap_succ hi]
    exact size_toggle (ih (Nat.le_of_succ_le hi)) (uses_gate hi).1 _

theorem snap_stop {f init o b} (h : r.Good P.K M f init o b) :
    r.snap P o (r.circuit P).length = toggle 0 0 b := by
  let suff := r.suffixWord P.K o
  have e : (r.circuit P).run suff = toggle suff 0 b := by
    refine P.correct h.halts (Nat.succ_injective.injOn) (by simp) ?_ ?_ ?_
    · intro i hi
      simp [suff, suffixWord, Nat.testBit_shiftLeft,
        not_le_of_gt (show i + 1 < r.w P.K from Nat.succ_lt_succ hi)]
    · intro i _
      rintro (h' | ⟨j, hj, e⟩)
      · exact (Nat.add_pos_left (Nat.zero_lt_succ _) i).ne' h'
      · exact (lt_of_lt_of_le (Nat.succ_lt_succ hj) (Nat.le_add_right ..)).ne e
    · simp [suff, suffixWord, Wire.read, Nat.testBit_shiftLeft]
  dsimp only [snap]
  rw [List.take_length, e, xor_toggle, Nat.xor_self]

end

section
variable (P : Compiler M) {K : ℕ} {r : α → Request} {o v : α → ℕ}

@[local nc] theorem runs_w (pub : Public C r) : Runs m C (fun a => (r a).w K) := by
  apply Runs.up
  unfold w; nc

@[local nc] theorem poly_w (pq : C.Poly (fun a => (r a).q)) :
    C.Poly (fun a => (r a).w K) := by
  unfold w; nc

@[local nc] theorem index_circuit (pub : Public C r) (pq : C.Poly (fun a => (r a).q)) :
    Index .nc C (fun a => (r a).circuit P) :=
  P.index pub.q pq pub.n pub.addr pub.prog (.const 0)
    (fun _ _ hi _ => hi.succ)
    (fun e _ hi _ => Wire.runs_bit (((runs_w pub).lift e).add hi))

theorem runs_next (pub : Public C r) (pq : C.Poly (fun a => (r a).q))
    (ho : Runs m C o) {g} (hg : Runs m C g)
    (uses : ∀ᶠ a in C.l, (r a).Uses K (g a))
    (hv : Runs m C v) :
    Runs m C (fun a => (r a).next K (o a) (g a) (v a)) := by
  have pt : C.Poly (fun a => (g a).target) :=
    (poly_w pq).mono (uses.mono fun _ h => Nat.le_of_lt h.1)
  unfold next full suffixWord
  nc

theorem runs_snap {cost rate qRate : ℝ}
    (pub : Public C r) (ho : Runs (.rate cost) C o)
    (alloc : RateBound C.l C.n qRate (fun a => (r a).q))
    (hc : 0 ≤ cost) (budget : cost + (16 * P.K : ℕ) * qRate ≤ rate)
    {i} (hi : Runs .nc C i) (bi : ∀ᶠ a in C.l, i a ≤ ((r a).circuit P).length) :
    Runs (.rate rate) C (fun a => (r a).snap P (o a) (i a)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at budget
  have rw' : RateBound C.l C.n (P.K * qRate) (fun a => (r a).w P.K) :=
    ((alloc.add_zero (.const 1)).nsmul _).add_zero (.const 1)
  refine (Runs.rate_iter (fun a => (r a).snap P (o a)) hi.up rw' ?_ ?_ ?_ ?_ hc).rate_mono budget
  · refine bi.mono fun _ h => (Nat.size_le_size h).trans ?_
    rw [length_circuit, Nat.size_pow]; exact le_rfl
  · exact bi.mono fun _ h _ h' => size_snap (h'.trans h) _
  · simp only [snap_zero]; exact .const 0
  · intro β D k e j hj bj hs
    have bj := (bj.and (e.tendsto.eventually bi)).mono fun _ h => h.1.trans_le h.2
    exact (runs_next (pub.lift e) (e.poly alloc.poly) (ho.lift e)
      (((index_circuit P pub alloc.poly).lift e).gate hj).up (bj.mono fun _ => uses_gate)
      hs.up).congr (bj.mono fun _ h => (snap_succ h _).symm)

end

/-! ## Physical layout and substitution of gates

The physical target bit starts with an arbitrary value, but cannot be a
control; therefore we can ignore its initial value in the simulation.
Physical memory at non-fetch snapshots: low input bits (except the target)
preserved, then workspace of `w-1` bits; above these we reserve the two
temporary bits and then room for fetch's own scratch. Snapshot memory is
thus reconstructed from low bits and virtual replay. It doesn't have to
fit in the rate bound for replay.
-/

section
variable (r : Request)

def temp (K : ℕ) := r.base + K * (r.q + 1)

theorem sep (K) : r.temp K < r.shuttle K := Nat.lt_succ_self _

/-- Place virtual displacement and work. -/
def implant (init v : ℕ) : ℕ :=
  toggle (init ^^^ ((v >>> 1) <<< r.base)) r.target (v.testBit 0)

/-- With two temporary bits above the work. -/
def pack (K init v : ℕ) (x y : Bool) : ℕ :=
  toggle (toggle (r.implant init v) (r.temp K) x) (r.shuttle K) y

def packet (K : ℕ) (s : State d) (v : ℕ) (x y : Bool) : State d :=
  ⟨r.pack K s.mem v x y, s.pose⟩

/-- Physical address for virtual local bit (answer or work). -/
def phys (i : ℕ) := if i = 0 then r.target else r.base + (i - 1)

variable (K init v : ℕ)

theorem implant_zero : r.implant init 0 = init := by simp [implant]

theorem implant_toggle (i : ℕ) (z : Bool) :
    r.implant init (toggle v i z) = toggle (r.implant init v) (r.phys i) z := by
  cases i with
  | zero =>
    have h : (toggle v 0 z) >>> 1 = v >>> 1 :=
      Nat.eq_of_testBit_eq fun j => by simp [Nat.testBit_shiftRight, testBit_toggle]
    rw [implant, h, testBit_toggle_self, ← toggle_xor]
    rfl
  | succ i =>
    have h : (toggle v (i + 1) z) >>> 1 <<< r.base =
        toggle (v >>> 1 <<< r.base) (r.base + i) z := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j ≥ r.base
      · simp [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hj, testBit_toggle,
          show 1 + (j - r.base) = i + 1 ↔ j = r.base + i by omega]
      · simp [Nat.testBit_shiftLeft, hj, testBit_toggle, show j ≠ r.base + i by omega]
    rw [implant, h, xor_toggle, testBit_toggle_of_ne (Nat.zero_ne_add_one _), toggle_comm]
    simp [implant, phys]

theorem pack_toggle (x y : Bool) (i : ℕ) (z : Bool) :
    r.pack K init (toggle v i z) x y = toggle (r.pack K init v x y) (r.phys i) z := by
  rw [pack, pack, implant_toggle, toggle_comm _ (r.phys i), toggle_comm _ (r.phys i)]

end

structure Layout (r : Request) (K : ℕ) (f : Format) (init v : ℕ) : Prop where
  target : r.target < r.base
  clean : init.size ≤ r.base
  room : r.shuttle K < f.width
  fits : v.size ≤ r.w K

namespace Layout

variable {r : Request} {K : ℕ} {f : Format} {init v : ℕ} (h : r.Layout K f init v)
include h

theorem size_implant : (r.implant init v).size ≤ r.temp K := by
  have hb : r.base ≤ r.temp K := Nat.le_add_right ..
  refine size_toggle (Nat.size_le.mpr (Nat.xor_lt_two_pow
    (Nat.size_le.mp (h.clean.trans hb)) ?_)) (h.target.trans_le hb) _
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  have e : r.w K ≤ 1 + (i - r.base) := by
    unfold temp at hi; unfold w; omega
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_of_size_le (h.fits.trans e), Bool.and_false]

theorem allowed (x : Bool) : r.Allowed K init (r.pack K init v x false) := by
  have hb : r.base ≤ r.temp K := Nat.le_add_right ..
  refine ⟨size_toggle (h.size_implant.trans (Nat.le_succ _)) (Nat.lt_succ_self _) _, ?_⟩
  intro i hi hne
  rw [pack, toggle_false, testBit_toggle_of_ne (hi.trans_le hb).ne,
    implant, testBit_toggle_of_ne hne, Nat.testBit_xor, Nat.testBit_shiftLeft,
    decide_eq_false (not_le_of_gt hi), Bool.false_and, Bool.xor_false]

theorem size_pack (x y : Bool) : (r.pack K init v x y).size ≤ f.width :=
  size_toggle ((h.allowed x).1.trans h.room.le) h.room _

theorem left (x y : Bool) : (r.pack K init v x y).testBit (r.temp K) = x := by
  rw [pack, testBit_toggle_of_ne (r.sep K).ne,
    testBit_toggle_self, testBit_of_size_le h.size_implant, Bool.false_xor]

theorem right (x y : Bool) : (r.pack K init v x y).testBit (r.shuttle K) = y := by
  have h0 := testBit_of_size_le (h.allowed x).1
  rw [pack, toggle_false] at h0
  rw [pack, testBit_toggle_self, h0, Bool.false_xor]

theorem phys_lt {i} (hi : i < r.w K) : r.phys i < r.temp K := by
  unfold w at hi
  unfold phys temp
  split
  · exact h.target.trans_le (Nat.le_add_right ..)
  · omega

theorem phys_inj : Function.Injective r.phys := by
  intro i j h'
  have := h.target
  unfold phys at h'
  split_ifs at h' <;> omega

theorem work {i : ℕ} (h0 : 0 < i) (hi : i < r.w K) (x y : Bool) :
    (r.pack K init v x y).testBit (r.phys i) = v.testBit i := by
  have hb : r.base ≤ r.phys i := by rw [phys, ite_eq_right h0.ne']; exact Nat.le_add_right ..
  have lt := h.phys_lt hi
  rw [pack, testBit_toggle_of_ne (lt.trans (r.sep K)).ne, testBit_toggle_of_ne lt.ne,
    implant, testBit_toggle_of_ne (h.target.trans_le hb).ne', Nat.testBit_xor,
    testBit_of_size_le (h.clean.trans hb), Bool.false_xor, Nat.testBit_shiftLeft, decide_eq_true hb,
    Bool.true_and, Nat.testBit_shiftRight, phys, ite_eq_right h0.ne', Nat.add_sub_cancel_left,
    Nat.add_sub_of_le h0]

end Layout

section
variable (r : Request) (K : ℕ)

/-- Oracle address to fetch for a wire. Fetch something even if unused. -/
def ask : Wire → ℕ
  | .const _ => 0
  | .bit i => i - r.w K

def plug (j : ℕ) : Wire → Wire
  | .const b => .const b
  | .bit i => .bit (if i < r.w K then r.phys i else j)

def gate (g : Gate) : Gate :=
  ⟨r.phys g.target, r.plug K (r.temp K) g.x, r.plug K (r.shuttle K) g.y⟩

def reply (o : ℕ) (c : Wire) : Bool := o.testBit (r.ask K c)

end

namespace Layout
variable {r : Request} {K : ℕ} {f : Format} {init v : ℕ} (h : r.Layout K f init v)
include h

theorem fits_temp : r.temp K < f.width := (r.sep K).trans h.room

theorem fits_plug {j} (hj : j < f.width) (c : Wire) : (r.plug K j c).Fits f.width := by
  cases c with
  | const => trivial
  | bit i =>
    rw [plug]; split
    · exact (h.phys_lt ‹_›).trans h.fits_temp
    · exact hj

theorem alias_plug {t j} (ht : t < r.w K) (hj : r.temp K ≤ j) (c : Wire) :
    (r.plug K j c != Wire.bit (r.phys t)) = (c != Wire.bit t) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  cases c with
  | const => simp [plug]
  | bit i =>
    rw [plug]; split
    · simp [h.phys_inj.eq_iff]
    · rename_i hi
      simp [((h.phys_lt ht).trans_le hj).ne', (ht.trans_le (not_lt.mp hi)).ne']

theorem read_plug {o j} {x y : Bool} {c : Wire} (hc : c.On {i | 0 < i})
    (ans : (r.pack K init v x y).testBit j = r.reply K o c) :
    (r.plug K j c).read (r.pack K init v x y) = c.read (r.full K o v) := by
  cases c with
  | const => rfl
  | bit i =>
    rw [plug, Wire.read, Wire.read, full, suffixWord, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hi : i < r.w K
    · rw [ite_eq_left hi, h.work hc hi, decide_eq_false (not_le_of_gt hi),
        Bool.false_and, Bool.false_xor]
    · rw [ite_eq_right hi, ans, testBit_of_size_le (h.fits.trans (not_lt.mp hi)),
        decide_eq_true (not_lt.mp hi), Bool.true_and, Bool.xor_false, reply, ask]

theorem fits_gate {g} (uses : r.Uses K g) : (r.gate K g).Fits f.width :=
  ⟨(h.phys_lt uses.1).trans h.fits_temp, h.fits_plug h.fits_temp _, h.fits_plug h.room _⟩

theorem act_gate {g} (uses : r.Uses K g) (o : ℕ) :
    (r.gate K g).act (r.pack K init v (r.reply K o g.x) (r.reply K o g.y)) =
      r.pack K init (r.next K o g v) (r.reply K o g.x) (r.reply K o g.y) := by
  dsimp only [gate, Gate.act, Gate.ctrl]
  rw [next, pack_toggle, h.alias_plug uses.1 le_rfl, h.alias_plug uses.1 (r.sep K).le]
  rw [h.read_plug uses.2.1 (h.left _ _), h.read_plug uses.2.2 (h.right _ _)]
  rfl

end Layout

/-! ## Assembly -/

section
variable (r : Request) (K : ℕ)

/-- Fetch a single bit. -/
def get (rd : ℕ → Plan d) (i : ℕ) : Plan d :=
  if i < r.bits then fit r.pad .skip (rd i)
  else List.replicate r.pad .skip

/-- Fetch two (using the temporary bit). -/
def fetch (rd : ℕ → Plan d) (g : Gate) : Plan d :=
  r.get rd (r.ask K g.x) ++
  [.gate (.xor (r.temp K) (r.shuttle K))] ++
  [.gate (.xor (r.shuttle K) (r.temp K))] ++
  List.replicate 1 .skip ++
  r.get rd (r.ask K g.y)

def chunk (rd : ℕ → Plan d) (g : Gate) : Plan d :=
  r.fetch K rd g ++ [.gate (r.gate K g)] ++ undo (r.fetch K rd g)

def asm (P : Compiler M) (rd : ℕ → Plan d) : Plan d :=
  sweep (r.circuit P).length (fun i => r.chunk P.K rd ((r.circuit P).gate i))

theorem length_get (rd : ℕ → Plan d) (i) : (r.get rd i).length = r.pad := by
  rw [get]; split <;> simp

theorem length_chunk (rd : ℕ → Plan d) (g) :
    (r.chunk K rd g).length = 4 * r.pad + 7 := by
  simp [chunk, fetch, length_get]; omega

theorem length_asm (P : Compiler M) (rd : ℕ → Plan d) :
    (r.asm P rd).length = 2 ^ (P.K * (r.q + 1)) * (4 * r.pad + 7) := by
  rw [asm, length_sweep (fun _ _ => length_chunk ..), length_circuit]

end

attribute [local nc] runs_w

variable {r : α → Request} {rd : α → ℕ → Plan d} {K : ℕ}

section
variable (pub : Public C r) {g : α → Gate} {c : α → Wire}
include pub

@[local nc] theorem runs_temp : Runs .nc C (fun a => (r a).temp K) := by
  unfold temp; nc

@[local nc] theorem runs_shuttle : Runs .nc C (fun a => (r a).shuttle K) := by
  unfold shuttle; nc

@[local nc] theorem runs_ask (hc : Runs .nc C c) :
    Runs .nc C (fun a => (r a).ask K (c a)) :=
  Wire.runs_elim _ hc (fun _ => .const 0) (fun hi => hi.sub (runs_w pub))

@[local nc] theorem runs_phys {i} (hi : Runs .nc C i) :
    Runs .nc C (fun a => (r a).phys (i a)) := by
  unfold phys; nc

@[local nc] theorem runs_plug {j} (hj : Runs .nc C j) (hc : Runs .nc C c) :
    Runs .nc C (fun a => (r a).plug K (j a) (c a)) := by
  refine Wire.runs_elim (fun a => (r a).plug K (j a)) hc (fun h => Wire.runs_const h) ?_
  intro i hi
  dsimp only [plug]
  nc

@[local nc] theorem runs_gate (hg : Runs .nc C g) :
    Runs .nc C (fun a => (r a).gate K (g a)) := by
  unfold gate; nc

variable (index_rd : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
  ∀ ⦃i : β → ℕ⦄, Runs .nc D i → (∀ᶠ a in D.l, i a < (r (p a)).bits) →
    Index .nc D (fun a => rd (p a) (i a)))
include index_rd

theorem index_get {i} (hi : Runs .nc C i) :
    Index .nc C (fun a => (r a).get (rd a) (i a)) :=
  Index.ite_on (hi.lt pub.bits)
    ((index_rd (Ext.on C _) (hi.on _) C.mem_on).fit (pub.pad.on _) (.const _))
    (.replicate (pub.pad.on _) (.const _))

theorem index_chunk (hg : Runs .nc C g) :
    Index .nc C (fun a => (r a).chunk K (rd a) (g a)) := by
  have hf : Index .nc C (fun a => (r a).fetch K (rd a) (g a)) := by
    have hx := index_get pub index_rd (runs_ask (K := K) pub (Gate.runs_x hg))
    have hy := index_get pub index_rd (runs_ask (K := K) pub (Gate.runs_y hg))
    unfold fetch
    nc
  unfold chunk
  nc

theorem index_asm (P : Compiler M) (pq : C.Poly (fun a => (r a).q)) :
    Index .nc C (fun a => (r a).asm P (rd a)) := by
  have hc := index_circuit P pub pq
  exact index_sweep hc.length (((Runs.const 4).mul pub.pad).add (.const 7))
    fun e _ hi _ => ⟨.of_forall fun _ => length_chunk ..,
      index_chunk (pub.lift e) (fun _ _ _ e' => index_rd (e.trans e')) ((hc.lift e).gate hi)⟩

end

/-! ## Execution -/

/-- A stage of replay. In the loop proof below we calculate snapshot memory
both before and after a gate, from virtual replay at the two indices.
Fetch after the gate (forwards!) need not see the original memory everywhere,
but the changes are all at addresses where the read contract permits it. -/
structure Stage (m : NC.Mode) (C : Ctx α) (f : α → Format)
    (dom : α → Set (Pairs d ℂ)) (r : α → Request) (K : ℕ)
    (rd : α → ℕ → Plan d) (o : α → ℕ) (s : α → State d) (v : α → ℕ) : Prop where
  pub : Public C r
  poly : C.Poly (fun a => (r a).shuttle K)
  oracle : Runs m C o
  state : RunsState m C s
  replay : Runs m C v
  layout : ∀ᶠ a in C.l, (r a).Layout K (f a) (s a).mem (v a)
  valid : ∀ᶠ a in C.l, (s a).In (f a) (dom a)
  bits : ∀ᶠ a in C.l, (o a).size ≤ (r a).bits
  reads : Reads K m C f r rd o dom s

def scene (r : α → Request) (K : ℕ) (s : α → State d) (v : α → ℕ) (x y : α → Bool)
    (a : α) : State d := (r a).packet K (s a) (v a) (x a) (y a)

variable {f : α → Format} {dom : α → Set (Pairs d ℂ)} {s : α → State d} {o v : α → ℕ}

namespace Stage
variable (h : Stage m C f dom r K rd o s v)
include h

theorem inside (x y : α → Bool) :
    ∀ᶠ a in C.l, (scene r K s v x y a).In (f a) (dom a) :=
  (h.layout.and h.valid).mono fun _ hl => ⟨hl.1.size_pack .., hl.2.2⟩

variable {x y : α → Bool}

theorem forecast (hx : Runs m C x) (hy : Runs m C y) :
    RunsState m C (scene r K s v x y) := by
  have pt : C.Poly (fun a => (r a).temp K) :=
    h.poly.mono (.of_forall fun _ => Nat.le_succ _)
  have pb : C.Poly (fun a => (r a).base) :=
    pt.mono (.of_forall fun _ => Nat.le_add_right ..)
  have pi := pb.mono (h.layout.mono fun _ h => h.target.le)
  exact ⟨runs_toggle (runs_toggle
    (runs_toggle (h.state.mem.xor
      ((h.replay.shiftRight (.const 1)).shiftLeft h.pub.base.up pb))
      h.pub.target.up (h.replay.testBit (.const 0)) pi)
    (runs_temp h.pub).up hx pt)
    (runs_shuttle h.pub).up hy h.poly,
    h.state.pose⟩

theorem gate_step {v' x' y'} (h' : Stage m C f dom r K rd o s v')
    (hx : Runs m C x) (hy : Runs m C y) (hx' : Runs m C x') (hy' : Runs m C y')
    {g : α → Gate}
    (ok : ∀ᶠ a in C.l, (g a).Fits (f a).width ∧
      (g a).act ((r a).pack K (s a).mem (v a) (x a) (y a)) =
        (r a).pack K (s a).mem (v' a) (x' a) (y' a)) :
    Exec m C f (fun a => [.gate (g a)]) dom (scene r K s v x y) (scene r K s v' x' y') :=
  Exec.single (h.forecast hx hy) (h'.forecast hx' hy') (.const 0)
    (((h.inside x y).and ok).mono fun _ h => ⟨h.1.1, h.2.1,
      fun z hz => ⟨h.1.2 z hz, h.1.2 z hz, trivial⟩, h.2.2, one_mul _, fun _ => rfl⟩)

theorem exec_get {i} (hi : Runs .nc C i) (hx : Runs m C x) :
    Exec m C f (fun a => (r a).get (rd a) (i a)) dom
      (scene r K s v x (fun _ => false))
      (scene r K s v x (fun a => (o a).testBit (i a))) := by
  have hs := h.forecast hx (.const false)
  refine Exec.ite_on (hi.lt h.pub.bits) ?_ ?_
  · obtain ⟨len, exec⟩ := h.reads (Ext.on C _) (hi.on _) C.mem_on (hs.mem.on _)
      ((h.layout.mono fun _ h => h.allowed _).filter_mono inf_le_left)
    exact exec.pad (h.pub.pad.on _) len
  · refine (Exec.idle (h.pub.pad.on _) (hs.on _)
      ((h.inside ..).filter_mono inf_le_left)).dst ?_
    refine C.eventually_on.mpr (h.bits.mono fun _ h h' => ?_)
    dsimp only [scene]
    rw [testBit_of_size_le (h.trans (not_lt.mp h'))]

variable {g : α → Gate}

theorem exec_fetch (hg : Runs .nc C g) :
    Exec m C f (fun a => (r a).fetch K (rd a) (g a)) dom
      (scene r K s v (fun _ => false) (fun _ => false))
      (scene r K s v (fun a => (r a).reply K (o a) (g a).x)
        (fun a => (r a).reply K (o a) (g a).y)) := by
  have hi := runs_ask (K := K) h.pub (Gate.runs_x hg)
  have hj := runs_ask (K := K) h.pub (Gate.runs_y hg)
  have hx := h.oracle.testBit hi.up
  have hz : Runs m C (fun _ => false) := .const _
  refine Exec.append (Exec.append (Exec.append (Exec.append
    (h.exec_get hi hz)
    (h.gate_step h hz hx hx hx ?_))
    (h.gate_step h hx hx hx hz ?_))
    (Exec.idle (.const 1) (h.forecast hx hz) (h.inside ..)))
    (h.exec_get hj hx)
  · refine h.layout.mono fun a hl => ⟨⟨hl.fits_temp, hl.room, trivial⟩, ?_⟩
    rw [Gate.act_xor ((r a).sep K).ne', hl.right, pack, toggle_comm, toggle_false, pack]
  · refine h.layout.mono fun a hl => ⟨⟨hl.room, hl.fits_temp, trivial⟩, ?_⟩
    rw [Gate.act_xor ((r a).sep K).ne, hl.left, pack, toggle_toggle, pack, toggle_false]

theorem exec_chunk {v'} (h' : Stage m C f dom r K rd o s v')
    (hg : Runs .nc C g)
    (step : ∀ᶠ a in C.l, (r a).Uses K (g a) ∧ v' a = (r a).next K (o a) (g a) (v a)) :
    Exec m C f (fun a => (r a).chunk K (rd a) (g a)) dom
      (scene r K s v (fun _ => false) (fun _ => false))
      (scene r K s v' (fun _ => false) (fun _ => false)) := by
  have hx := h.oracle.testBit (runs_ask (K := K) h.pub (Gate.runs_x hg)).up
  have hy := h.oracle.testBit (runs_ask (K := K) h.pub (Gate.runs_y hg)).up
  refine ((h.exec_fetch hg).append (h.gate_step h' hx hy hx hy ?_)).append
    (h'.exec_fetch hg).rev
  filter_upwards [h.layout, step] with a hl hs
  rw [hs.2]
  exact ⟨hl.fits_gate hs.1, hl.act_gate hs.1 _⟩

end Stage

theorem exec_asm (P : Compiler M) {b : α → Bool} {rate oCost qRate : ℝ}
    (pub : Public C r) (poly : C.Poly (fun a => (r a).base))
    (oracle : Runs (.rate oCost) C o)
    (alloc : RateBound C.l C.n qRate (fun a => (r a).q))
    (hO : 0 ≤ oCost) (hQ : 0 ≤ qRate)
    (budget : oCost + (16 * P.K : ℕ) * qRate ≤ rate)
    (runs : RunsState (.rate rate) C s)
    (ok : ∀ᶠ a in C.l, (s a).In (f a) (dom a) ∧
      (r a).Good P.K M (f a) (s a).mem (o a) (b a))
    (reads : Reads P.K (.rate rate) C f r rd o dom s) :
    Exec (.rate rate) C f (fun a => (r a).asm P (rd a)) dom s
      (fun a => (s a).toggle (r a).target (b a)) := by
  let states (a : α) (i : ℕ) :=
    (r a).packet P.K (s a) ((r a).snap P (o a) i) false false
  have hc := index_circuit P pub alloc.poly
  unfold asm
  refine (Exec.sweep_pos hc.length (((Runs.const 4).mul pub.pad).add (.const 7)) states
    (g := fun a i => (r a).chunk P.K (rd a) (((r a).circuit P).gate i))
    (.of_forall fun a => by rw [length_circuit]; exact Nat.two_pow_pos _) ?_).congr ?_
  · intro β D k e i hi bi
    have ps : C.Poly (fun a => (r a).shuttle P.K) :=
      (poly.add ((IsPoly.const _).mul (alloc.poly.add (IsPoly.const 1)))).add (IsPoly.const 1)
    have ok := e.tendsto.eventually ok
    have stage {j} (hj : Runs .nc D j)
        (bj : ∀ᶠ a in D.l, j a ≤ ((r (k a)).circuit P).length) :
        Stage (.rate rate) D (f ∘ k) (dom ∘ k) (r ∘ k) P.K (rd ∘ k)
          (o ∘ k) (s ∘ k) (fun a => (r (k a)).snap P (o (k a)) (j a)) :=
      ⟨pub.lift e, e.poly ps, (oracle.lift e).rate_mono
          ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hQ)).trans budget),
        runs.lift e,
        runs_snap P (pub.lift e) (oracle.lift e) (e.rate alloc) hO budget hj bj,
        (ok.and bj).mono (fun _ h =>
          ⟨h.1.2.target, h.1.2.clean, h.1.2.room, size_snap h.2 _⟩),
        ok.mp (.of_forall fun _ => And.left),
        ok.mono (fun _ h => h.2.bits),
        fun _ _ _ e' => reads (e.trans e')⟩
    exact ⟨.of_forall fun _ => length_chunk ..,
      (stage hi (bi.mono fun _ => Nat.le_of_lt)).exec_chunk (stage hi.succ bi)
        ((hc.lift e).gate hi)
        (bi.mono fun _ h => ⟨uses_gate h, snap_succ h _⟩)⟩
  · filter_upwards [ok] with a h
    simp only [states, snap_zero, snap_stop h.2, packet, pack, toggle_false,
      implant_toggle, implant_zero, phys, ↓reduceIte, State.toggle, and_self]

end Request

public theorem assemblerTheorem : Rev.CompilerTheorem → AssemblerTheorem := by
  intro h M
  obtain ⟨P⟩ := h M
  exact ⟨{
    K := P.K
    cost := 16 * P.K
    asm := fun r => r.asm P
    length := fun r => r.length_asm P
    index := fun pub pq rd => Request.index_asm pub rd P pq
    exec := Request.exec_asm P
  }⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro
