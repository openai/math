module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
public import OAI.MathematicalPhysics.NewtonianGravity.Wide
public import OAI.MathematicalPhysics.NewtonianGravity.CircuitNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
import OAI.MathematicalPhysics.NewtonianGravity.Three.GridNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

/-!
# Circuit expansion budget (§T.2, (iii) step 3; §CL.1)

The encounter accepts *expanded* reversible circuits, in a Toffoli basis
(which suffices for bounded arity reversible gates, by the local decomposition
in `Rev.Bounded`). Here we detail how ordinary bit queries fit the budget.

* `QueryService k ζ` for clean rate budget ζ. Any ordinary bit algorithm below
  some positive rate is served by a block of gates, with the wiring as a parameter.
  This is uniform in the input-validity specification. E.g., the algorithm could
  be a subroutine called on many inputs at varying points in the virtual calculation.
  Work bits can be reused throughout.
* `VirtualFor` implies we can use such blocks, in the following sense. Reserve
  *positive* exponent also for the number of operations before expansion. Assign
  each operation one block (ordinary gates can simply include
  padding), and pad total operation count too. Critical property: for a given
  position, with the position available as operand, we can index the corresponding
  block within budget. Then a single program code suffices for the resulting expanded
  layout. In particular this works for a pre-expansion layout of polynomial length
  with cheap indexing. See `VirtualFor.select`.
  The count and temporal allocation do not depend on measured bits.

This is for the processor as a programmable resource. Its high-level uses (which
circuits to apply, which queries, where the clean bits come from, what the wiring is)
are up to the application.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC
namespace CL

/-- Reserved pre-expansion operation count. -/
def operations (k : Knobs) (n : ℕ) : ℕ := 2 ^ ⌈k.prog / 2 * n⌉₊

/-- Wiring a bit query (operands as constants and/or tape & bus bits;
and target and scratch addresses). -/
structure Wiring where
  target : ℕ
  work : ℕ → ℕ
  read : ℕ → Rev.Wire

/-- A valid call, with the desired operand string `inp` available by wires in
state `s`. The first `addr` wires give the low bits (zeros beyond length). -/
structure Wiring.Valid (w : Wiring) (scratch addr s inp : ℕ) : Prop where
  inj : Set.InjOn w.work (Set.Iio scratch)
  separate : ∀ i < scratch, w.target ≠ w.work i
  clean : ∀ i < scratch, s.testBit (w.work i) = false
  safe : ∀ i < addr, (w.read i).On (insert w.target (w.work '' Set.Iio scratch))ᶜ
  input : ∀ i < addr, (w.read i).read s = inp.testBit i

structure QueryService (k : Knobs) (ζ : ℝ) where
  rate : ℝ
  pos : 0 < rate
  /-- Answer scratch count. -/
  scratch : ℕ → ℕ
  /-- Operand wiring size. -/
  addr : ℕ → ℕ
  /-- Length per block. -/
  width : ℕ → ℕ
  /-- Block by size, algorithm code and wiring. -/
  block : ℕ → ℕ → Wiring → Rev.Circuit
  grows : Tendsto width atTop atTop
  length (n p w) : (block n p w).length = width n
  /-- Budget: scratch fits any preassigned positive clean rate; even multiplying
  block length by reserved operation count stays in the layout length budget. -/
  budget : ∀ᶠ n in atTop,
    (scratch n : ℝ) ≤ ζ * n ∧ operations k n * width n ≤ k.virtualLen n ∧
    1 ≤ width n ∧ addr n ≤ width n
  sizes {α : Type} (C : Ctx α) :
    Runs .nc C (fun a => (scratch (C.n a), addr (C.n a), width (C.n a)))
  /-- In particular the footprint uses only mutable targets if those are chosen
  as the work and target addresses. -/
  on (n p : ℕ) (w : Wiring) {dst src : Set ℕ}
      (ht : w.target ∈ dst)
      (hw : ∀ i < scratch n, w.work i ∈ dst ∩ src)
      (hr : ∀ i < addr n, (w.read i).On src) :
    (block n p w).On dst src
  /-- Algorithm indexing code `p` is a parameter of the circuit blueprint
  (typically a constant). Wiring can use the higher allowed rate if desired. -/
  index {α : Type} {C : Ctx α} {p : α → ℕ} {w : α → Wiring} {m : Mode}
      (hp : Runs .nc C p)
      (ht : Runs m C (fun a => (w a).target))
      (hw : Each m C (fun a => scratch (C.n a)) (fun a => (w a).work))
      (hr : Each m C (fun a => addr (C.n a)) (fun a => (w a).read)) :
    Index m C (fun a => block (C.n a) (p a) (w a))
  /-- Any ordinary bit algorithm within budget is served by some code.

  The guarantee applies if the call is well wired (including clean scratch and
  the operand) and the machine returns a bit within the space allowance. Then this
  block of gates XORs the bit into its target and restores everything else.
  As usual leave slack (take a rate strictly below the allowance) when using this.
  -/
  serves (M : Machine) :
    ∃ p, ∀ᶠ n : ℕ in atTop, ∀ (input : ℕ) b,
      M.Halts input.testBit ⌈rate * n⌉₊ Set.univ (M.init n 0 0) b →
      ∀ w s, Wiring.Valid w (scratch n) (addr n) s input →
        (block n p w).run s = Rev.toggle s w.target b

def ExpansionTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : Knobs) (ζ r : ℝ), 0 < r →
    C * r < min ζ (k.prog / 2) → ∃ q : QueryService k ζ, q.rate = r

namespace ServiceConstruction

private def space (q : ℚ) (n : ℕ) := ⌈(q : ℝ) * n⌉₊

private def scratch (q : ℚ) (K n : ℕ) := K * (space q n + 1)

variable {q : ℚ} {k : Knobs} {ζ : ℝ}

private lemma budget (K : ℕ) (hp : 0 < (q : ℝ))
    (hq : (K : ℝ) * q < min ζ (k.prog / 2)) :
    ∀ᶠ n in atTop,
      (scratch q K n : ℝ) ≤ ζ * n ∧ operations k n * 2 ^ scratch q K n ≤ k.virtualLen n := by
  have hs : RateBound atTop id ((K : ℝ) * q) (scratch q K) :=
    ((RateBound.ceil_mul hp.le).add_zero (.const 1)).nsmul K
  have hc : RateBound atTop id (k.prog / 2) (fun n => (operations k n).size) :=
    (RateBound.ceil_mul (by positivity)).size_two_pow
  obtain ⟨ltζ, lt⟩ := lt_min_iff.mp hq
  have lt' : k.prog / 2 + (K : ℝ) * q < k.prog :=
    (add_lt_add_right lt _).trans_eq (add_halves _)
  filter_upwards [hs.eventually_lt_mul tendsto_id ltζ,
    (hc.size_mul hs.size_two_pow).eventually_lt_exp tendsto_id lt'] with n h h'
  exact ⟨h.le, Nat.cast_le.mp (h'.le.trans (k.virtualLen_ge n))⟩

variable {U : Machine}

private def block (c : Rev.Compiler U) (q : ℚ) (n p : ℕ) (w : Wiring) :=
  c.compile (space q n) n 0 p w.target w.work w.read

private lemma serves (c : Rev.Compiler U) {D : ℕ} (u : U.Universal D)
    {r : ℝ} (hr : 0 ≤ r) (hq : D * r < (q : ℝ)) (M : Machine) :
    ∃ p, ∀ᶠ n : ℕ in atTop, ∀ (input : ℕ) b,
      M.Halts input.testBit ⌈r * n⌉₊ Set.univ (M.init n 0 0) b →
      ∀ w s, Wiring.Valid w (scratch q c.K n) (2 ^ space q n) s input →
        (block c q n p w).run s = Rev.toggle s w.target b := by
  obtain ⟨p, d, hu⟩ := u M
  refine ⟨p, ?_⟩
  have b : RateBound atTop id r (fun n => ⌈r * n⌉₊) := RateBound.ceil_mul hr
  have hb := (b.nsmul D).add_zero (RateBound.const d)
  filter_upwards [hb.eventually_lt_mul tendsto_id hq] with n small input b halt w s hw
  have hh := hu _ _ _ _ _ _ halt
  exact c.correct (hh.mono (Nat.cast_le.mp (small.le.trans (Nat.le_ceil _))) (Set.subset_univ _))
    hw.inj hw.separate hw.clean hw.safe hw.input

end ServiceConstruction

open ServiceConstruction in
theorem expansion_of_compilers (compiler : Rev.CompilerTheorem)
    {U : Machine} {D} (u : U.Universal D) : ExpansionTheorem := by
  obtain ⟨c⟩ := compiler U
  refine ⟨(c.K : ℝ) * D + 1, by positivity, ?_⟩
  intro k ζ r hr h
  have hc : 0 < (c.K : ℝ) := Nat.cast_pos.mpr c.pos
  have hrD : (D : ℝ) * r < min ζ (k.prog / 2) / c.K := by
    rw [lt_div_iff₀' hc, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right (lt_add_one _) hr).trans h
  obtain ⟨q, hr', hq⟩ := exists_rat_btwn hrD
  rw [lt_div_iff₀' hc] at hq
  have hp := lt_of_le_of_lt (by positivity) hr'
  exact ⟨{
    rate := (r : ℝ)
    pos := hr
    scratch := scratch q c.K
    addr := fun n => 2 ^ space q n
    width := fun n => 2 ^ scratch q c.K n
    block := block c q
    grows := tendsto_atTop_mono (f := space q) (fun n =>
        le_trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ c.pos))
          Nat.lt_two_pow_self.le)
      (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp))
    length := fun _ _ _ => c.length ..
    budget := (budget c.K hp hq).mono fun _ h =>
      ⟨h.1, h.2, Nat.two_pow_pos _, Nat.pow_le_pow_right (by decide)
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ c.pos))⟩
    sizes := by intros; unfold scratch space; nc
    on := by intro _ _ _ _ _ ht hw hr; exact c.on _ _ _ _ _ _ _ ht hw hr
    index := by
      intro _ C _ _ _ hp ht hw hr
      exact c.index (by unfold space; nc) (by unfold space; nc) .n (.const _) hp ht hw hr
    serves := serves c u hr.le hr'
  }, rfl⟩

/-! ## Layout assembly -/

lemma runs_operations (k : Knobs) {α : Type} (C : Ctx α) :
    Runs .nc C (fun a => operations k (C.n a)) := by
  unfold operations; nc

/-- The operation budget absorbs any polynomial-length layout. -/
lemma operations_poly (k : Knobs) {α : Type} {C : Ctx α} (hn : Tendsto C.n C.l atTop)
    {count : α → ℕ} (h : C.Poly count) :
    ∀ᶠ a in C.l, count a ≤ operations k (C.n a) := by
  have hp : 0 < k.prog / 2 := by positivity
  filter_upwards [h.size_polylog.rate.eventually_lt_exp hn hp] with a ha
  exact Nat.cast_le.mp (ha.le.trans (Knobs.exp_le_pad ..))

open Rev.Bounded

/--
Pre-expansion instruction: ordinary bounded gate (`call = none`, also for
padding), or call of one of a fixed number of bit algorithms (`call = some i`).
Unused fields of the other kind can just be dummies.

Bounded gates here have fixed arities `u` (bits to permute) and `v`
(read-only controls); may include identity bits and constant controls.
-/
structure Instruction (u v a : ℕ) where
  addr : Fin u → ℕ
  ctrl : Fin v → Rev.Wire
  gate : Table u v
  call : Option (Fin a)
  wiring : Wiring

variable {u v a : ℕ}

namespace Instruction

/- For bounded gates, find a residue class of wire addresses not touched at all.
Borrow u+v+1 mutable bits there as *dirty* scratch. -/

variable (i : Instruction u v a)

def cell : Fin u ⊕ Fin v → ℕ := Sum.elim i.addr (fun j => code (i.ctrl j) - 2)

theorem exists_spare :
    ∃ r < u + v + 1, ¬∃ j, i.cell j % (u + v + 1) = r := by
  let f j : Fin (u + v + 1) := ⟨_, Nat.mod_lt (i.cell j) (Nat.succ_pos _)⟩
  by_contra! h
  have hf : Function.Surjective f := fun r =>
    (h _ r.isLt).imp fun _ he => Fin.ext he
  have := Fintype.card_le_of_surjective _ hf
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  exact (Nat.not_succ_le_self _) this

def spare := Nat.find i.exists_spare

def layout : Layout u v := ⟨i.addr, i.ctrl, fun j => i.spare + (u + v + 1) * j⟩

private lemma spare_lt : i.spare < u + v + 1 :=
  (Nat.find_spec i.exists_spare).1

private lemma borrowed (j t) : i.layout.scratch t ≠ i.cell j := by
  intro h
  apply (Nat.find_spec i.exists_spare).2
  refine ⟨j, ?_⟩
  rw [← h]
  exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt i.spare_lt)

private lemma borrowed_lt (t) (ht : t ≤ u + v) : i.layout.scratch t < (u + v + 1) ^ 2 := by
  rw [sq, Nat.mul_succ, add_comm]
  exact Nat.add_lt_add_of_lt_of_le i.spare_lt (Nat.mul_le_mul_left _ ht)

private lemma ok (hinj : Function.Injective i.addr)
    (hc : ∀ j, (i.ctrl j).On (Set.range i.addr)ᶜ) :
    i.layout.OK where
  inj := hinj
  borrowed := fun _ _ _ _ he =>
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel he)
  other t _ j := i.borrowed (.inl j) t
  ctrl j := by
    change (i.ctrl j).On _
    have hj := hc j
    cases h : i.ctrl j with
    | const => trivial
    | bit x =>
      rw [h] at hj
      rintro (h' | ⟨t, _, he⟩)
      · exact hj h'
      · have : i.cell (.inr j) = x := by
          change code (i.ctrl j) - 2 = _
          rw [h]
          exact Nat.add_sub_cancel ..
        exact i.borrowed (.inr j) t (he.trans this.symm)

end Instruction

namespace QueryService

variable {κ : Knobs} {ζ : ℝ} (q : QueryService κ ζ)

/-- Well-formed instruction (for indicated number of mutable bits).
Only concerns wiring/addresses here; *separate*
`Wiring.Valid` hypothesis when a query answer matters. -/
structure Legal (n bits : ℕ) (i : Instruction u v a) : Prop where
  gate : i.call = none →
    Function.Injective i.addr ∧
    (∀ j, (i.ctrl j).On (Set.range i.addr)ᶜ) ∧
    (∀ j, i.addr j < bits) ∧ (∀ j, (i.ctrl j).Fits (2 ^ (n ^ 2)))
  query : i.call ≠ none →
    i.wiring.target < bits ∧ (∀ j < q.scratch n, i.wiring.work j < bits) ∧
    (∀ j < q.addr n, (i.wiring.read j).Fits (2 ^ (n ^ 2)))

variable {α : Type}

/-- Indexability of an instruction at a given rate (all fields, including unused).
For wiring fields, indexing by address suffices. -/
structure Readable (r : ℝ) (C : Ctx α) (i : α → Instruction u v a) : Prop where
  call : Runs (.rate r) C (fun x => (i x).call)
  addr (j) : Runs (.rate r) C (fun x => (i x).addr j)
  ctrl (j) : Runs (.rate r) C (fun x => (i x).ctrl j)
  gate (g) : Runs (.rate r) C (fun x => (i x).gate = g)
  target : Runs (.rate r) C (fun x => (i x).wiring.target)
  work : Each (.rate r) C (fun x => q.scratch (C.n x)) (fun x => (i x).wiring.work)
  read : Each (.rate r) C (fun x => q.addr (C.n x)) (fun x => (i x).wiring.read)

variable (codes : Fin a → ℕ)

/-- Block implementing a single instruction with chosen algorithm codes.
(Separate selector argument convenient for indexing.) -/
def blockAt (n : ℕ) (i : Instruction u v a) : Option (Fin a) → Rev.Circuit
  | none => fit (q.width n) .skip (compile i.layout i.gate)
  | some j => q.block n (codes j) i.wiring

/-- Instruction expansion. -/
def emit (n : ℕ) (i : Instruction u v a) : Rev.Circuit :=
  q.blockAt codes n i i.call

/-- Expand whole circuit. -/
def expand (n : ℕ) (f : ℕ → Instruction u v a) : Rev.Circuit :=
  (List.range (operations κ n)).flatMap fun j => q.emit codes n (f j)

theorem emit_length (n : ℕ) (i : Instruction u v a) :
    (q.emit codes n i).length = q.width n := by
  unfold emit
  cases i.call
  · exact length_fit ..
  · exact q.length ..

/-- Query: the block as promised. Thus when choosing codes by `serves`,
XORs and restores scratch on valid inputs. -/
theorem emit_call (n : ℕ) (i : Instruction u v a) {j} (h : i.call = some j) :
    q.emit codes n i = q.block n (codes j) i.wiring := by
  rw [emit, h]; rfl

private lemma as_gate {n : ℕ} (hw : bound u v ≤ q.width n) (i : Instruction u v a)
    (h : i.call = none) :
    ∃ m, q.emit codes n i = compile i.layout i.gate ++ List.replicate m .skip := by
  rw [emit, h]
  exact ⟨_, fit_of_le (by rwa [length_compile])⟩

/-- Ordinary gate: permutation and footprint as requested, all strings. -/
theorem emit_gate :
    ∀ᶠ n in atTop, ∀ bits (i : Instruction u v a),
      q.Legal n bits i → i.call = none → i.layout.Implements (q.emit codes n i) i.gate := by
  filter_upwards [q.grows.eventually (eventually_ge_atTop (bound u v))] with n hw bits i hi h
  have run_skip m s : Rev.Circuit.run (List.replicate m .skip) s = s := by
    induction m with
    | zero => rfl
    | succ m ih => rwa [List.replicate_succ, Rev.Circuit.run_cons, Rev.Gate.act_skip]
  obtain ⟨hinj, hc, _⟩ := hi.gate h
  have hg := compile_implements _ i.gate (i.ok hinj hc)
  obtain ⟨m, he⟩ := q.as_gate codes hw i h
  rw [he]
  constructor
  · intro s; rw [Rev.Circuit.run_append, run_skip]; exact hg.output _
  · intro s j hj; rw [Rev.Circuit.run_append, run_skip]; exact hg.rest _ j hj

private lemma emit_on {n bits} (hw : bound u v ≤ q.width n) (hb : (u + v + 1) ^ 2 ≤ bits)
    (hb' : bits ≤ 2 ^ (n ^ 2)) (i : Instruction u v a) (hi : q.Legal n bits i) :
    (q.emit codes n i).On (Set.Iio bits) (Set.Iio (2 ^ (n ^ 2))) := by
  have both {j} (hj : j < bits) : j ∈ Set.Iio bits ∩ Set.Iio (2 ^ (n ^ 2)) :=
    ⟨hj, hj.trans_le hb'⟩
  cases h : i.call with
  | some j =>
    obtain ⟨ht, hwork, hread⟩ := hi.query (by rw [h]; nofun)
    rw [q.emit_call codes n i h]
    exact q.on _ _ _ ht (fun j hj => both (hwork j hj)) hread
  | none =>
    obtain ⟨_, _, ha, hc⟩ := hi.gate h
    obtain ⟨m, he⟩ := q.as_gate codes hw i h
    rw [he]
    refine (compile_on _ _ ⟨fun j => both (ha j),
      fun j hj => both ((i.borrowed_lt j hj).trans_le hb), hc⟩).append ?_
    intro g hg
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hg
    exact ⟨lt_of_lt_of_le (by positivity) hb, trivial, trivial⟩

variable {C : Ctx α} {r : ℝ}

private lemma runs_spare {i : α → Instruction u v a} (hi : q.Readable r C i) :
    Runs (.rate r) C (fun x => (i x).spare) := by
  have hc (j) : Runs (.rate r) C (fun x => (i x).cell j) := by
    cases j with
    | inl j => exact hi.addr j
    | inr j => exact (hi.ctrl j).encode.sub (.const 2)
  refine Runs.of_least (p := fun x t => ¬∃ j, (i x).cell j % (u + v + 1) = t)
    (.const (u + v + 1)) (.const _) ?_ ?_
  · intro _ _ _ e _ ht _
    exact (Runs.finite_exists (fun j =>
      (((hc j).lift e).mod (.const _)).eq ht.up)).not
  · refine Eventually.of_forall fun x => ?_
    have h := Nat.find_spec (i x).exists_spare
    exact ⟨h.1, h.2, fun _ h₁ h₂ => Nat.find_min' _ ⟨h₁, h₂⟩⟩

theorem emit_index {i : α → Instruction u v a} (hi : q.Readable r C i) :
    Index (.rate r) C (fun x => q.emit codes (C.n x) (i x)) := by
  have hw := (q.sizes C).snd.snd
  have branch (j) :
      Index (.rate r) C (fun x => q.blockAt codes (C.n x) (i x) j) := by
    cases j with
    | some j => exact q.index (.const (codes j)) hi.target hi.work hi.read
    | none =>
      have hc := runs_compile (f := fun x => (i x).layout) hi.addr hi.ctrl
        (fun t _ => (q.runs_spare hi).add (.const _)) hi.gate
      exact (Index.of_runs hc (by simp only [length_compile]; exact .const _)).fit hw (.const _)
  constructor
  · simpa only [emit_length] using hw
  · intro _ E p e _ h
    refine (hi.call.lift e).finite_cases fun j => ?_
    refine (((branch j).query e h).on _).congr (E.mem_on.mono fun x hx => ?_)
    rw [emit, hx]

/-- Index-uniform context: setting or other operands *and* operation number. -/
def jobs (κ : Knobs) (C : Ctx α) : Ctx (α × ℕ) :=
  C.over (fun x => operations κ (C.n x)) (runs_operations κ C).small

/-- The pre-layout must admit indexed access at rate r. For T's requirement of
cheap indexing one may take r=0. -/
def Access (r : ℝ) (C : Ctx α) (f : α → ℕ → Instruction u v a) : Prop :=
  q.Readable r (jobs κ C) (fun x => f x.1 x.2)

/-- Length guarantee at sufficiently large indices. -/
lemma expand_length :
    ∀ᶠ n in atTop, ∀ f : ℕ → Instruction u v a,
      (q.expand codes n f).length ≤ κ.virtualLen n := by
  filter_upwards [q.budget] with n hn f
  have h : UniformBlocks (List.range (operations κ n)) (fun j => q.emit codes n (f j))
      (q.width n) :=
    fun _ _ => q.emit_length ..
  rw [expand, h.length, List.length_range]
  exact hn.2.1

/-- Layout access gives indexed expanded gates. -/
lemma expand_index {f : α → ℕ → Instruction u v a} (h : q.Access r C f) :
    Index (.rate r) C (fun x => q.expand codes (C.n x) (f x)) := by
  unfold expand
  refine (Index.range (m := .nc) (runs_operations κ C)).flatMap (q.sizes C).snd.snd
    (Eventually.of_forall fun _ _ _ => q.emit_length ..) ?_
  intro _ _ _ e _ hi hm
  exact (q.emit_index codes h).lift (e.of_over hi (Eventually.of_forall fun x =>
    List.mem_range.mp (hm x)))

lemma expand_on :
    ∀ᶠ n in atTop, ∀ bits : ℕ, (u + v + 1) ^ 2 ≤ bits → bits ≤ 2 ^ (n ^ 2) →
      ∀ f : ℕ → Instruction u v a, (∀ j < operations κ n, q.Legal n bits (f j)) →
        (q.expand codes n f).On (Set.Iio bits) (Set.Iio (2 ^ (n ^ 2))) := by
  filter_upwards [q.grows.eventually (eventually_ge_atTop (bound u v))]
    with n hw _ hb hb' f hf
  exact Rev.Circuit.On.flatMap fun j hj =>
    q.emit_on codes hw hb hb' _ (hf j (List.mem_range.mp hj))

end QueryService

variable {D : Dim}

/-- All settings of proper format satisfying an optional further predicate.
The size index is available; the operand word is the setting. -/
def settings (k : Knobs) (P : ℕ → Setting D → Prop) : Ctx (ℕ × Setting D) where
  n := Prod.fst
  inp x := code x.2
  l := wide atTop (fun n => {s | s.Fits k n ∧ P n s})
  small := by exact Setting.poly (k := k) (wide_mem.mono fun _ h => h.1)

def loadProgram (s : Setting D) (p : ℕ) :=
  { s with head := { s.head with prog := p } }

private lemma load_fits (k : Knobs) (p : ℕ) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → (loadProgram s p).Fits k n := by
  filter_upwards [Header.tendsto_width.eventually (eventually_ge_atTop p.size)]
    with n hp s hs
  exact ⟨⟨hp, hs.head.microcode, hs.head.tag⟩, hs.m0, hs.m1, hs.yaw⟩

private lemma board_size (k : Knobs) (side : Axis D.d → ℤ) (m : ℕ) :
    ∀ᶠ n in atTop, m ≤ (k.board side n).bits ∧ (k.board side n).bits ≤ 2 ^ (n ^ 2) := by
  have hp : IsPoly atTop (fun x => x) (fun n => (k.board side n).bits) := by nc
  let i : Axis D.d := .inl 0
  filter_upwards [hp.size_polylog.rate.eventually_lt_mul tendsto_id zero_lt_one,
    eventually_ge_atTop (m + (-side i).toNat)] with n hs hn
  constructor
  · have h := (k.board side n).start_add_width_le i
    refine le_trans ?_ ((Nat.le_add_left ..).trans h)
    change m ≤ ((k.gridDepth n : ℤ) + side i).toNat
    have := k.le_gridDepth n
    omega
  · rw [one_mul] at hs
    exact (Nat.size_le.mp ((Nat.cast_lt.mp hs).le.trans (Nat.le_self_pow (by decide) n))).le

end CL

open CL

/-- Directly prescribe circuits, with or without query expansion:

* `q` obtained from the expansion theorem (ordinary bit query algorithms compiled
  at suitable positive rate); `κ.prog` used as length budget (no need to take
  all of `k.prog`).
* Fixed pre-operation count, sufficient for polynomial layouts (even an
  exponential allowance, exponent `κ.prog/2`). Each a bounded gate or a
  bit query call. Calls are available as blocks XORing a bit and restoring
  scratch when valid as per `q.serves` (use to pick `codes`) and `q.emit_call`.
  Ordinary gates perform the specified reversible update (`q.emit_gate`).
  Hence this also covers already given circuits (no queries, ordinary gates
  only), within the operation and rate budgets.
* Charge for `q.expand` by `q.expand_length` (`κ.virtualLen`) and
  `q.expand_index` (rate r); no need to include further idle padding by V.

Asymptotic bounds, expansion correctness and specialization (large size).

Single program p **works**, i.e., for any of the indicated settings with p
loaded: V executes this expanded circuit as the grid permutation, for every
input and bus; likewise every prefix. Can take `P` identically true to avoid
conditions on specialization.
-/
theorem VirtualFor.select {D : Dim} {k κ : Knobs} {ζ r : ℝ} {V : Virtual D}
    (h : VirtualFor k V) (q : QueryService κ ζ) (short : κ.prog ≤ k.prog) (rate : r ≤ k.prog)
    {side : Axis D.d → ℤ} {u v a : ℕ} {P : ℕ → Setting D → Prop}
    {f : ℕ → Setting D → ℕ → Instruction u v a}
    (legal : ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → P n s →
      ∀ j < operations κ n, q.Legal n (k.board side n).bits (f n s j))
    (access : q.Access r (settings k P) (Function.uncurry f))
    (codes : Fin a → ℕ) :
    ∃ p, ∀ᶠ n in atTop, ∀ s₀ : Setting D, s₀.Fits k n →
      let s := loadProgram s₀ p
      let g := k.board side n
      let e := q.expand codes n (f n s)
      s.Fits k n ∧ (P n s →
        (∃ m, V n s = e ++ List.replicate m .skip) ∧
        ∀ t bus i, g.pack (g.perm ((V n s).take t) bus i) bus =
          Rev.Circuit.run (e.take t) (g.pack i bus)) := by
  let c (x : ℕ × Setting D) := q.expand codes x.1 (f x.1 x.2)
  have idx : Index (.rate k.prog) (settings k P) c :=
    (q.expand_index codes access).rate_mono rate
  have bounds := board_size k side ((u + v + 1) ^ 2)
  have online :
      ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → P n s →
        (c (n, s)).On (Set.Iio (k.board side n).bits) (Set.Iio (2 ^ (n ^ 2))) := by
    filter_upwards [q.expand_on (u := u) (v := v) codes, bounds, legal]
      with n hw hb hl s hs hp
    exact hw _ hb.1 hb.2 _ (hl s hs hp)
  have lenMono n : κ.virtualLen n ≤ k.virtualLen n :=
    Nat.pow_le_pow_right (by decide)
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right short (Nat.cast_nonneg n)))
  have len : ∀ᶠ x in (settings k P).l, (c x).length ≤ k.virtualLen x.1 :=
    eventually_wide.mpr <| (q.expand_length codes).mono fun n hn _ _ =>
      (hn _).trans (lenMono n)
  have fits : ∀ᶠ x in (settings k P).l, (c x).Fits (2 ^ (x.1 ^ 2)) := by
    refine eventually_wide.mpr ((online.and bounds).mono fun _ he s hs => ?_)
    exact (he.1 s hs.1 hs.2).mono (Set.Iio_subset_Iio he.2.2) Set.Subset.rfl
  obtain ⟨p, hp⟩ := h.specialize (C := settings k P) (s := Prod.snd) wide_fst (fun _ => rfl)
    len fits (fun e _ hi _ => (idx.query e hi).getD (.const _))
  refine ⟨p, ?_⟩
  filter_upwards [load_fits (D := D) k p, eventually_wide.mp hp, online]
    with n hf hc he _ hs₀ s g e
  have hs : s.Fits k n := hf _ hs₀
  refine ⟨hs, fun valid => ?_⟩
  obtain ⟨m, hm⟩ := hc s ⟨hs, valid⟩ rfl
  change V n s = e ++ _ at hm
  refine ⟨⟨m, hm⟩, fun t bus i => ?_⟩
  rw [hm, List.take_append, List.take_replicate, g.perm_pad]
  exact g.pack_perm_of_on ((he s hs valid).subset (List.take_subset ..)) _ _

/-! ## Corollary in machine terms -/

variable {D : Dim}

/-- A program prescribing an expanded circuit (Toffoli basis). -/
structure CL.GateProgram where
  machine : Machine
  /-- Degree for polynomial output length bound and bit query range. -/
  width : ℕ
  /-- Degree for polynomial read address bound. -/
  read : ℕ

/-- Program correctly indexes the indicated circuit here, within budget.
Gate descriptions by bit query; operands are the setting and gate number. -/
def CL.GateProgram.prescribes (g : CL.GateProgram) (k : Knobs) (n : ℕ) (s : Setting D)
    (c : Rev.Circuit) : Prop :=
  c.length ≤ k.virtualLen n ∧ c.Fits (2 ^ (n ^ 2)) ∧
    ∀ i < k.virtualLen n,
      let w := code (c.gate i)
      w.size ≤ (n + 2) ^ g.width ∧
      ∀ j < (n + 2) ^ g.width,
        g.machine.Halts (code (s, i)).testBit ⌈k.prog * n⌉₊ (Set.Iio ((n + 2) ^ g.read))
          (g.machine.init n j 0) (w.testBit j)

/-- Any program can be loaded. After it's loaded, V acts as prescribed wherever
it works within budget (adding final skips). In particular the program can
use/detect its own code; also the setting's other fields can depend on the code.

As usual actually virtualizing the circuit on the grid uses a writing clamp
(so give the program appropriate target addresses), and physical execution
has further requirements (settings etc. ready; success).
-/
theorem VirtualFor.program {k : Knobs} {V : Virtual D} (h : VirtualFor k V)
    (g : CL.GateProgram) :
    ∃ p, ∀ᶠ n in atTop, ∀ s₀ : Setting D, s₀.Fits k n →
      let s := loadProgram s₀ p
      s.Fits k n ∧ ∀ c, g.prescribes k n s c →
        ∃ m, V n s = c ++ List.replicate m .skip := by
  -- Use the context of all valid claims.
  let l := wide atTop (fun n =>
    {x : Setting D × Rev.Circuit | x.1.Fits k n ∧ g.prescribes k n x.1 x.2})
  have ev : ∀ᶠ x in l, x.2.1.Fits k x.1 ∧ g.prescribes k x.1 x.2.1 x.2.2 := wide_mem
  let C : Ctx (ℕ × Setting D × Rev.Circuit) :=
    ⟨Prod.fst, l, fun x => code x.2.1, Setting.poly (ev.mono fun _ => And.left)⟩
  have pos : 0 ≤ k.prog := by positivity
  obtain ⟨p, hp⟩ := h.specialize (C := C) (c := fun x => x.2.2)
    (s := fun x => x.2.1) wide_fst (fun _ => rfl)
    (ev.mono fun _ v => v.2.1) (ev.mono fun _ v => v.2.2.1) (by
      have ht : C.Small (fun x => k.virtualLen (C.n x)) := k.rate_virtualLen.poly
      rw [Each.iff_over ht, Runs, Computes, max_eq_right pos]
      exact ⟨g.machine, g.width, g.read, _, .ceil_mul pos,
        C.eventually_over.mpr (ev.mono fun _ v => v.2.2.2)⟩)
  refine ⟨p, ?_⟩
  filter_upwards [load_fits (D := D) k p, eventually_wide.mp hp] with n hf hp _ h₀ s
  have hs := hf _ h₀
  exact ⟨hs, fun c hc => hp (s, c) ⟨hs, hc⟩ rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three
