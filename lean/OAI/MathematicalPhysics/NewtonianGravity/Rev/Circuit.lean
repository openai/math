module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

def toggle (s : ℕ) (i : ℕ) (b : Bool) : ℕ :=
  bif b then s ^^^ (2 ^ i) else s

theorem testBit_toggle (s i : ℕ) (b : Bool) (j : ℕ) :
    (toggle s i b).testBit j = (s.testBit j ^^ (b && decide (j = i))) := by
  cases b <;> simp [toggle, Nat.testBit_two_pow, eq_comm]

@[simp] theorem toggle_toggle (s i : ℕ) (b : Bool) :
    toggle (toggle s i b) i b = s := by
  cases b
  · rfl
  · simp [toggle, Nat.xor_assoc]

/-- Read-only input to a gate. -/
inductive Wire
  | const (b : Bool)
  | bit (addr : ℕ)
  deriving Inhabited, DecidableEq

namespace Wire

def read : Wire → ℕ → Bool
  | .const b, _ => b
  | .bit i, s => s.testBit i

def On : Wire → Set ℕ → Prop
  | .const _, _ => True
  | .bit i, r => i ∈ r

abbrev Fits (w : Wire) (n : ℕ) : Prop := w.On (Set.Iio n)

theorem read_toggle {w : Wire} {i : ℕ} (h : w ≠ .bit i) (s : ℕ) (b : Bool) :
    w.read (toggle s i b) = w.read s := by
  cases w with
  | const _ => rfl
  | bit j =>
    have : j ≠ i := fun e => h (congrArg bit e)
    simp [read, testBit_toggle, this]

def number : Wire → ℕ
  | .const b => b.toNat
  | .bit i => i + 2

def ofNumber : ℕ → Wire
  | 0 => .const false
  | 1 => .const true
  | i + 2 => .bit i

theorem ofNumber_number (w : Wire) : ofNumber w.number = w := by
  rcases w with ⟨_ | _⟩ | _ <;> rfl

instance : NC.Encode Wire := ⟨number, Function.LeftInverse.injective ofNumber_number⟩

end Wire

/-- Toggle `target` iff both `x` and `y` are true. Disabled if `target` is a control. -/
structure Gate where
  target : ℕ
  x : Wire
  y : Wire
  deriving DecidableEq

namespace Gate

def skip : Gate := ⟨0, .const false, .const false⟩
instance : Inhabited Gate := ⟨skip⟩

def not (i : ℕ) : Gate := ⟨i, .const true, .const true⟩
def xor (i j : ℕ) : Gate := ⟨i, .bit j, .const true⟩
def and (i j k : ℕ) : Gate := ⟨i, .bit j, .bit k⟩

def ctrl (g : Gate) (s : ℕ) : Bool :=
  g.x != .bit g.target && g.y != .bit g.target && g.x.read s && g.y.read s

def act (g : Gate) (s : ℕ) : ℕ :=
  toggle s g.target (g.ctrl s)

theorem ctrl_toggle (g : Gate) (s : ℕ) (b : Bool) :
    g.ctrl (toggle s g.target b) = g.ctrl s := by
  unfold ctrl
  by_cases hx : g.x = .bit g.target
  · simp [hx]
  by_cases hy : g.y = .bit g.target
  · simp [hy]
  rw [Wire.read_toggle hx, Wire.read_toggle hy]

@[simp] theorem act_act (g : Gate) (s : ℕ) : g.act (g.act s) = s := by
  rw [act, act, ctrl_toggle, toggle_toggle]

@[simp] theorem act_skip (s : ℕ) : skip.act s = s := rfl

/-- Gate targets bits in `dst`; controls may read bits in `src`. -/
def On (g : Gate) (dst src : Set ℕ) : Prop :=
  g.target ∈ dst ∧ g.x.On src ∧ g.y.On src

abbrev Fits (g : Gate) (n : ℕ) : Prop :=
  g.On (Set.Iio n) (Set.Iio n)

def tuple (g : Gate) : ℕ × Wire × Wire := (g.target, g.x, g.y)

theorem tuple_injective : Function.Injective tuple := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  cases h
  rfl

noncomputable instance : NC.Encode Gate := .via tuple tuple_injective

end Gate

/-- Reversible circuits in chronological order. -/
abbrev Circuit := List Gate

namespace Circuit

def run (c : Circuit) (s : ℕ) : ℕ := c.foldl (fun s g => g.act s) s

@[simp] theorem run_nil (s : ℕ) : run [] s = s := rfl
@[simp] theorem run_cons (g : Gate) (c : Circuit) (s : ℕ) :
    run (g :: c) s = c.run (g.act s) := rfl
@[simp] theorem run_append (a b : Circuit) (s : ℕ) :
    run (a ++ b) s = b.run (a.run s) := List.foldl_append

@[simp] theorem run_reverse_run (c : Circuit) (s : ℕ) : run c.reverse (c.run s) = s := by
  induction c generalizing s with
  | nil => rfl
  | cons g c ih => rw [List.reverse_cons, run_append, run_cons, run_cons, ih, Gate.act_act, run_nil]

def gate (c : Circuit) (i : ℕ) : Gate := c[i]?.getD .skip
def make (length : ℕ) (gates : ℕ → Gate) : Circuit :=
  List.ofFn (fun i : Fin length => gates i.val)

@[simp] theorem length_make (n : ℕ) (g : ℕ → Gate) : (make n g).length = n :=
  List.length_ofFn

theorem gate_make {i n : ℕ} (h : i < n) (g : ℕ → Gate) : (make n g).gate i = g i := by
  rw [gate, List.getElem?_eq_getElem (by rw [length_make]; exact h),
    Option.getD_some]
  unfold make
  rw [List.getElem_ofFn]

def On (c : Circuit) (dst src : Set ℕ) : Prop :=
  ∀ g ∈ c, Gate.On g dst src

abbrev Fits (c : Circuit) (n : ℕ) : Prop := c.On (Set.Iio n) (Set.Iio n)

end Circuit

end OAI.MathematicalPhysics.NewtonianGravity.Rev

/-!
## Circuit laws

Write footprint and read footprint. A circuit runs identically on states agreeing
on its read footprint, in the sense of toggling the same bits.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

variable {D S D' S' : Set ℕ} {w : Wire} {g : Gate} {c : Circuit} {i s : ℕ}

@[simp] theorem testBit_toggle_self (s i : ℕ) (b : Bool) :
    (toggle s i b).testBit i = (s.testBit i ^^ b) := by
  simp [testBit_toggle]

theorem testBit_toggle_of_ne {j : ℕ} (h : j ≠ i) (s : ℕ) (b : Bool) :
    (toggle s i b).testBit j = s.testBit j := by
  simp [testBit_toggle, h]

@[simp] theorem toggle_false (s i : ℕ) : toggle s i false = s := rfl

theorem toggle_xor (s i : ℕ) (a b : Bool) :
    toggle (toggle s i a) i b = toggle s i (a ^^ b) := by
  cases a <;> cases b <;> simp

theorem toggle_comm (s i j : ℕ) (a b : Bool) :
    toggle (toggle s i a) j b = toggle (toggle s j b) i a := by
  cases a <;> cases b <;> try rfl
  simp only [toggle, Bool.cond_true, Nat.xor_assoc, Nat.xor_comm (2 ^ i) (2 ^ j)]

theorem Wire.On.ne (h : w.On S) (hi : i ∉ S) : w ≠ .bit i := by rintro rfl; exact hi h

protected theorem Wire.On.mono (h : w.On S) (hs : S ⊆ S') : w.On S' := by
  cases w
  · trivial
  · exact hs h

protected theorem Gate.On.mono (h : g.On D S) (hd : D ⊆ D') (hs : S ⊆ S') :
    g.On D' S' := ⟨hd h.1, h.2.1.mono hs, h.2.2.mono hs⟩

theorem Gate.On.testBit (h : g.On D S) (hi : i ∉ D) (s : ℕ) :
    (g.act s).testBit i = s.testBit i :=
  testBit_toggle_of_ne (fun (e : i = g.target) => hi (e.symm ▸ h.1)) _ _

theorem Gate.On.toggle (h : g.On D S) (hi : i ∉ S) (s : ℕ) (b : Bool) :
    g.act (toggle s i b) = toggle (g.act s) i b := by
  unfold act ctrl
  rw [Wire.read_toggle (h.2.1.ne hi), Wire.read_toggle (h.2.2.ne hi), toggle_comm]

@[simp] theorem Gate.act_not (i s : ℕ) : (not i).act s = toggle s i true := rfl

theorem Gate.act_mk {x y : Wire} (hx : x ≠ .bit i) (hy : y ≠ .bit i) (s : ℕ) :
    act ⟨i, x, y⟩ s = toggle s i (x.read s && y.read s) := by
  have ex : (x != .bit i) = true := by simp [hx]
  have ey : (y != .bit i) = true := by simp [hy]
  simp [act, ctrl, ex, ey]

theorem Gate.act_xor {i j : ℕ} (h : j ≠ i) (s : ℕ) :
    (xor i j).act s = toggle s i (s.testBit j) := by
  rw [xor, act_mk (fun e => h (Wire.bit.inj e)) (by simp)]
  simp [Wire.read]

namespace Circuit

@[simp] theorem on_nil : On [] D S := by simp [On]

@[simp] theorem on_cons : On (g :: c) D S ↔ g.On D S ∧ c.On D S := by simp [On]

@[simp] theorem on_append {c' : Circuit} : On (c ++ c') D S ↔ c.On D S ∧ c'.On D S := by
  simp [On, or_imp, forall_and]

@[simp] theorem on_reverse : On c.reverse D S ↔ c.On D S := by simp [On]

namespace On

protected theorem mono (h : c.On D S) (hd : D ⊆ D') (hs : S ⊆ S') : c.On D' S' :=
  fun _ hg => (h _ hg).mono hd hs

theorem testBit (h : c.On D S) (hi : i ∉ D) (s : ℕ) :
    (c.run s).testBit i = s.testBit i := by
  induction c generalizing s with
  | nil => rfl
  | cons g c ih =>
    obtain ⟨hg, hc⟩ := on_cons.mp h
    exact (ih hc _).trans (hg.testBit hi _)

theorem wire (h : c.On D S) (hw : w.On Dᶜ) (s : ℕ) : w.read (c.run s) = w.read s := by
  cases w
  · rfl
  · exact h.testBit hw _

theorem toggle (h : c.On D S) (hi : i ∉ S) (s : ℕ) (b : Bool) :
    c.run (toggle s i b) = toggle (c.run s) i b := by
  induction c generalizing s with
  | nil => rfl
  | cons g c ih =>
    obtain ⟨hg, hc⟩ := on_cons.mp h
    rw [run_cons, hg.toggle hi, ih hc, run_cons]

theorem reverse (h : c.On D S) : On c.reverse D S := on_reverse.mpr h

theorem append (h : c.On D S) {c' : Circuit} (h' : c'.On D S) : On (c ++ c') D S :=
  on_append.mpr ⟨h, h'⟩

theorem subset (h : c.On D S) {c' : Circuit} (h' : c' ⊆ c) : c'.On D S :=
  fun _ hg => h _ (h' hg)

theorem flatMap {α : Type*} {l : List α} {f : α → Circuit}
    (h : ∀ x ∈ l, (f x).On D S) : On (l.flatMap f) D S := by
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
  exact h x hx g hg

end On

@[simp] theorem run_run_reverse (c : Circuit) (s : ℕ) : c.run (run c.reverse s) = s := by
  simpa only [List.reverse_reverse] using run_reverse_run c.reverse s

end Circuit

end OAI.MathematicalPhysics.NewtonianGravity.Rev

/-!
### Multi-controlled toggle

Toggle an addressed bit if each of n wires has the specified polarity.
Used in graph traversal and in bounded-gate decomposition.

Linear circuit. Use n+1 **borrowed bits**; no need to clean them first.
Let `link i` toggle borrow i+1 controlled by borrow i and literal i. Apply
links in descending order, NOT on borrow 0, then links in ascending order:
the change propagates up from borrow 0 and reaches borrow n exactly when all
literals hold. Use a commutator with controlled NOT to transfer this change
to target and restore borrowed bits.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

abbrev Lit := Wire × Bool

def Lit.holds (l : Lit) (s : ℕ) := l.1.read s == l.2

/-- All literals hold. -/
def matchAll (n : ℕ) (lit : ℕ → Lit) (s : ℕ) :=
  (List.range n).all (fun i => (lit i).holds s)

theorem matchAll_eq_true {n : ℕ} {lit : ℕ → Lit} {s : ℕ} :
    matchAll n lit s = true ↔ ∀ i < n, (lit i).1.read s = (lit i).2 := by
  simp [matchAll, List.all_eq_true, Lit.holds]

namespace Cascade

def link (x y : ℕ) (l : Lit) : Circuit :=
  [⟨y, .bit x, l.1⟩, ⟨y, .bit x, .const (!l.2)⟩]

theorem link_on {x y : ℕ} {l : Lit} {D S : Set ℕ}
    (hx : x ∈ S) (hy : y ∈ D) (hl : l.1.On S) : (link x y l).On D S := by
  simp [link, Gate.On, Wire.On, hx, hy]
  exact hl

theorem link_run {x y : ℕ} {l : Lit} (hne : x ≠ y) (hl : l.1 ≠ .bit y) (s : ℕ) :
    (link x y l).run s = toggle s y (s.testBit x && l.holds s) := by
  have hx : Wire.bit x ≠ .bit y := by simp [hne]
  rw [link, Circuit.run_cons, Circuit.run_cons, Circuit.run_nil, Gate.act_mk hx (by simp),
    Gate.act_mk hx hl]
  dsimp only [Wire.read, Lit.holds]
  rw [testBit_toggle_of_ne hne, toggle_xor]
  have h (a b c : Bool) : ((a && b) ^^ (a && !c)) = (a && b == c) := by
    cases a <;> cases b <;> cases c <;> rfl
  exact congrArg (toggle s y) (h _ _ _)

def edges (r : ℕ → ℕ) (lit : ℕ → Lit) (l : List ℕ) : Circuit :=
  l.flatMap fun i => link (r i) (r (i + 1)) (lit i)

def cascade (n : ℕ) (r : ℕ → ℕ) (lit : ℕ → Lit) : Circuit :=
  edges r lit (List.range n).reverse ++ [.not (r 0)] ++ edges r lit (List.range n)

variable {n : ℕ} {r : ℕ → ℕ} {lit : ℕ → Lit}

theorem succ (n r lit) : cascade (n + 1) r lit =
    link (r n) (r (n + 1)) (lit n) ++ cascade n r lit ++ link (r n) (r (n + 1)) (lit n) := by
  simp [cascade, edges, List.range_succ]

theorem length (n r lit) : (cascade n r lit).length = 4 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ, List.length_append, List.length_append, ih]
    simp [link]
    omega

theorem on {D S : Set ℕ} (hr : ∀ i ≤ n, r i ∈ D ∩ S)
    (hl : ∀ i < n, (lit i).1.On S) : (cascade n r lit).On D S := by
  induction n with
  | zero =>
    change Circuit.On [.not (r 0)] D S
    exact Circuit.on_cons.mpr ⟨⟨(hr _ le_rfl).1, trivial, trivial⟩, Circuit.on_nil⟩
  | succ n ih =>
    have link := link_on (hr n (Nat.le_succ _)).2 (hr _ le_rfl).1 (hl n (Nat.lt_succ_self _))
    rw [succ]
    exact (link.append (ih (fun i hi => hr i (Nat.le_succ_of_le hi))
      (fun i hi => hl i (Nat.lt_succ_of_lt hi)))).append link

/-- The highest borrowed bit toggles by the match predicate. -/
theorem high (inj : Set.InjOn r (Set.Iic n))
    (sep : ∀ i < n, (lit i).1.On (r '' Set.Iic n)ᶜ)
    (s : ℕ) : ((cascade n r lit).run s).testBit (r n) = (s.testBit (r n) ^^ matchAll n lit s) := by
  induction n with
  | zero => simp [cascade, edges, matchAll]
  | succ n ih =>
    let D := r '' Set.Iic n
    have sub : Set.Iic n ⊆ Set.Iic (n + 1) := Set.Iic_subset_Iic.mpr (Nat.le_succ _)
    have sep' i hi : (lit i).1.On Dᶜ :=
      (sep i hi).mono (Set.compl_subset_compl.mpr (Set.image_mono sub))
    have high := ih (inj.mono sub) (fun i hi => sep' i (Nat.lt_succ_of_lt hi))
    let top := r (n + 1)
    have notin : top ∉ D := by
      rintro ⟨i, (hi : i ≤ n), he⟩
      exact (Nat.lt_succ_of_le hi).ne (inj (sub hi) Set.self_mem_Iic he)
    have safe : (cascade n r lit).On D {top}ᶜ := by
      refine on (fun i hi => ⟨⟨i, hi, rfl⟩, fun he => notin ⟨i, hi, he⟩⟩) ?_
      intro i hi
      exact (sep i (Nat.lt_succ_of_lt hi)).mono
        (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ⟨_, Set.self_mem_Iic, rfl⟩))
    have ne : r n ≠ top := fun he => notin ⟨_, Set.self_mem_Iic, he⟩
    have hl := sep n (Nat.lt_succ_self _)
    have wire : (lit n).1 ≠ .bit (r (n + 1)) := hl.ne (by
      rw [Set.notMem_compl_iff]
      exact ⟨_, Set.self_mem_Iic, rfl⟩)
    have succMatch : matchAll (n + 1) lit s = (matchAll n lit s && (lit n).holds s) := by
      simp [matchAll, List.range_succ]
    rw [succ, Circuit.run_append, Circuit.run_append, link_run ne wire, link_run ne wire,
      safe.toggle (i := top) (by simp), testBit_toggle_of_ne ne, testBit_toggle_self,
      testBit_toggle_self, safe.testBit notin, high, succMatch]
    unfold Lit.holds
    rw [Wire.read_toggle wire, safe.wire (sep' n (Nat.lt_succ_self _))]
    have aux (a b c d : Bool) :
        ((a ^^ (b && c)) ^^ ((b ^^ d) && c)) = (a ^^ (d && c)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact aux ..

end Cascade

open Cascade

/-- Multi-controlled toggle by n literals. Target `t`, borrow bits `r i` for `i ≤ n`. -/
def mcx (n t : ℕ) (r : ℕ → ℕ) (lit : ℕ → Lit) : Circuit :=
  cascade n r lit ++ [.xor t (r n)] ++ (cascade n r lit).reverse ++ [.xor t (r n)]

@[simp] theorem length_mcx (n t r lit) : (mcx n t r lit).length = 8 * n + 4 := by
  simp [mcx, Cascade.length]
  omega

variable {n t : ℕ} {r : ℕ → ℕ} {lit : ℕ → Lit}

theorem mcx_on {D S : Set ℕ} (ht : t ∈ D)
    (hr : ∀ i ≤ n, r i ∈ D ∩ S) (hl : ∀ i < n, (lit i).1.On S) :
    (mcx n t r lit).On D S := by
  have hc := Cascade.on hr hl
  have hx : Circuit.On [.xor t (r n)] D S :=
    Circuit.on_cons.mpr ⟨⟨ht, (hr _ le_rfl).2, trivial⟩, Circuit.on_nil⟩
  exact ((hc.append hx).append hc.reverse).append hx

theorem run_mcx (inj : Set.InjOn r (Set.Iic n)) (other : ∀ i ≤ n, r i ≠ t)
    (sep : ∀ i < n, (lit i).1.On (insert t (r '' Set.Iic n))ᶜ)
    (s : ℕ) : (mcx n t r lit).run s = toggle s t (matchAll n lit s) := by
  have h : (cascade n r lit).On Set.univ {t}ᶜ := by
    refine Cascade.on (fun i hi => ⟨trivial, other i hi⟩) ?_
    exact fun i hi => (sep i hi).mono
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))
  have high := Cascade.high inj (fun i hi =>
    (sep i hi).mono (Set.compl_subset_compl.mpr (Set.subset_insert ..))) s
  simp only [mcx, Circuit.run_append, Circuit.run_cons, Circuit.run_nil,
    Gate.act_xor (other n le_rfl)]
  rw [h.reverse.toggle (i := t) (by simp), Circuit.run_reverse_run, high,
    testBit_toggle_of_ne (other _ le_rfl), toggle_xor]
  rw [Bool.xor_comm (s.testBit (r n)), Bool.xor_assoc]
  simp

end OAI.MathematicalPhysics.NewtonianGravity.Rev

/-!
## Reversible bit-query compiler: specification (§CB)

For any fixed `NC.Machine` — in particular for a single universal one — a single constant
bounds both scratch space and log-length expansion, independently of the operands (even
their lengths) and program number.

Here `read` is oracle wiring, by constants or circuit bits. Only wires for oracle addresses
`<2^q` are needed for space budget `q`. One can, and typically will, wire to a shorter operand,
reading further bits as zero.

Family-level complexity uses `Type` (0), as do all our applications.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev

open NC

structure Compiler (M : Machine) where
  /-- Expansion factor. -/
  K : ℕ
  pos : 0 < K
  compile (q n addr prog target : ℕ) (work : ℕ → ℕ) (read : ℕ → Wire) : Rev.Circuit
  length (q n addr prog target work read) :
    (compile q n addr prog target work read).length = 2 ^ (K * (q + 1))
  /-- Targets only `target` and work; controls only work and the wired operands. -/
  on (q n addr prog target work read) {dst src : Set ℕ}
      (ht : target ∈ dst)
      (hw : ∀ i < K * (q + 1), work i ∈ dst ∩ src)
      (hr : ∀ i < 2 ^ q, Wire.On (read i) src) :
    (compile q n addr prog target work read).On dst src
  /-- Correct when the bit computation succeeds under the space bound, the addresses
  allocated for workspace are injective and disjoint from target, workspace bits initially
  clear, and the oracle operands are wired disjointly from target and work. -/
  correct {q n addr prog target : ℕ} {work : ℕ → ℕ} {read : ℕ → Wire}
      {s : ℕ} {b : Bool} {O : ℕ → Bool} {uses : Set ℕ}
      (halts : M.Halts O q uses (M.init n addr prog) b)
      (inj : Set.InjOn work (Set.Iio (K * (q + 1))))
      (other : ∀ i < K * (q + 1), target ≠ work i)
      (clean : ∀ i < K * (q + 1), s.testBit (work i) = false)
      (fixed : ∀ i < 2 ^ q, (read i).On (insert target (work '' Set.Iio (K * (q + 1))))ᶜ)
      (input : ∀ i < 2 ^ q, (read i).read s = O i) :
    (compile q n addr prog target work read).run s = toggle s target b
  /-- Indexed NC circuit description, with the option to use more expensive address
  wiring at the final gate lookup. -/
  index {α : Type} {C : Ctx α} {m : Mode}
      {q n addr prog target : α → ℕ} {work : α → ℕ → ℕ} {read : α → ℕ → Wire}
      (hq : Runs .nc C q) (poly : C.Poly q)
      (hn : Runs .nc C n) (ha : Runs .nc C addr) (hp : Runs .nc C prog)
      (ht : Runs m C target)
      (hw : Each m C (fun x => K * (q x + 1)) work)
      (hr : Each m C (fun x => 2 ^ q x) read) :
    Index m C (fun x => compile (q x) (n x) (addr x) (prog x) (target x) (work x) (read x))

def CompilerTheorem : Prop := ∀ M : Machine, Nonempty (Compiler M)

end OAI.MathematicalPhysics.NewtonianGravity.Rev
