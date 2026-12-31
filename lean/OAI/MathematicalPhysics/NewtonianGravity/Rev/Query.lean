module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.LMT.Tour
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode

/-!
# Reversible oracle computation (§CB)

Turn a machine query into a fixed-length reversible trajectory on packed
bit vectors. Then we will turn such a trajectory into a circuit.

We tour the graph on two vertex registers as in `Rev.Tour`. From the
accept root, we need to test whether we visit the marked pair (initial
configuration, accept root). To see if that happens in the first `rounds` steps,
keep a reversible flag: 0 until visiting, then starting at `rounds`
and incrementing at each step. Along our trajectory the previous flag
is recoverable, even without looking at the vertex registers.

The interface is `transition`: each step (or its inverse) needs just
two oracle lookups, at addresses determined by the current packed
state, and the recipes for these transitions are simple.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

open NC Function LMT

/-! ## Configuration graph -/

structure Args where
  q : ℕ
  n : ℕ
  addr : ℕ
  prog : ℕ

variable (M : Machine)

/-- Fixed enumeration, used only at a fixed machine. -/
def regs := (Finset.univ (α := M.Reg)).toList

def coeff : ℕ := (regs M).length + Fintype.card M.PC + 2

/-- Bits per vertex. -/
def depth (q : ℕ) := coeff M * (q + 1)

def count (q : ℕ) := 2 ^ depth M q

variable (q : ℕ)

abbrev Vertex := Fin (count M q)

def pc : M.PC ≃ Fin (Fintype.card M.PC) := Fintype.equivFin _

theorem pc_pos : 0 < Fintype.card M.PC :=
  Fintype.card_pos_iff.mpr ⟨M.start⟩

theorem count_gt_one : 1 < count M q :=
  Nat.one_lt_two_pow (Nat.mul_ne_zero (by unfold coeff; omega) (by omega))

theorem count_pos : 0 < count M q := Nat.two_pow_pos _

def vertex (x : ℕ) : Vertex M q := ⟨x % count M q, Nat.mod_lt x (count_pos ..)⟩

def pack : List M.Reg → M.Config → ℕ
  | [], x => pc M x.1
  | r :: rs, x => x.2 r + 2 ^ q * pack rs x

open Classical in
def unpack : List M.Reg → ℕ → Fin (Fintype.card M.PC) × (M.Reg → ℕ)
  | [], z => (⟨_, Nat.mod_lt z (pc_pos M)⟩, fun _ => 0)
  | r :: rs, z =>
    let u := unpack rs (z / 2 ^ q)
    (u.1, update u.2 r (z % 2 ^ q))

def cfg (x : M.Config) := vertex M q (pack M q (regs M) x + 2)

def decode (z : ℕ) : M.Config :=
  let u := unpack M q (regs M) (z - 2)
  ((pc M).symm u.1, u.2)

private theorem digit_lt {a b n m : ℕ} (ha : a < n) (hb : b < m) :
    a + n * b < n * m :=
  calc a + n * b = n * b + a := by rw [add_comm]
       _ < n * (b + 1) := by rw [Nat.mul_succ]; gcongr
       _ ≤ n * m := Nat.mul_le_mul_left _ hb

variable {M q} {x : M.Config} {O : ℕ → Bool} {s : Set ℕ}

private theorem reg_lt (h : M.OK q s x) (r : M.Reg) : x.2 r < 2 ^ q :=
  Nat.size_le.mp ((Machine.reg_size_le _ _).trans h.1)

private theorem pack_lt (h : M.OK q s x) (rs) :
    pack M q rs x < 2 ^ (rs.length * q + Fintype.card M.PC) := by
  induction rs with
  | nil =>
    simpa only [List.length_nil, zero_mul, zero_add, pack] using
      (pc M x.1).isLt.trans (Nat.lt_two_pow_self)
  | cons r rs ih =>
    rw [pack, List.length_cons, Nat.succ_mul, add_comm _ q, add_assoc, pow_add]
    exact digit_lt (reg_lt h _) ih

private theorem val_cfg (h : M.OK q s x) :
    (cfg M q x).val = pack M q (regs M) x + 2 := by
  apply Nat.mod_eq_of_lt
  have e : (regs M).length * q + Fintype.card M.PC + 2 ≤ depth M q := by
    rw [depth, coeff, Nat.mul_succ, Nat.add_mul, Nat.add_mul]
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) e)
  rw [pow_add]
  have := pack_lt h (regs M)
  omega

private theorem unpack_pack (h : M.OK q s x) (rs) :
    (unpack M q rs (pack M q rs x)).1 = pc M x.1 ∧
    ∀ r ∈ rs, (unpack M q rs (pack M q rs x)).2 r = x.2 r := by
  classical
  induction rs with
  | nil => exact ⟨Fin.ext (Nat.mod_eq_of_lt (pc M x.1).isLt), by simp⟩
  | cons r rs ih =>
    rw [pack, unpack, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (reg_lt h r), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (reg_lt h r),
      zero_add]
    refine ⟨ih.1, fun r' hr => ?_⟩
    by_cases e : r' = r
    · simp [e]
    simpa only [update_of_ne e] using ih.2 r' ((List.mem_cons.mp hr).resolve_left e)

private theorem decode_cfg (h : M.OK q s x) :
    decode M q (cfg M q x).val = x := by
  rw [val_cfg h, decode, Nat.add_sub_cancel]
  have u := unpack_pack h (regs M)
  exact Prod.ext ((congrArg (pc M).symm u.1).trans ((pc M).symm_apply_apply _))
    (funext fun r => u.2 r (by simp [regs]))

variable (M q)

def flag (b : Bool) : ℕ := bif b then 0 else 1
def root (b : Bool) := vertex M q (flag b)

theorem val_root (b) : (root M q b).val = flag b := Nat.mod_eq_of_lt (by
  cases b
  · exact count_gt_one ..
  · exact count_pos ..)

def address (v : M.Reg → ℕ) : Instr M.Reg M.PC → ℕ
  | .ask r _ => v r
  | _ => 0

def probe (z : ℕ) : ℕ :=
  let x := decode M q z
  address M x.2 (M.instr x.1) % 2 ^ q

def toVertex : Bool ⊕ M.Config → Vertex M q
  | .inl b => root M q b
  | .inr x => cfg M q x

def localStep (z : ℕ) (u : Bool) : Vertex M q :=
  if z < 2 then vertex M q z
  else toVertex M q (M.step (fun _ => u) (decode M q z))

def next (O : ℕ → Bool) (z : Vertex M q) :=
  localStep M q z (O (probe M q z))

theorem next_root (O b) : next M q O (root M q b) = root M q b := by
  rw [next, val_root, localStep, ite_eq_left (by cases b <;> decide)]
  rfl

variable {M q}

private theorem next_cfg (h : M.OK q s x) :
    next M q O (cfg M q x) = toVertex M q (M.step O x) := by
  rw [next, localStep, ite_eq_right (by rw [val_cfg h]; omega)]
  apply congrArg
  unfold Machine.step probe
  rw [decode_cfg h]
  dsimp only
  cases M.instr x.1 <;> try rfl
  simp [Instr.step, address, Nat.mod_eq_of_lt (reg_lt h _)]

private theorem reaches {b} (h : M.Halts O q s x b) :
    Reaches (next M q O) (cfg M q x) (root M q b) := by
  induction h with
  | done ok step =>
    apply Reaches.one.trans
    rw [next_cfg ok, step]
    exact Reaches.refl _
  | next ok step _ ih =>
    apply Reaches.one.trans
    rw [next_cfg ok, step]
    exact ih

theorem accepts {b} (h : M.Halts O q s x b) :
    Reaches (next M q O) (cfg M q x) (root M q true) ↔ b = true := by
  refine ⟨?_, by rintro rfl; exact reaches h⟩
  rintro ⟨n, hn⟩
  obtain ⟨m, hm⟩ := reaches h
  have he : root M q b = root M q true := calc
    _ = (next M q O)^[n + m] (cfg M q x) := by
      rw [iterate_add_apply, hm, iterate_fixed (next_root ..)]
    _ = _ := by rw [add_comm, iterate_add_apply, hn, iterate_fixed (next_root ..)]
  have := congrArg Fin.val he
  rw [val_root, val_root] at this
  cases b
  · contradiction
  · rfl

/-! ## Trajectory -/

def incVal (n x : ℕ) := if x + 1 < n then x + 1 else 0
def decVal (n x : ℕ) := if x = 0 then n - 1 else x - 1

def inc {n} (x : Fin n) : Fin n :=
  ⟨incVal n x, by unfold incVal; split <;> omega⟩

private theorem dec_inc {n} (x : Fin n) : decVal n (inc x).val = x.val := by
  dsimp only [inc, incVal, decVal]
  split <;> split <;> omega

private theorem cycle {n} (x y : Fin n) : Reaches inc x y := by
  have step (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
      Reaches inc (⟨i, hij.trans_lt hj⟩ : Fin n) ⟨j, hj⟩ := by
    induction j, hij using Nat.le_induction with
    | base => exact Reaches.refl _
    | succ j _ ih =>
      apply (ih (Nat.lt_of_succ_lt hj)).trans
      exact ⟨1, Fin.ext (ite_eq_left hj)⟩
  have hx := x.isLt
  refine (step x.val (n - 1) (by omega) (by omega)).trans
    (Reaches.trans ?_ (step 0 y.val (Nat.zero_le _) y.isLt))
  exact ⟨1, Fin.ext (ite_eq_right (by change ¬ n - 1 + 1 < n; omega))⟩

variable (M q)

def rounds := (count M q) ^ 2
def high := 4 * depth M q
def width := high M q + 1

def mark (p : Args) := cfg M p.q (M.init p.n p.addr p.prog)

def tour (O : ℕ → Bool) (i : ℕ) : Vertex M q × Vertex M q :=
  (step (next M q O) inc)^[i] (root M q true, root M q true)

def bump (p : Args) (u v c : ℕ) :=
  if c ≠ 0 then c + 1
  else if u = (mark M p).val ∧ v = 0 then rounds M p.q
  else 0

def prevCount (c : ℕ) := if c ≤ rounds M q then 0 else c - 1

def hits (p : Args) (O : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let z := tour M p.q O i
    bump M p z.1 z.2 (hits p O i)

variable (p : Args) (O : ℕ → Bool)

private theorem rounds_pos : 0 < rounds M q := pow_pos (count_pos ..) _

private theorem hits_aux (i : ℕ) :
    (hits M p O i = 0 ∨ rounds M p.q ≤ hits M p O i) ∧
    hits M p O i < rounds M p.q + i := by
  have := rounds_pos M p.q
  induction i with
  | zero => rw [hits]; omega
  | succ i ih =>
    rw [hits]
    dsimp only [bump]
    split
    · omega
    split <;> omega

private theorem hits_prev (i : ℕ) :
    prevCount M p.q (hits M p O (i + 1)) = hits M p O i := by
  have := (hits_aux M p O i).1
  rw [hits]
  dsimp only [prevCount, bump]
  split
  · split <;> omega
  split <;> split <;> omega

private theorem hits_nonzero (i : ℕ) :
    hits M p O i ≠ 0 ↔
      ∃ j < i, tour M p.q O j = (mark M p, root M p.q true) := by
  induction i with
  | zero => simp [hits]
  | succ i ih =>
    rw [Nat.exists_lt_succ_right, ← ih, Prod.ext_iff, hits]
    simp only [Fin.ext_iff, val_root, bump, flag, Bool.cond_true]
    clear ih
    split
    · simp [*]
    split <;> simp [*, (rounds_pos ..).ne']

variable {M q p O}

private theorem result {b}
    (h : M.Halts O p.q s (M.init p.n p.addr p.prog) b) :
    rounds M p.q ≤ hits M p O (rounds M p.q) ↔ b = true := by
  have pos := rounds_pos M p.q
  rw [show rounds M p.q ≤ hits M p O (rounds M p.q) ↔
      hits M p O (rounds M p.q) ≠ 0 by
    rcases (hits_aux M p O (rounds M p.q)).1 with he | he <;> omega]
  rw [hits_nonzero, ← accepts h]
  simpa only [tour, Vertex, Fintype.card_fin, rounds, pow_two, mark] using
    walk (next_root M p.q O true) cycle (mark M p) (root M p.q true) (root M p.q true)

variable (M q p O)

def join (u v c : ℕ) := u + count M q * (v + count M q * c)
def low (x : ℕ) := x % count M q
def mid (x : ℕ) := x / count M q % count M q
def top (x : ℕ) := x / count M q / count M q

/-- Packed trajectory. -/
def traj (i : ℕ) :=
  join M p.q (tour M p.q O i).1 (tour M p.q O i).2 (hits M p O i)

theorem traj_zero : traj M p O 0 = 0 := by
  simp [traj, tour, val_root, hits, join, flag]

private theorem parts (i) :
    low M p.q (traj M p O i) = (tour M p.q O i).1.val ∧
    mid M p.q (traj M p O i) = (tour M p.q O i).2.val ∧
    top M p.q (traj M p O i) = hits M p O i := by
  simp only [low, mid, top, traj, join, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (count_pos M p.q),
    Nat.div_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _), zero_add,
    and_self]

private theorem high_eq : 2 ^ high M q = count M q * (count M q * rounds M q) := by
  rw [high, Nat.mul_comm, pow_mul, rounds, count]
  rw [pow_succ' _ 3, pow_succ' _ 2]

variable {M q p O}

private theorem traj_lt_of {i c} (h : hits M p O i < c) :
    traj M p O i < count M p.q * (count M p.q * c) :=
  digit_lt (Fin.isLt _) (digit_lt (Fin.isLt _) h)

theorem traj_bound (M p O) {i} (hi : i ≤ rounds M p.q) :
    traj M p O i < 2 ^ width M p.q := by
  rw [width, pow_succ, high_eq, Nat.mul_assoc, Nat.mul_assoc]
  apply traj_lt_of
  have := (hits_aux M p O i).2
  omega

theorem traj_result {b}
    (h : M.Halts O p.q s (M.init p.n p.addr p.prog) b) :
    (traj M p O (rounds M p.q)).testBit (high M p.q) = b := by
  cases b
  · apply Nat.testBit_lt_two_pow
    rw [high_eq]
    apply traj_lt_of
    exact lt_of_not_ge (by rw [result h]; decide)
  · refine Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ?_ (traj_bound _ _ _ le_rfl)
    rw [high_eq, traj, join]
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left _
      (Nat.le_add_left_of_le (Nat.mul_le_mul_left _ ((result h).mpr rfl))))

/-! ## Transition recipes -/

/-- One row in a transition table: two probes and an answer depending on
the two bits found there. -/
structure Row where
  left : ℕ
  right : ℕ
  result : Bool × Bool → ℕ

def Row.eval (r : Row) (O : ℕ → Bool) := r.result (O r.left, O r.right)

variable (M q p)

def cross (u v : ℕ) (b : Bool × Bool) : ℕ × ℕ :=
  if (localStep M q u b.1).val = v ∨ (localStep M q v b.2).val = u then (v, u) else (u, v)

/-- Forward and backward transition. (Only required on the trajectory.) -/
def transition (back : Bool) (x : ℕ) : Row :=
  let u := low M p.q x
  let v₀ := mid M p.q x
  let v := bif back then decVal (count M p.q) v₀ else v₀
  let c := top M p.q x
  ⟨probe M p.q u, probe M p.q v, fun b =>
    let y := cross M p.q u v b
    bif back then join M p.q y.1 y.2 (prevCount M p.q c)
    else join M p.q y.1 (incVal (count M p.q) y.2) (bump M p u v c)⟩

theorem transition_bound (back x) :
    (transition M p back x).left < 2 ^ p.q ∧ (transition M p back x).right < 2 ^ p.q :=
  ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

variable (O)

private theorem tour_succ (i) :
    tour M q O (i + 1) = step (next M q O) inc (tour M q O i) :=
  iterate_succ_apply' ..

variable {M q O} {u v : Vertex M q}

private theorem cross_pos (h : Adj (next M q O) u v) :
    cross M q u v (O (probe M q u), O (probe M q v)) = (v.val, u.val) :=
  ite_eq_left (h.imp (congrArg Fin.val) (congrArg Fin.val))

private theorem cross_neg (h : ¬ Adj (next M q O) u v) :
    cross M q u v (O (probe M q u), O (probe M q v)) = (u.val, v.val) :=
  ite_eq_right (fun hor => h (hor.imp Fin.ext Fin.ext))

variable (M O)

theorem transition_fwd (i) :
    (transition M p false (traj M p O i)).eval O = traj M p O (i + 1) := by
  obtain ⟨hl, hm, ht⟩ := parts M p O i
  simp only [transition, Row.eval, hl, hm, ht, Bool.cond_false]
  rw [traj, tour_succ, hits]
  rcases tour M p.q O i with ⟨u, v⟩
  dsimp only
  by_cases h : Adj (next M p.q O) u v
  · rw [step_pos h, cross_pos h]; rfl
  · rw [step_neg h, cross_neg h]; rfl

theorem transition_bwd (i) :
    (transition M p true (traj M p O (i + 1))).eval O = traj M p O i := by
  obtain ⟨hl, hm, ht⟩ := parts M p O (i + 1)
  simp only [transition, Row.eval, hl, hm, ht, Bool.cond_true, hits_prev]
  rw [traj, tour_succ]
  rcases tour M p.q O i with ⟨u, v⟩
  by_cases h : Adj (next M p.q O) u v
  · rw [step_pos h]
    dsimp only
    rw [dec_inc, cross_pos h.symm]
  · rw [step_neg h]
    dsimp only
    rw [dec_inc, cross_neg h]

end OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

/-! ## Uniformity of the local trajectory transitions. -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.Query

open Filter NC

variable {α : Type} {C : Ctx α}

namespace Args

def data (p : Args) := (p.q, p.n, p.addr, p.prog)

noncomputable instance : Encode Args := .via data

variable {p : α → Args}

@[nc] theorem runs_mk {q n a g : α → ℕ} (hq : Runs .nc C q) (hn : Runs .nc C n)
    (ha : Runs .nc C a) (hg : Runs .nc C g) :
    Runs .nc C (fun i => mk (q i) (n i) (a i) (g i)) :=
  hq.pair (hn.pair (ha.pair hg))

theorem runs_data (h : Runs .nc C p) : Runs .nc C (fun a => (p a).data) := h

@[nc] theorem runs_q (h : Runs .nc C p) : Runs .nc C (fun a => (p a).q) :=
  (runs_data h).fst

@[nc] theorem runs_n (h : Runs .nc C p) : Runs .nc C (fun a => (p a).n) :=
  (runs_data h).snd.fst

@[nc] theorem runs_addr (h : Runs .nc C p) : Runs .nc C (fun a => (p a).addr) :=
  (runs_data h).snd.snd.fst

@[nc] theorem runs_prog (h : Runs .nc C p) : Runs .nc C (fun a => (p a).prog) :=
  (runs_data h).snd.snd.snd

end Args

variable (M : Machine) {q z : α → ℕ} {p : α → Args}

@[nc] theorem runs_depth (hq : Runs .nc C q) : Runs .nc C (fun a => depth M (q a)) := by
  unfold depth; nc

@[nc] theorem poly_depth (hq : C.Poly q) : C.Poly (fun a => depth M (q a)) := by
  unfold depth; nc

@[nc] theorem runs_count (hq : Runs .nc C q) (bq : C.Poly q) :
    Runs .nc C (fun a => count M (q a)) := by
  unfold count; nc

@[nc] theorem runs_rounds (hq : Runs .nc C q) (bq : C.Poly q) :
    Runs .nc C (fun a => rounds M (q a)) := by
  unfold rounds; nc

@[nc] theorem runs_high (hq : Runs .nc C q) : Runs .nc C (fun a => high M (q a)) := by
  unfold high; nc

@[nc] theorem poly_high (hq : C.Poly q) : C.Poly (fun a => high M (q a)) := by
  unfold high; nc

@[nc] theorem runs_width (hq : Runs .nc C q) : Runs .nc C (fun a => width M (q a)) := by
  unfold width; nc

@[nc] theorem poly_width (hq : C.Poly q) : C.Poly (fun a => width M (q a)) := by
  unfold width; nc

private theorem run_cfg (hq : Runs .nc C q) (bq : C.Poly q)
    {x : α → M.Config} (hpc : Runs .nc C (fun a => pc M (x a).1))
    (hv : ∀ r, Runs .nc C (fun a => (x a).2 r)) :
    Runs .nc C (fun a => (cfg M (q a) (x a)).val) := by
  have hp (rs) : Runs .nc C (fun a => pack M (q a) rs (x a)) := by
    induction rs with
    | nil => exact hpc.finVal
    | cons r rs ih => exact (hv r).add ((hq.two_pow bq).mul ih)
  exact ((hp (regs M)).add (Runs.const 2)).mod (runs_count M hq bq)

@[local nc] private theorem run_mark (h : Runs .nc C p) (bq : C.Poly (fun a => (p a).q)) :
    Runs .nc C (fun a => (mark M (p a)).val) := by
  unfold mark
  refine run_cfg M (Args.runs_q h) bq (Runs.const (pc M M.start)) (fun r => ?_)
  dsimp only [Machine.init]
  nc

private theorem runRoot (b : Bool) :
    Runs .nc C (fun a => (root M (q a) b).val) := by
  simp only [val_root]
  exact Runs.const _

open Classical in
private theorem run_update {v : α → M.Reg → ℕ}
    (hv : ∀ r, Runs .nc C (fun a => v a r)) (r : M.Reg) (hz : Runs .nc C z) (j : M.Reg) :
    Runs .nc C (fun a => Function.update (v a) r (z a) j) := by
  by_cases h : j = r
  · simpa [h]
  · simpa only [Function.update_of_ne h] using hv j

private theorem run_decode (hq : Runs .nc C q) (hz : Runs .nc C z) :
    Runs .nc C (fun a => pc M (decode M (q a) (z a)).1) ∧
    ∀ r, Runs .nc C (fun a => (decode M (q a) (z a)).2 r) := by
  have hu (rs) {y} (hy : Runs .nc C y) :
      Runs .nc C (fun a => (unpack M (q a) rs (y a)).1) ∧
      ∀ r, Runs .nc C (fun a => (unpack M (q a) rs (y a)).2 r) := by
    induction rs generalizing y with
    | nil =>
      exact ⟨Runs.finMk (hy.mod (Runs.const _)), fun _ => Runs.const 0⟩
    | cons r rs ih =>
      obtain ⟨hp, hv⟩ := ih (hy.div_two_pow hq)
      exact ⟨hp, run_update M hv r (hy.low hq)⟩
  simpa only [decode, Equiv.apply_symm_apply] using
    hu (regs M) (hz.sub (Runs.const 2))

private theorem bindPC {u : α → M.PC} (hu : Runs .nc C (fun a => pc M (u a)))
    {f : α → M.PC → ℕ} (h : ∀ i, Runs .nc C (fun a => f a i)) :
    Runs .nc C (fun a => f a (u a)) := by
  simpa only [Equiv.symm_apply_apply] using
    hu.finite_bind (g := fun a i => f a ((pc M).symm i)) (fun _ => h _)

@[local nc] private theorem run_probe (hq : Runs .nc C q) (hz : Runs .nc C z) :
    Runs .nc C (fun a => probe M (q a) (z a)) := by
  obtain ⟨hpc, hv⟩ := run_decode M hq hz
  dsimp only [probe]
  refine (bindPC M hpc (f := fun a i =>
    address M (decode M (q a) (z a)).2 (M.instr i)) ?_).low hq
  intro i
  cases M.instr i <;> first | exact Runs.const 0 | exact hv _

private theorem run_result (hq : Runs .nc C q) (bq : C.Poly q)
    {v : α → M.Reg → ℕ} (hv : ∀ r, Runs .nc C (fun a => v a r))
    {u : α → Bool} (hu : Runs .nc C u) (i : Instr M.Reg M.PC) :
    Runs .nc C (fun a => (toVertex M (q a) (i.step (fun _ => u a) (v a))).val) := by
  cases i <;> dsimp only [Instr.step, toVertex]
  case push k => exact run_cfg M hq bq (Runs.const (pc M k)) (run_update M hv _ (by nc))
  case pop r k =>
    exact run_cfg M hq bq
      (((hv r).testBit (Runs.const 0)).finite (fun b => pc M (k b)))
      (run_update M hv _ (by nc))
  case zero =>
    refine run_cfg M hq bq ?_ hv
    simp only [apply_ite (pc M)]
    nc
  case copy k => exact run_cfg M hq bq (Runs.const (pc M k)) (run_update M hv _ (hv _))
  case clear k => exact run_cfg M hq bq (Runs.const (pc M k)) (run_update M hv _ (Runs.const _))
  case ask _ k => exact run_cfg M hq bq (hu.finite (fun b => pc M (k b))) hv
  case halt => exact runRoot M _

@[local nc 2000] private theorem run_localStep (hq : Runs .nc C q) (bq : C.Poly q)
    (hz : Runs .nc C z) {u : α → Bool} (hu : Runs .nc C u) :
    Runs .nc C (fun a => (localStep M (q a) (z a) (u a)).val) := by
  obtain ⟨hpc, hv⟩ := run_decode M hq hz
  simp only [localStep, Machine.step, apply_ite Fin.val]
  exact (hz.lt (Runs.const _)).ite (hz.mod (runs_count M hq bq))
    (bindPC M hpc (f := fun a i =>
      (toVertex M (q a) ((M.instr i).step (fun _ => u a)
        (decode M (q a) (z a)).2)).val)
      (fun _ => run_result M hq bq hv hu _))

@[local nc] private theorem run_cross (hq : Runs .nc C q) (bq : C.Poly q)
    {u v : α → ℕ} (hu : Runs .nc C u) (hv : Runs .nc C v)
    {b} (hb : Runs .nc C b) :
    Runs .nc C (fun a => cross M (q a) (u a) (v a) (b a)) := by
  unfold cross; nc

/-- Probes and fixed-answer values computable in NC. -/
structure FastRow (C : Ctx α) (r : α → Row) : Prop where
  left : Runs .nc C (fun a => (r a).left)
  right : Runs .nc C (fun a => (r a).right)
  result (b) : Runs .nc C (fun a => (r a).result b)

theorem fast_transition (hp : Runs .nc C p) (bq : C.Poly (fun a => (p a).q))
    (back : Bool) (hz : Runs .nc C z) :
    FastRow C (fun a => transition M (p a) back (z a)) where
  left := by dsimp only [transition, low]; nc
  right := by dsimp only [transition, mid, decVal]; nc
  result b := by
    dsimp only [transition, join, low, mid, top, decVal, incVal, prevCount, bump]
    nc

end OAI.MathematicalPhysics.NewtonianGravity.Rev.Query
