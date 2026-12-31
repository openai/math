module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Light
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import Mathlib.Data.Fintype.Prod

/-!
# Power laws: a Turing machine formulation

To clarify coverage by `Light`, this file gives one formal bridge
for the hypothesis in Paper I, "Power laws from computable
approximations" (also Paper IV §7).

Here is our choice of a textbook model and encoding conventions.
These are only to make the hypothesis precise; we don't address
equivalences between models or encodings.

* Use deterministic single-tape Turing machines. Half-infinite tape,
  can detect the left boundary; left move there stays at the boundary.
  Input binary k, little endian (`k.size` symbols) then blank.
* Dyadic output sign × numerator × 2^(-exponent), with numerator and
  exponent natural. Plain binary padded to `B*k` bits each, little endian,
  on two tracks of the tape, with the sign also read at cell 0. Just specify
  decoding of bits from symbols. The padding bound `B` is part of the setup.
* Use all k ≥ 1. Error at most 2^(-k). Space is bounded by a constant times
  2^k, i.e. the head stays in this many cells (fixed finite alphabet).
* No time bound need be given.

`Light.ofTM` shows this implies `Light`. For the simulation we just
follow the head; in particular we don't need any complexity-class
equivalence.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.TM
open Filter NC

@[expose] public section

inductive Move
  | left
  | right
  | stay

def Move.apply : Move → ℕ → ℕ
  | .left, i => i - 1
  | .right, i => i + 1
  | .stay, i => i

structure Config (q s : ℕ) where
  state : Fin q
  head : ℕ
  tape : ℕ → Fin s

/-- Conventional states and symbols numbered from zero. The two input
symbols and blank may of course be chosen distinct; we do not require it.
The last argument of `delta` signals the leftmost cell. -/
structure Program (q s : ℕ) where
  blank : Fin s
  input : Bool → Fin s
  start : Fin q
  halt : Fin q → Bool
  delta : Fin q → Fin s → Bool → Fin q × Fin s × Move

structure Format (s : ℕ) where
  bound : ℕ
  negative : Fin s → Bool
  numerator : Fin s → Bool
  exponent : Fin s → Bool

variable {q s : ℕ} (M : Program q s)

def Program.initial (k : ℕ) : Config q s :=
  ⟨M.start, 0, fun i => if i < k.size then M.input (k.testBit i) else M.blank⟩

def Program.step (x : Config q s) : Config q s :=
  let d := M.delta x.state (x.tape x.head) (decide (x.head = 0))
  ⟨d.1, d.2.2.apply x.head, fun i => if i = x.head then d.2.1 else x.tape i⟩

/-- Only through the first halt is relevant. -/
def Program.run (k : ℕ) : ℕ → Config q s
  | 0 => M.initial k
  | i + 1 => M.step (Program.run k i)

def Format.read (F : Format s) (k : ℕ) (t : ℕ → Fin s) : ℝ :=
  (if F.negative (t 0) then (-1 : ℝ) else 1) *
    bits (F.bound * k) (fun i => F.numerator (t i)) /
    2 ^ bits (F.bound * k) (fun i => F.exponent (t i))

/-- Machine hypothesis in this convention. See file header. -/
def Program.Approximates (x : ℝ) : Prop :=
  ∃ (F : Format s) (A : ℕ), ∀ k, 1 ≤ k → ∃ n,
    (∀ i ≤ n, (M.run k i).head < A * 2 ^ k ∧
      (M.halt (M.run k i).state ↔ i = n)) ∧
    |x - F.read k (M.run k n).tape| ≤ (2 ^ k)⁻¹

end

/-! ## Simulation

* `w` is the number of cells to retain. We will take it large enough
  for both work and output (head within first `w` cells; requested output
  symbols also there).
* Each step of the snapshot simulation uses just NC here.
* The whole loop is for the space-rate model, via `Runs.rate_loop`,
  since `w` (hence the state size) can be linear in size.
* We read the output as in `Format.read`, paying attention to the
  denominator: exponent may be large, but is still polynomial in
  size (its bit length is at most the word length `F.bound * k`).
-/

variable {q s : ℕ} {α : Type} {C : Ctx α} {m : Mode}

/-- Retain just the first `w` cells. -/
private def snapshot (w : ℕ) (x : Config q s) :=
  (x.state, x.head, List.ofFn (fun i : Fin w => x.tape i))

private lemma snapshot_size {w : ℕ} (x : Config q s) (hx : x.head < w) :
    (code (snapshot w x)).size ≤
      2 * (q + 2 * (w + 2 * ((s + 1) * w))) := by
  have size (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  refine (size_code_pair ..).trans ?_
  gcongr
  refine max_le ?_ ?_
  · exact (size x.state.val).trans (x.state.isLt.le.trans (Nat.le_add_right ..))
  · refine (size_code_pair ..).trans ((Nat.mul_le_mul_left _ (max_le ?_ ?_)).trans
      (Nat.le_add_left ..))
    · exact (size x.head).trans (hx.le.trans (Nat.le_add_right ..))
    · refine (size_code_list_le (w := s) (fun i _ => (size i.val).trans i.isLt.le)).trans ?_
      rw [List.length_ofFn, Nat.mul_comm w]
      exact Nat.le_add_left ..

variable {w : α → ℕ} {x : α → Config q s}

private lemma tape_access (h : Runs m C (fun a => snapshot (w a) (x a))) {i : α → ℕ}
    (hi : Runs m C i) (hw : ∀ᶠ a in C.l, i a < w a) :
    Runs m C (fun a => (x a).tape (i a)) := by
  refine (h.snd.snd.getElem?_list hi).of_some (hw.mono ?_)
  intro a ha
  dsimp only [snapshot]
  rw [List.getElem?_eq_getElem (by simpa using ha), List.getElem_ofFn]

private lemma runs_step (M : Program q s) (rw : Runs .nc C w) (pw : C.Poly w)
    (hb : ∀ᶠ a in C.l, (x a).head < w a)
    (hx : Runs .nc C (fun a => snapshot (w a) (x a))) :
    Runs .nc C (fun a => snapshot (w a) (M.step (x a))) := by
  let view (c : Config q s) := (c.state, c.tape c.head, decide (c.head = 0))
  have rh : Runs .nc C (fun a => (x a).head) := hx.snd.fst
  have hv : Runs .nc C (fun a => view (x a)) :=
    hx.fst.pair ((tape_access hx rh hb).pair ((rh.eq (Runs.const _)).decide))
  let d (v : Fin q × Fin s × Bool) := M.delta v.1 v.2.1 v.2.2
  refine Runs.pair (hv.finite fun v => (d v).1) (Runs.pair ?_ (Runs.ofFn rw pw ?_))
  · refine hv.finite_bind (g := fun a v => (d v).2.2.apply (x a).head) ?_
    intro v
    cases (d v).2.2 <;> simp only [Move.apply] <;> nc
  · intro _ D p e i hi
    exact (hi.eq (rh.lift e)).ite
      ((hv.lift e).finite fun v => (d v).2.1)
      (tape_access (hx.lift e) hi (Eventually.of_forall fun a => (i a).isLt))

private lemma simulate (M : Program q s)
    {k n : α → ℕ} (rk : Runs .nc C k)
    (rw : Runs .nc C w) (pw : C.Poly w) {r : ℝ} (bw : RateBound C.l C.n r w)
    (h : ∀ a i, i ≤ n a →
      (M.run (k a) i).head < w a ∧
      (M.halt (M.run (k a) i).state ↔ i = n a)) :
    ∃ R, Runs (.rate R) C (fun a => snapshot (w a) (M.run (k a) (n a))) := by
  have bound := ((RateBound.const q).add
    ((bw.add ((bw.nsmul (s + 1)).nsmul 2)).nsmul 2)).nsmul 2
  refine ⟨_, Runs.rate_loop (fun a i => snapshot (w a) (M.run (k a) i)) n bound
    (Eventually.of_forall fun a i hi => snapshot_size _ (h a i hi).1)
    (Runs.up ?_) ?_ ?_ le_rfl⟩
  · simp only [snapshot, Program.run, Program.initial]
    refine Runs.pair (Runs.const _) (Runs.pair (Runs.const _) (Runs.ofFn rw pw ?_))
    intro _ _ _ e i hi
    have hr := rk.lift e
    exact (hi.lt hr.size).ite ((hr.testBit hi).finite M.input) (Runs.const _)
  · intro _ _ p _ i hi hx
    exact ((hx.fst.finite (fun s => M.halt s = true)).iff_congr
      (hi.mono fun a ha => (h (p a) (i a) ha).2)).up
  · intro _ _ _ e i hi hx
    simp only [Program.run]
    exact (runs_step M (rw.lift e) (e.poly pw)
      (hi.mono fun a ha => (h _ _ ha.le).1) hx).up

private lemma output (F : Format s)
    (h : Runs m C (fun a => snapshot (w a) (x a)))
    {k : α → ℕ} (rk : Runs .nc C k) (small : C.Poly (fun a => 2 ^ (F.bound * k a)))
    (hw : ∀ a, F.bound * k a < w a) :
    RunsQ m C (fun a => F.read (k a) (x a).tape) := by
  have word (d : Fin s → Bool) :
      Runs m C (fun a => bits (F.bound * k a) (fun i => d ((x a).tape i))) := by
    apply Runs.bits (((Runs.const _).mul rk).up)
      (small.mono (Eventually.of_forall fun _ => Nat.lt_two_pow_self.le))
    intro _ _ p e i hi hib
    exact (tape_access (h.lift e) hi.up (hib.mono fun a hi => hi.trans (hw (p a)))).finite d
  have neg := (tape_access h (Runs.const 0)
    (Eventually.of_forall fun a => (Nat.zero_le _).trans_lt (hw a))).finite F.negative
  unfold Format.read
  refine (RunsQ.mul ?_ ?_).div
    (RunsQ.pow ?_ (word F.exponent)
      (small.mono (Eventually.of_forall fun _ => (Nat.size_le.mp (size_bits ..)).le)))
  all_goals nc

/-- Turing-machine sufficient condition for `Light`. See file header
for model conventions. -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.One.Light.ofTM {M : Program q s} {γ : ℝ}
    (h : M.Approximates γ) : Light γ := by
  obtain ⟨F, A, h⟩ := h
  -- Always run at k + 1, including for k=0, since positive k is required.
  choose n hn he using (fun k => h (k + 1) (Nat.succ_pos k))
  have rn : Runs .nc lightCtx (fun k => 2 ^ k) := Runs.n
  have pn : lightCtx.Poly (fun k => 2 ^ k) := IsPoly.self
  have rk : Runs .nc lightCtx (fun k => k + 1) := by simpa only [Nat.size_pow] using rn.size
  let w k := (A * 2 + F.bound) * 2 ^ k + 1
  have hw k : A * 2 ^ (k + 1) ≤ w k ∧ F.bound * (k + 1) < w k := by
    simp only [w, add_mul, pow_succ, ← mul_assoc]
    rw [mul_right_comm A (2 ^ k)]
    exact ⟨by omega, Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ Nat.lt_two_pow_self).trans
      (Nat.le_add_left ..))⟩
  obtain ⟨R, hr⟩ := simulate M rk (w := w) (n := n)
    (((Runs.const _).mul rn).succ)
    (((IsPoly.const _).mul pn).succ)
    ((RateBound.self.nsmul _).add (.const 1)) fun k i hi =>
      ⟨(hn k i hi).1.trans_le (hw k).1, (hn k i hi).2⟩
  refine ⟨R, _, output F hr rk ?_ (fun k => (hw k).2), fun k => (he k).trans ?_⟩
  · simp only [mul_comm F.bound, pow_mul, pow_succ]
    exact (pn.mul (.const 2)).pow _
  · exact inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_right₀ one_le_two (Nat.le_succ _))

end OAI.MathematicalPhysics.NewtonianGravity.One.TM
