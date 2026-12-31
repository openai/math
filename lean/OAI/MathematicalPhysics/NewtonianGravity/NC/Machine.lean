module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Deterministic machines and configuration counting

`Halts.inTime`: space `w` implies log-time at most `w + O(log(w+2))`.
In particular a rate bound on space is also a rate bound on log-time.

`evalBudget`: a convenient total evaluator, with the simpler (looser)
timeout for an individual-width bound on each register.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

namespace Machine

variable (M : Machine)

theorem init_pc (n addr prog : ℕ) : (M.init n addr prog).1 = M.start := rfl

theorem init_reg (n addr prog : ℕ) (i : Fin 3) :
    (M.init n addr prog).2 (M.input i) =
      (if i = 0 then n else if i = 1 then addr else prog) := by
  simp only [init, M.input.injective.eq_iff]
  split
  · rfl
  split
  · rfl
  rw [ite_eq_left (by omega)]

variable {M} {O O' : ℕ → Bool} {s s' : Set ℕ} {w w' : ℕ} {x : M.Config} {b : Bool}

theorem Halts.ok (h : M.Halts O w s x b) : M.OK w s x := by
  cases h <;> assumption

theorem OK.mono (h : M.OK w s x) (hw : w ≤ w') (hs : s ⊆ s') : M.OK w' s' x := by
  refine ⟨h.1.trans hw, ?_⟩
  revert hs
  generalize he : M.instr x.1 = i
  have hr : Instr.reads s x.2 i := he ▸ h.2
  cases i <;> intro hs
  all_goals first | trivial | exact hs hr

theorem Halts.mono (h : M.Halts O w s x b) (hw : w ≤ w') (hs : s ⊆ s') :
    M.Halts O w' s' x b := by
  induction h with
  | done hok hstep => exact .done (hok.mono hw hs) hstep
  | next hok hstep _ ih => exact .next (hok.mono hw hs) hstep ih

theorem OK.step_eq (h : M.OK w s x) (he : Set.EqOn O O' s) :
    M.step O x = M.step O' x := by
  unfold step
  have hr := h.2
  generalize M.instr x.1 = i at *
  cases i <;> try rfl
  simp only [Instr.step]
  rw [he hr]

theorem Halts.congr (h : M.Halts O w s x b) (he : Set.EqOn O O' s) :
    M.Halts O' w s x b := by
  induction h with
  | done hok hstep => exact .done hok ((hok.step_eq he).symm.trans hstep)
  | next hok hstep _ ih => exact .next hok ((hok.step_eq he).symm.trans hstep) ih

variable (M)

/-- Exact step count, including the final halt instruction. -/
inductive InTime (O : ℕ → Bool) (w : ℕ) (s : Set ℕ) : M.Config → Bool → ℕ → Prop
  | done {x : M.Config} {b : Bool} : M.OK w s x → M.step O x = .inl b → InTime O w s x b 1
  | next {x y : M.Config} {b : Bool} {t : ℕ} : M.OK w s x → M.step O x = .inr y →
      InTime O w s y b t → InTime O w s x b (t+1)

variable {M} {t : ℕ}

theorem Halts.hasTime (h : M.Halts O w s x b) : ∃ t, M.InTime O w s x b t := by
  induction h with
  | done hok hstep => exact ⟨_, .done hok hstep⟩
  | next hok hstep _ ih =>
    obtain ⟨_, ht⟩ := ih
    exact ⟨_, .next hok hstep ht⟩

theorem InTime.halts (h : M.InTime O w s x b t) : M.Halts O w s x b := by
  induction h with
  | done hok hstep => exact .done hok hstep
  | next hok hstep _ ih => exact .next hok hstep ih

theorem InTime.unique (h : M.InTime O w s x b t) {b' t'} (h' : M.InTime O w' s' x b' t') :
    b = b' ∧ t = t' := by
  induction h generalizing t' with
  | done hok hstep =>
    cases h' with
    | done _ hstep' => exact ⟨Sum.inl.inj (hstep.symm.trans hstep'), rfl⟩
    | next _ hstep' => cases hstep.symm.trans hstep'
  | next hok hstep _ ih =>
    cases h' with
    | done _ hstep' => cases hstep.symm.trans hstep'
    | next _ hstep' ht =>
      cases hstep.symm.trans hstep'
      exact ⟨(ih ht).1, congrArg Nat.succ (ih ht).2⟩

theorem Halts.unique (h : M.Halts O w s x b) {b'} (h' : M.Halts O w' s' x b') : b = b' := by
  obtain ⟨_, ht⟩ := h.hasTime
  obtain ⟨_, ht'⟩ := h'.hasTime
  exact (ht.unique ht').1

private theorem InTime.suffix (h : M.InTime O w s x b t) {i} (hi : i < t) :
    ∃ y, M.InTime O w s y b (i+1) := by
  induction h with
  | done hok hstep =>
    have : i = 0 := by omega
    subst i
    exact ⟨_, .done hok hstep⟩
  | next hok hstep hy ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact ih h
    · subst i
      exact ⟨_, .next hok hstep hy⟩

private theorem InTime.bound (h : M.InTime O w s x b t) {α : Type*} [Fintype α]
    (read : α → M.Config)
    (cover : ∀ y : M.Config, bitSpace y.2 ≤ w → ∃ a, read a = y) :
    t ≤ Fintype.card α := by
  have hall : ∀ i : Fin t, ∃ a, M.InTime O w s (read a) b (i.val+1) := by
    intro i
    obtain ⟨y, hy⟩ := h.suffix i.isLt
    obtain ⟨a, rfl⟩ := cover y hy.halts.ok.1
    exact ⟨a, hy⟩
  choose a ha using hall
  rw [← Fintype.card_fin t]
  apply Fintype.card_le_of_injective a
  intro i j e
  have hi := ha i
  rw [e] at hi
  exact Fin.ext (Nat.succ.inj (hi.unique (ha j)).2)

theorem reg_size_le {R : Type} [Fintype R] (v : R → ℕ) (r : R) :
    (v r).size ≤ bitSpace v :=
  Finset.single_le_sum (f := fun a => (v a).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Bits to cover configurations with total bit space at most `w`. -/
def timeoutBits (M : Machine) (w : ℕ) :=
  w + ((Fintype.card M.PC).size + Fintype.card M.Reg * w.size)

theorem InTime.time_bound (h : M.InTime O w s x b t) : t ≤ 2 ^ M.timeoutBits w := by
  classical
  let S := {d : M.Reg → Fin (w+1) // (∑ i, (d i).val) ≤ w}
  let V (d : S) := (i : M.Reg) → Fin (2 ^ (d.val i).val)
  let read : M.PC × Sigma V → M.Config := fun a =>
    (a.1, fun i => (a.2.2 i).val)
  have hread : ∀ y : M.Config, bitSpace y.2 ≤ w → ∃ a, read a = y := by
    intro y hy
    let d : S :=
      ⟨fun i => ⟨_, Nat.lt_succ_iff.mpr ((reg_size_le y.2 i).trans hy)⟩, hy⟩
    exact ⟨(y.1, ⟨d, fun i => ⟨_, Nat.lt_size_self (y.2 i)⟩⟩), rfl⟩
  have hv (d : S) : Fintype.card (V d) ≤ 2 ^ w := by
    simp only [V, Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right (by decide) d.property

  have hs : Fintype.card S ≤ 2 ^ (Fintype.card M.Reg * w.size) := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _) _
  apply (h.bound read hread).trans
  rw [Fintype.card_prod, Fintype.card_sigma, timeoutBits, pow_add, pow_add,
    mul_comm (2 ^ w), mul_assoc]
  apply Nat.mul_le_mul (Nat.lt_size_self _).le
  apply (Finset.sum_le_sum (fun d _ => hv d)).trans
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

theorem Halts.inTime (h : M.Halts O w s x b) :
    ∃ t, M.InTime O w s x b t ∧ t ≤ 2 ^ M.timeoutBits w := by
  obtain ⟨t, ht⟩ := h.hasTime
  exact ⟨t, ht, ht.time_bound⟩

/-- Same log-time rate. -/
theorem timeout_rate (M : Machine) {l : Filter α} {n space} {r}
    (h : RateBound l n r space) :
    RateBound l n r (fun a => M.timeoutBits (space a)) :=
  h.add_zero (Polylog.rate ((IsPoly.const _).add ((IsPoly.const _).mul h.poly.size_polylog)))

/-! ### A padded evaluator -/

variable (M)

def Fits (k : ℕ) (x : M.Config) : Prop := ∀ r, (x.2 r).size ≤ k

open Classical in
def cut (k : ℕ) (x : M.Config) : Bool ⊕ M.Config :=
  if M.Fits k x then .inr x else .inl false

/-- A transition for use on configurations whose registers each have at most
`k` bits. Overflow halts with zero. -/
def stepBound (k : ℕ) (O : ℕ → Bool) (x : M.Config) : Bool ⊕ M.Config :=
  (M.step O x).elim Sum.inl (M.cut k)

/-- Run from the supplied state, already checked, until halt or timeout.
The **initial** state should be clipped externally via `cut`. -/
def run (k : ℕ) (O : ℕ → Bool) : ℕ → M.Config → Bool
  | 0, _ => false
  | fuel+1, x => (M.stepBound k O x).elim id (run k O fuel)

def configBits (k : ℕ) :=
  (Fintype.card M.PC).size + Fintype.card M.Reg * k

/-- Total evaluator. -/
def evalBudget (k : ℕ) (O : ℕ → Bool) (x : M.Config) : Bool :=
  (M.cut k x).elim id (M.run k O (2 ^ M.configBits k))

variable {M} {k : ℕ}

theorem Fits.cut (h : M.Fits k x) : M.cut k x = .inr x := ite_eq_left h

theorem Halts.fits (h : M.Halts O w s x b) (hle : w ≤ k) : M.Fits k x :=
  fun r => (reg_size_le x.2 r).trans (h.ok.1.trans hle)

theorem InTime.run (h : M.InTime O w s x b t) (hle : w ≤ k) {fuel : ℕ} (hf : t ≤ fuel) :
    M.run k O fuel x = b := by
  induction h generalizing fuel with
  | done _ hstep =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      rw [Machine.run, stepBound, hstep]
      rfl
  | next _ hstep hy ih =>
    cases fuel with
    | zero => cases hf
    | succ _ =>
      rw [Machine.run, stepBound, hstep, Sum.elim_inr, (hy.halts.fits hle).cut, Sum.elim_inr]
      exact ih (Nat.le_of_succ_le_succ hf)

theorem InTime.time_config (h : M.InTime O w s x b t) (hle : w ≤ k) :
    t ≤ 2 ^ M.configBits k := by
  classical
  let read : (M.PC × (M.Reg → Fin (2^k))) → M.Config :=
    fun p => (p.1, fun r => (p.2 r).val)
  have hread : ∀ y : M.Config, bitSpace y.2 ≤ w → ∃ a, read a = y := by
    intro y hy
    exact ⟨(y.1, fun r => ⟨y.2 r, Nat.size_le.mp ((reg_size_le _ _).trans (hy.trans hle))⟩), rfl⟩
  apply (h.bound read hread).trans
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, configBits, pow_add, ← pow_mul,
    mul_comm k]
  exact Nat.mul_le_mul_right _ (Nat.lt_size_self _).le

theorem Halts.evalBudget (h : M.Halts O w s x b) (hle : w ≤ k) : M.evalBudget k O x = b := by
  obtain ⟨_, ht⟩ := h.hasTime
  rw [Machine.evalBudget, (h.fits hle).cut]
  exact ht.run hle (ht.time_config hle)

end Machine

/-- Eventual locality: the answer is a function of size and input alone. -/
theorem Runs.local [Encode β] {C : Ctx α} {x : α → β} (h : Runs m C x) :
    ∃ S ∈ C.l, ∀ a ∈ S, ∀ b ∈ S, C.n a = C.n b → C.inp a = C.inp b → x a = x b := by
  cases m with
  | nc =>
    rw [Runs, Computes] at h
    obtain ⟨F, _, hx⟩ := h
    refine ⟨_, hx, fun a ha b hb hn hi => Encode.inj (Nat.eq_of_testBit_eq fun i => ?_)⟩
    have ea := congrFun ha i
    rw [hn, hi] at ea
    exact ea.symm.trans (congrFun hb i)
  | rate =>
    rw [Runs, Computes] at h
    obtain ⟨M, k, _, _, _, hx⟩ := h
    refine ⟨_, hx, fun a ha b hb hn hi => Encode.inj (Nat.eq_of_testBit_eq fun i => ?_)⟩
    obtain ⟨sa, ea⟩ := ha
    obtain ⟨sb, eb⟩ := hb
    rw [hn] at sa ea
    rcases lt_or_ge i ((C.n b+2)^k) with lt | ge
    · rw [hi] at ea
      exact (ea i lt).unique (eb i lt)
    · exact (testBit_of_size_le (sa.trans ge)).trans (testBit_of_size_le (sb.trans ge)).symm

/-! ### Universal machine interface -/

/-- A universal machine: simulates each machine given an appropriate
program index, with a fixed multiplicative space overhead and an additive
overhead depending only on the interpreted machine. -/
def Machine.Universal (U : Machine) (K : ℕ) : Prop :=
  ∀ M : Machine, ∃ prog d : ℕ, ∀ O w s n i b,
    M.Halts O w s (M.init n i 0) b →
    U.Halts O (K*w+d) s (U.init n i prog) b

/-- Use a universal machine to compute any `.rate` answer, with log-time
and space rates scaled by its fixed cost factor. Via `Halts.evalBudget`,
the budgeted evaluation is also correct for any width covering the space
bound. -/
theorem Runs.universal [Encode β] {C : Ctx α} {x : α → β} {r} (h : Runs (.rate r) C x)
    {U : Machine} {K} (u : U.Universal K) :
    ∃ (prog k j : ℕ) (space : α → ℕ),
      RateBound C.l C.n (K * max 0 r) space ∧
      ∀ᶠ a in C.l,
        (code (x a)).size ≤ (C.n a + 2)^k ∧
        ∀ i, i < (C.n a + 2)^k →
          U.Halts (C.inp a).testBit (space a) (Set.Iio ((C.n a + 2)^j))
            (U.init (C.n a) i prog) ((code (x a)).testBit i) := by
  rw [Runs, Computes] at h
  obtain ⟨M, k, j, w, hw, h⟩ := h
  obtain ⟨prog, d, uM⟩ := u M
  exact ⟨prog, k, j, _, (hw.nsmul _).add_zero (RateBound.const _),
    h.mono fun _ ha => ⟨ha.1, fun i hi => uM _ _ _ _ i _ (ha.2 i hi)⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC
