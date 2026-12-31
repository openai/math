module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Longer computations in space-rate mode

* Index loop `Runs.rate_iter`.
* `Runs.rate_sum_nat`, `Runs.rate_sum_int`: sum exponentially many integers,
  charging only a constant times the rate of the index *length*, in addition
  to summand cost. Rather than store an accumulator of potentially large
  polynomial size, sum the columns separately.
* Applications with universal machines: padded specialization and
  `Runs.evalBudget`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

variable {C : Ctx α} {r v : ℝ} {w len : α → ℕ}

namespace Runs

/-- Space-rate iteration with explicitly computable count. The state
length and index length can be bounded by a common width. -/
theorem rate_iter [Encode β] (x : α → ℕ → β)
    (hl : Runs (.rate r) C len)
    (bw : RateBound C.l C.n v w)
    (bl : ∀ᶠ a in C.l, (len a).size ≤ w a)
    (bx : ∀ᶠ a in C.l, ∀ i ≤ len a, (code (x a i)).size ≤ w a)
    (hs : Runs (.rate r) C (fun a => x a 0))
    (hstep : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ a in D.l, i a < len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs (.rate r) D (fun a => x (p a) (i a+1)))
    (hr : 0 ≤ r) :
    Runs (.rate (r + 16*v)) C (fun a => x a (len a)) := by
  have he : (8:ℝ) * (↑(2:ℕ) * v) = 16 * v := by
    push_cast
    ring
  rw [← he]
  refine (rate_loop (fun a i => (i, x a i)) len (bw.nsmul 2) ?_
    ((const 0).pair hs) ?_ ?_ hr).snd
  · filter_upwards [bl, bx] with a h₁ h₂ i hi
    exact (size_code_pair ..).trans (Nat.mul_le_mul_left _
      (max_le ((Nat.size_le_size hi).trans h₁) (h₂ _ hi)))
  · intro _ _ _ e _ _ h
    exact h.fst.up.eq (hl.lift e)
  · intro _ _ _ e _ hil h
    exact h.fst.succ.up.pair (hstep e h.fst hil h.snd)

/-- Count true bits. -/
theorem rate_count (hl : Runs (.rate r) C len)
    (bl : RateBound C.l C.n v (fun a => (len a).size))
    {b : α → ℕ → Bool} (hb : Each (.rate r) C len b)
    (hr : 0 ≤ r) :
    Runs (.rate (r + 16*v)) C
      (fun a => ∑ i ∈ Finset.range (len a), (b a i).toNat) := by
  refine rate_iter (fun a j => ∑ i ∈ Finset.range j, (b a i).toNat) hl bl
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun a j hj => ?_) ?_ ?_ hr
  · rw [code_nat]
    apply Nat.size_le_size
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => Bool.toNat_le _)).trans ?_
    simpa using hj
  · simp only [Finset.sum_range_zero]
    exact const _
  · intro _ _ _ e _ hi hil h
    simp only [Finset.sum_range_succ]
    exact h.up.add (hb e hi hil).bool_toNat

private theorem by_column (n w : ℕ) (x : ℕ → ℕ) (h : ∀ i < n, (x i).size ≤ w) :
    (∑ j ∈ Finset.range w,
      (∑ i ∈ Finset.range n, ((x i).testBit j).toNat) <<< j) =
    ∑ i ∈ Finset.range n, x i := by
  simp only [Nat.shiftLeft_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Eq.trans ?_ ((sum_testBit (x i) w).trans
    (Nat.mod_eq_of_lt (Nat.size_le.mp (h i (Finset.mem_range.mp hi)))))
  refine Finset.sum_congr rfl fun j _ => ?_
  cases (x i).testBit j <;> simp

theorem rate_sum_nat (hl : Runs (.rate r) C len)
    (bl : RateBound C.l C.n v (fun a => (len a).size))
    {x : α → ℕ → ℕ} (hx : Each (.rate r) C len x)
    (hr : 0 ≤ r) :
    Runs (.rate (r + 16*v)) C (fun a => ∑ i ∈ Finset.range (len a), x a i) := by
  obtain ⟨k, hk⟩ := hx.small hl.small
  refine (sum_nat (base k) (IsPoly.base k)
    (f := fun a j => (∑ i ∈ Finset.range (len a), ((x a i).testBit j).toNat) <<< j)
    ?_).congr (hk.mono fun _ => by_column _ _ _)
  intro _ _ _ e j hj hj'
  refine shiftLeft ?_ hj.up ((e.poly (IsPoly.base k)).mono (hj'.mono fun _ => Nat.le_of_lt))
  have h := e.rate bl
  refine (hl.lift e).rate_count h ?_ hr
  intro _ _ _ e' _ hi hil
  exact (hx (e.trans e') hi hil).testBit (hj.lift e').up

theorem rate_sum_int (hl : Runs (.rate r) C len)
    (bl : RateBound C.l C.n v (fun a => (len a).size))
    {x : α → ℕ → ℤ} (hx : Each (.rate r) C len x)
    (hr : 0 ≤ r) :
    Runs (.rate (r + 16*v)) C (fun a => ∑ i ∈ Finset.range (len a), x a i) := by
  have hp := hl.rate_sum_nat bl (x := fun a i => (x a i).toNat)
    (fun e _ hi hil => (hx e hi hil).intToNat) hr
  have hn := hl.rate_sum_nat bl (x := fun a i => (-x a i).toNat)
    (fun e _ hi hil => (hx e hi hil).intNeg.intToNat) hr
  refine (hp.intNatCast.intSub hn.intNatCast).congr (Eventually.of_forall fun _ => ?_)
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by omega

/-- Existential quantification with the same bounds. -/
theorem rate_exists (hl : Runs (.rate r) C len)
    (bl : RateBound C.l C.n v (fun a => (len a).size))
    {p : α → ℕ → Prop} (hp : Each (.rate r) C len p)
    (hr : 0 ≤ r) :
    Runs (.rate (r + 16*v)) C (fun a => ∃ i < len a, p a i) := by
  classical
  refine ((hl.rate_count bl (b := fun a i => Decidable.decide (p a i))
    (fun e _ hi hil => (hp e hi hil).decide) hr).ne (const 0)).iff_congr
      (Eventually.of_forall fun a => ?_)
  simp

/-! ### Universal-machine applications -/

/-- Universal machine program, with a prescribed range of addresses.

We can ensure the output-width guarantee covers the range by computing
a marked word padding out to a polynomial bound. -/
theorem universal_pad [Encode β] {x : α → β} (h : Runs (.rate r) C x)
    {U : Machine} {K} (u : U.Universal K) (bl : C.Poly len) :
    ∃ (prog j : ℕ) (space : α → ℕ),
      RateBound C.l C.n (K * max 0 r) space ∧
      ∀ᶠ a in C.l, ∀ i, i < len a →
        U.Halts (C.inp a).testBit (space a) (Set.Iio ((C.n a + 2)^j))
          (U.init (C.n a) i prog) ((code (x a)).testBit i) := by
  obtain ⟨w, hw, bw, blt⟩ := poly_majorant (m := .rate r) bl
  -- Add a high bit beyond our addresses.
  obtain ⟨prog, _, j, s, bs, hs⟩ := ((hw.two_pow bw).add h.encode).universal u
  refine ⟨prog, j, s, bs, ?_⟩
  filter_upwards [blt, hs] with a hlt ha i hi
  have h' : w a < (2 ^ w a + code (x a)).size := Nat.lt_size.mpr (Nat.le_add_right ..)
  have halt := ha.2 i (((hi.trans hlt).trans h').trans_le ha.1)
  rw [code_nat, Nat.testBit_two_pow_add_gt (hi.trans hlt)] at halt
  exact halt

end Runs

namespace Machine

variable (M : Machine)

/-- Main term coefficient for budgeted evaluation on a machine. -/
def evalCost : ℕ := 16 * (4 * Fintype.card M.Reg)

private local instance : Encode M.PC where
  code x := (Fintype.equivFin M.PC x).val
  inj _ _ h := (Fintype.equivFin M.PC).injective (Fin.ext h)

private def regs (v : M.Reg → ℕ) : List ℕ :=
  List.ofFn fun i => v ((Fintype.equivFin M.Reg).symm i)

private local instance : Encode (M.Reg → ℕ) where
  code v := code (M.regs v)
  inj v v' h := by
    have he : M.regs v = M.regs v' := Encode.inj h
    funext r
    obtain ⟨i, rfl⟩ := (Fintype.equivFin M.Reg).symm.surjective r
    exact congrFun (List.ofFn_injective he) i

private theorem runs_regs {v : α → M.Reg → ℕ} (h : ∀ r, Runs m C (fun a => v a r)) :
    Runs m C v := by
  change Runs m C (fun a => M.regs (v a))
  exact Runs.ofFn_fixed fun _ => h _

private theorem runs_reg {v : α → M.Reg → ℕ} (h : Runs m C v) (r : M.Reg) :
    Runs m C (fun a => v a r) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin M.Reg).symm.surjective r
  change Runs m C (fun a => M.regs (v a)) at h
  refine (h.getElem_list (Runs.const i.val)
    (hb := fun a => by simpa only [regs, List.length_ofFn] using i.isLt)).congr
      (Eventually.of_forall fun _ => ?_)
  simp only [regs, List.getElem_ofFn]

open Classical in
private theorem runs_update {v : α → M.Reg → ℕ} (h : Runs m C v) (r : M.Reg)
    {z : α → ℕ} (hz : Runs m C z) :
    Runs m C (fun a => Function.update (v a) r (z a)) := by
  apply M.runs_regs
  intro t
  by_cases htr : t = r
  · simp only [htr, Function.update_self]; exact hz
  · simp only [Function.update_of_ne htr]; exact M.runs_reg h t

variable {k input : α → ℕ}

private theorem runs_instr {v : α → M.Reg → ℕ} (h : Runs m C v)
    (hi : Runs m C input) (instr : Instr M.Reg M.PC) :
    Runs m C (fun a => instr.step (input a).testBit (v a)) := by
  have hv := M.runs_reg h
  cases instr <;> simp only [Instr.step]
  case push => exact ((Runs.const _).pair
    (M.runs_update h _ ((hv _).double.add (Runs.const _)))).inr
  case pop => exact ((((hv _).testBit (Runs.const _)).finite _).pair
    (M.runs_update h _ (hv _).div_two)).inr
  case zero => exact ((((hv _).eq (Runs.const _)).ite (Runs.const _) (Runs.const _)).pair h).inr
  case copy => exact ((Runs.const _).pair (M.runs_update h _ (hv _))).inr
  case clear => exact ((Runs.const _).pair (M.runs_update h _ (Runs.const _))).inr
  case ask => exact (((hi.testBit (hv _)).finite _).pair h).inr
  case halt => exact Runs.const _

private theorem runs_init {n addr prog : α → ℕ}
    (hn : Runs m C n) (ha : Runs m C addr) (hp : Runs m C prog) :
    Runs m C (fun a => M.init (n a) (addr a) (prog a)) := by
  classical
  unfold init
  refine (Runs.const _).pair (M.runs_regs ?_)
  intro r
  exact (Runs.const _).ite hn ((Runs.const _).ite ha ((Runs.const _).ite hp (Runs.const _)))

private theorem runs_cut (hk : Runs m C k) {x : α → M.Config}
    (hx : Runs m C x) : Runs m C (fun a => M.cut (k a) (x a)) := by
  classical
  unfold cut
  refine Runs.ite ?_ hx.inr (Runs.const _)
  exact (Runs.finite_exists (q := fun r a => ¬ ((x a).2 r).size ≤ k a)
    (fun r => ((M.runs_reg hx.snd r).size.le hk).not)).not.iff_congr
      (Eventually.of_forall fun _ => by simp [Fits])

private theorem runs_stepBound (hk : Runs m C k) (hi : Runs m C input)
    {x : α → M.Config} (hx : Runs m C x) :
    Runs m C (fun a => M.stepBound (k a) (input a).testBit (x a)) := by
  have hs : Runs m C (fun a => M.step (input a).testBit (x a)) :=
    hx.fst.finite_bind (g := fun a pc => (M.instr pc).step (input a).testBit (x a).2)
      (fun _ => M.runs_instr hx.snd hi _)
  unfold stepBound
  apply hs.sum_cases
  · intro _ _ _ _ _ hv he
    exact hv.inl.congr (he.mono fun _ h => by rw [h]; rfl)
  · intro _ _ _ e _ hv he
    exact (M.runs_cut (hk.lift e) hv).congr (he.mono fun _ h => by rw [h]; rfl)

private def tick (k : ℕ) (O : ℕ → Bool) (s : Bool ⊕ M.Config) : Bool ⊕ M.Config :=
  s.elim Sum.inl (M.stepBound k O)

private theorem runs_tick (hk : Runs m C k) (hi : Runs m C input)
    {x : α → Bool ⊕ M.Config} (hx : Runs m C x) :
    Runs m C (fun a => M.tick (k a) (input a).testBit (x a)) := by
  unfold tick
  apply hx.sum_cases
  · intro _ _ _ _ _ hv he
    exact hv.inl.congr (he.mono fun _ h => by rw [h]; rfl)
  · intro _ _ _ e _ hv he
    exact (M.runs_stepBound (hk.lift e) (hi.lift e) hv).congr
      (he.mono fun _ h => by rw [h]; rfl)

private def result (s : Bool ⊕ M.Config) : Bool :=
  s.elim id (fun _ => false)

private theorem runs_result {x : α → Bool ⊕ M.Config} (hx : Runs m C x) :
    Runs m C (fun a => M.result (x a)) := by
  apply hx.sum_cases
  · intro _ _ _ _ _ hv he
    exact hv.congr (he.mono fun _ h => by rw [h]; rfl)
  · intro _ _ _ _ _ _ he
    exact (Runs.const false).congr (he.mono fun _ h => by rw [h]; rfl)

private theorem eval_tick (k : ℕ) (O : ℕ → Bool) (t : ℕ) (s : Bool ⊕ M.Config) :
    M.result ((M.tick k O)^[t] s) = s.elim id (M.run k O t) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    cases s <;> rfl

private def budget (k : ℕ) : ℕ :=
  4 * Fintype.card M.Reg * (k+1) + (2 * (Fintype.card M.PC).size + 2)

private theorem size_left (k : ℕ) (b : Bool) :
    (code (.inl b : Bool ⊕ M.Config)).size ≤ M.budget k := by
  apply le_trans (b := 2)
  · rw [code_inl, code_bool]
    cases b <;> decide
  · unfold budget
    omega

private theorem size_cut (k : ℕ) (x : M.Config) :
    (code (M.cut k x)).size ≤ M.budget k := by
  rw [cut]
  split
  next h =>
    have hp : (code x.1).size ≤ (Fintype.card M.PC).size :=
      Nat.size_le_size (Fintype.equivFin M.PC x.1).isLt.le
    have hv : (code x.2).size ≤ 2 * (Fintype.card M.Reg * (k+1)) := by
      have hmem : ∀ n ∈ M.regs x.2, (code n).size ≤ k := by
        intro n hn
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
        exact h _
      simpa only [regs, List.length_ofFn] using! size_code_list_le hmem
    have hx : (code x).size ≤ 2 * max (code x.1).size (code x.2).size :=
      size_code_pair ..
    rw [code_inr]
    apply le_trans (b := (code x).size + 1) (Nat.size_le.mpr ?_)
    · rw [budget, mul_assoc]
      omega
    · rw [pow_succ']
      have := Nat.lt_size_self (code x)
      omega
  exact M.size_left ..

private theorem size_tick (k : ℕ) (O : ℕ → Bool) (s : Bool ⊕ M.Config) :
    (code (M.tick k O s)).size ≤ M.budget k := by
  cases s with
  | inl => exact M.size_left ..
  | inr x =>
    rw [tick, Sum.elim_inr, stepBound]
    cases M.step O x
    · exact M.size_left ..
    · exact M.size_cut ..

private theorem configBits_le (k : ℕ) : M.configBits k + 1 ≤ M.budget k := by
  rw [configBits, budget, mul_assoc]
  rw [mul_add _ k]
  omega

/-- Total evaluation (overflow and timeout as in `Machine.evalBudget`). -/
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.evalBudget (hk : Runs (.rate r) C k)
    {n addr prog : α → ℕ} (hn : Runs (.rate r) C n)
    (ha : Runs (.rate r) C addr) (hp : Runs (.rate r) C prog)
    (hi : Runs (.rate r) C input)
    (bk : RateBound C.l C.n v k) (hr : 0 ≤ r) :
    Runs (.rate (r + M.evalCost * v)) C
      (fun a => M.evalBudget (k a) (input a).testBit (M.init (n a) (addr a) (prog a))) := by
  let start a := M.cut (k a) (M.init (n a) (addr a) (prog a))
  let f a := M.tick (k a) (input a).testBit
  let x a (i : ℕ) := (f a)^[i] (start a)
  let t a := 2 ^ M.configBits (k a)
  have ht : Runs (.rate r) C t :=
    ((Runs.const _).add ((Runs.const _).mul hk)).two_pow
      ((IsPoly.const _).add ((IsPoly.const _).mul bk.poly))
  have bw : RateBound C.l C.n (↑(4 * Fintype.card M.Reg : ℕ) * v)
      (fun a => M.budget (k a)) :=
    ((bk.add_zero (RateBound.const _)).nsmul _).add_zero (RateBound.const _)
  suffices hs : Runs (.rate (r + M.evalCost * v)) C (fun a => x a (t a)) from
    (M.runs_result hs).congr (Eventually.of_forall fun _ => M.eval_tick ..)
  rw [evalCost, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  refine Runs.rate_iter x ht bw ?_ ?_ (M.runs_cut hk (M.runs_init hn ha hp)) ?_ hr
  · exact Eventually.of_forall fun _ =>
      (le_of_eq Nat.size_pow).trans (M.configBits_le _)
  · refine Eventually.of_forall fun _ i _ => ?_
    cases i
    · exact M.size_cut ..
    · dsimp only [x]
      rw [Function.iterate_succ_apply']
      exact M.size_tick ..
  · intro _ _ _ e _ _ _ hx
    simp only [x, Function.iterate_succ_apply']
    exact M.runs_tick (hk.lift e) (hi.lift e) hx.up

end Machine

end OAI.MathematicalPhysics.NewtonianGravity.NC
