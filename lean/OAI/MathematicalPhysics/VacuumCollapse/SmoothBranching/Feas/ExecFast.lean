module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastSeq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal

/-!
# Evaluating fast sequences

Each fixed partial recursion code, run with fuel, can be evaluated
on safe naturals within our machine model.

* Code induction works up to program-standard codes.
* Fuel need not be standard. `prec` and `rfind'` compute bottom-up
  along a diagonal: fuel runs forward while the second component of the
  input runs forward or backward.
* The guards on oversized inputs are crucial to keep `prec`
  space bounded. Indeed even if one only knows that a state fits in a
  word, the new state is safe: when passing a large value as part of the
  input for the recursive-step subprogram, we can just signal failure.

This handles the paced-simulation case of `FastSeq`; separately we
handle stack machines.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

open Nat.Partrec (Code)

variable {x y n : Var ℕ}

namespace Safe

theorem pair (hx : Safe M W x) (hy : Safe M W y) : Safe M W (Nat.pair x y) :=
  ite (hx.run.lt hy.run) ((hy.mul hy).add hx) (((hx.mul hx).add hx).add hy)

theorem unpair₁ (h : Safe M W x) : Safe M W x.unpair.1 := by
  have s := h.sqrt
  have t := h.sub (s.mul s)
  exact (ite (t.run.lt s.run) t s).congr (here_all by dsimp [Nat.unpair]; split <;> rfl)

theorem unpair₂ (h : Safe M W x) : Safe M W x.unpair.2 := by
  have s := h.sqrt
  have t := h.sub (s.mul s)
  exact (ite (t.run.lt s.run) s (t.sub s)).congr (here_all by dsimp [Nat.unpair]; split <;> rfl)

/-- Loop where one step yields a safe result already given a word-sized state. -/
theorem loop (hn : Safe M W n) (f : Var (ℕ → ℕ))
    (base : Safe M W (f 0))
    (step : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Safe M U i → Here U (i < n) →
      Runs M U (f i) → Safe M U (f (i + 1))) :
    Safe M W (f n) := by
  have p := hn.sub one
  have prev : Runs M W (f (n - 1)) := by
    refine p.run.loop f base.run ?_
    intro U r i ri li cur
    have m : Here U (i < n) := here_all lt_of_lt_of_le ¿li (Nat.sub_le ..)
    exact (step r i ((hn.mono r).down ri (here_all le_of_lt ¿m)) m cur).run
  refine branch (Runs.lt .zero hn.run) ?_ ?_
  · have r : cut W (0 < n) ⊒[M] W := .cut _
    exact (step r _ (p.mono r)
      (here_all Nat.sub_lt ¿(here_cut _) one_pos) (prev.mono r)).congr
        (here_all congrArg f (Nat.sub_add_cancel ¿(here_cut _)))
  · exact (base.mono (.cut _)).congr
      (here_all congrArg f (Nat.eq_zero_of_not_pos ¿(here_cut _)).symm)

/-- Safe iteration with bound. -/
theorem loop_of_bound (hn : Safe M W n) (f : Var (ℕ → ℕ))
    (base : Safe M W (f 0)) (hx : Safe M W x) (bound : Here W (∀ i < n, f i ≤ x))
    (step : ∀ ⦃U⦄, U ⊒[M] W → ∀ i : Var ℕ, Safe M U i → Here U (i < n) →
      Safe M U (f i) → Safe M U (f (i + 1))) :
    Safe M W (f n) :=
  hn.loop f base (fun _ r i ri li cur =>
    step r i ri li ((hx.mono r).down cur (here_all (¿(bound.mono r)) i ¿li)))

end Safe

/-- Tag an option with 0 for failure. -/
def tag (q : Option ℕ) : ℕ := q.elim 0 (· + 1)

namespace Simulation
open scoped Ultra.LocalTactic

private abbrev On (M : Model) (W : Work) (q : Var (Option ℕ)) := Safe M W (tag q)

variable {q : Var (Option ℕ)}

private theorem failed (h : Runs M W (tag q)) : Flag M W (q = none) :=
  (h.eq .zero).congr (here_all by dsimp only; cases q <;> simp [tag])

private theorem get (h : On M W q) : Safe M W (q.getD 0) :=
  (h.sub .one).congr (here_all by dsimp only; cases q <;> rfl)

private theorem ok (h : Safe M W x) : On M W (some x) := h.add .one

private theorem bind (h : On M W q) (f : Var (ℕ → Option ℕ))
    (hf : On M W (f (q.getD 0))) :
    On M W (q.bind f) :=
  (Safe.ite (failed h.run) .zero hf).congr (here_all by dsimp only; cases q <;> simp [tag])

private theorem guard_ (sx : Safe M W x) (sn : Safe M W n)
    (h : On M W q) : On M W (do guard (x ≤ n); q) :=
  (Safe.ite (sx.run.le sn.run) h .zero).congr
    (here_all by dsimp only; split <;> rename_i l <;> simp [l, tag])

private def Good (M : Model) (c : Hy Code) : Prop :=
  ∀ ⦃W : Work⦄ ⦃n x : Var ℕ⦄, Safe M W n → Safe M W x → On M W (Code.evaln n c x)

variable {c d : Hy Code}

private theorem via_succ
    (h : ∀ ⦃W : Work⦄ ⦃k x : Var ℕ⦄, Safe M W k → Safe M W x →
      On M W (Code.evaln (k + 1) c x)) :
    Good M c := by
  intro W n x sn sx
  exact (Safe.ite (sn.run.eq .zero) .zero (h (sn.sub .one) sx)).congr (here_all by
    dsimp only
    cases n <;> simp [Code.evaln, tag])

private theorem zero : Good M .zero := by
  refine via_succ (fun _ _ _ sn sx => ?_)
  simp only [Code.evaln]
  exact guard_ sx sn (ok .zero)

private theorem succ : Good M .succ := by
  refine via_succ (fun _ _ _ sn sx => ?_)
  simp only [Code.evaln]
  exact guard_ sx sn (ok (sx.add .one))

private theorem left : Good M .left := by
  refine via_succ (fun _ _ _ sn sx => ?_)
  simp only [Code.evaln]
  exact guard_ sx sn (ok sx.unpair₁)

private theorem right : Good M .right := by
  refine via_succ (fun _ _ _ sn sx => ?_)
  simp only [Code.evaln]
  exact guard_ sx sn (ok sx.unpair₂)

private theorem comp (hc : Good M c) (hd : Good M d) :
    Good M (.comp c d) := by
  refine via_succ (fun _ k _ sn sx => ?_)
  simp only [Code.evaln]
  have v := hd (sn.add .one) sx
  exact guard_ sx sn (bind v (Code.evaln (k + 1) c)
    (hc (sn.add .one) (get v)))

private theorem paired {p : Var (Option ℕ)} (hp : On M W p) (hq : On M W q) :
    On M W (Nat.pair <$> p <*> q) := by
  refine (bind hp (fun i => q.bind fun j => some (Nat.pair i j))
    (bind hq (fun j => some (Nat.pair (p.getD 0) j)) (ok ((get hp).pair (get hq))))).congr ?_
  exact here_all by dsimp only; cases p <;> cases q <;> rfl

private theorem pair (hc : Good M c) (hd : Good M d) :
    Good M (.pair c d) := by
  refine via_succ (fun _ _ _ sn sx => ?_)
  simp only [Code.evaln]
  exact guard_ sx sn (paired (hc (sn.add .one) sx) (hd (sn.add .one) sx))

/-! ### Primitive recursion -/

private theorem big {x k : ℕ} (c : Code) (h : k ≤ x) : Code.evaln k c x = none := by
  cases e : Code.evaln k c x with
  | none => rfl
  | some _ => exact False.elim (h.not_gt (Code.evaln_bound e))

variable {a b : Var ℕ}

/-- A recursive-step call with an input component only known to fit
in a word. -/
private theorem call_step
    (hd : Good M d) (sn : Safe M W n) (sa : Safe M W a) (sb : Safe M W b)
    (hq : Runs M W (tag q)) :
    On M W (q.bind (fun i => Code.evaln n d (Nat.pair a (Nat.pair b i)))) := by
  refine Safe.branch (hq.le sn.run) ?_ ?_
  · have r : cut W (tag q ≤ n) ⊒[M] W := .cut _
    have v := (sn.mono r).down (hq.mono r) (here_cut _)
    exact bind v (fun i => Code.evaln n d (Nat.pair a (Nat.pair b i)))
      (hd (sn.mono r) ((sa.mono r).pair ((sb.mono r).pair (get v))))
  · exact Safe.zero.congr (here_all by
      have h := lt_of_not_ge (¿(here_cut _))
      dsimp only at *
      cases eq : q with
      | none => rfl
      | some i =>
        rw [eq] at h
        have hi : n ≤ i := Nat.le_of_lt_succ h
        have l := hi.trans ((Nat.right_le_pair b i).trans (Nat.right_le_pair a _))
        simp [big d l, tag])

private theorem step_prec (hc : Good M c) (hd : Good M d)
    (sn : Safe M W n) (sa : Safe M W a) (sb : Safe M W b)
    (prev : Runs M W (tag (Code.evaln n (.prec c d) (Nat.pair a (b - 1))))) :
    On M W (Code.evaln (n + 1) (.prec c d) (Nat.pair a b)) := by
  simp only [Code.evaln, Nat.unpaired, Nat.unpair_pair]
  refine guard_ (sa.pair sb) sn ?_
  exact (Safe.ite (sb.run.eq .zero)
    (hc (sn.add .one) sa)
    (call_step hd (sn.add .one) sa (sb.sub .one) prev)).congr
      (here_all by dsimp only; cases b <;> rfl)

private theorem prec (hc : Good M c) (hd : Good M d) :
    Good M (.prec c d) := by
  intro W n x sn sx
  let f : Var (ℕ → ℕ) := fun i =>
    tag (Code.evaln i (.prec c d) (Nat.pair x.unpair.1 (x.unpair.2 - (n - i))))
  have start : Safe M W (f 0) := .congr .zero (here_all by simp [f, Code.evaln, tag])
  refine (sn.loop f start ?_).congr (here_all by simp [f])
  intro U r i si hi cur
  have a := (sx.mono r).unpair₁
  have b := (sx.mono r).unpair₂
  refine step_prec hc hd si a (b.sub ((sn.mono r).sub (si.add .one))) (cur.congr ?_)
  exact here_all by
    have l := (¿hi)
    dsimp only [f] at *
    rw [show x.unpair.2 - (n - (i + 1)) - 1 = x.unpair.2 - (n - i) by omega]

/-! ### Unbounded search -/

private theorem rfind_bound (n : ℕ) (c : Code) (a b : ℕ) :
    tag (Code.evaln n (.rfind' c) (Nat.pair a b)) ≤ n := by
  induction n generalizing b with
  | zero => simp [Code.evaln, tag]
  | succ n ih =>
    rw [Code.evaln]
    by_cases h : Nat.pair a b ≤ n
    · simp [h, Nat.unpaired]
      cases Code.evaln (n + 1) c (Nat.pair a b) with
      | none => exact Nat.zero_le _
      | some j =>
        rw [Option.bind_some]
        split
        · exact Nat.succ_le_succ ((Nat.right_le_pair a b).trans h)
        · exact (ih _).trans (Nat.le_succ _)
    · simp [h, tag]

private theorem rfind_step (hc : Good M c)
    (sn : Safe M W n) (sa : Safe M W a) (sb : Safe M W b)
    (prev : On M W (Code.evaln n (.rfind' c) (Nat.pair a (b + 1)))) :
    On M W (Code.evaln (n + 1) (.rfind' c) (Nat.pair a b)) := by
  simp only [Code.evaln, Nat.unpaired, Nat.unpair_pair]
  have call := hc (sn.add .one) (sa.pair sb)
  refine guard_ (sa.pair sb) sn (bind call
    (fun j => if j = 0 then some b else Code.evaln n (.rfind' c) (Nat.pair a (b + 1))) ?_)
  exact (Safe.ite ((get call).run.eq .zero) (ok sb) prev).congr
    (here_all by dsimp only; split <;> rfl)

private theorem rfind (hc : Good M c) :
    Good M (.rfind' c) := by
  intro W n x sn sx
  let f : Var (ℕ → ℕ) := fun i =>
    tag (Code.evaln i (.rfind' c) (Nat.pair x.unpair.1 (x.unpair.2 + (n - i))))
  have start : Safe M W (f 0) := .congr .zero (here_all by simp [f, Code.evaln, tag])
  refine (sn.loop_of_bound f start sn
    (here_all fun i hi => (rfind_bound ..).trans hi.le) ?_).congr (here_all by simp [f])
  intro U r i si hi cur
  have a := (sx.mono r).unpair₁
  have b := (sx.mono r).unpair₂
  refine rfind_step hc si a (b.add ((sn.mono r).sub (si.add .one))) (cur.congr ?_)
  exact here_all by
    have l := (¿hi)
    dsimp only [f] at *
    rw [show x.unpair.2 + (n - (i + 1)) + 1 = x.unpair.2 + (n - i) by omega]

/-! ### Code induction -/

private theorem transfer (eq : Ev (c = d)) (h : Good M d) : Good M c :=
  fun _ _ _ sn sx => (h sn sx).congr (here_all by dsimp only; rw [¡eq])

private theorem all_good (sc : Std M.stage c) : Good M c := by
  have loc : Local M.stage (fun k : Hy ℕ =>
      ∀ d : Hy Code, Ev (sizeOf d < k) → Good M d) := by
    show_local
  refine loc.induction ?_ ?_ _ (sc.map (fun c => sizeOf c + 1)) c
    (.of_forall (Nat.lt_succ_self _))
  · intro d h
    obtain ⟨_, q⟩ := h.exists
    exact (Nat.not_lt_zero _ q).elim
  intro k _ ih d h
  have cases : Ev (d = .zero ∨ d = .succ ∨ d = .left ∨ d = .right ∨
      (∃ u v, d = .pair u v ∧ sizeOf u < k ∧ sizeOf v < k) ∨
      (∃ u v, d = .comp u v ∧ sizeOf u < k ∧ sizeOf v < k) ∨
      (∃ u v, d = .prec u v ∧ sizeOf u < k ∧ sizeOf v < k) ∨
      (∃ u, d = .rfind' u ∧ sizeOf u < k)) := by
    apply h.mono
    intro i
    dsimp only
    cases d <;> simp <;> omega
  simp only [ev_or, ev_exists] at cases
  rcases cases with e | e | e | e | ⟨u, v, g⟩ | ⟨u, v, g⟩ | ⟨u, v, g⟩ | ⟨u, g⟩
  · exact transfer e zero
  · exact transfer e succ
  · exact transfer e left
  · exact transfer e right
  · exact transfer g.left (pair (ih _ g.right.left) (ih _ g.right.right))
  · exact transfer g.left (comp (ih _ g.right.left) (ih _ g.right.right))
  · exact transfer g.left (prec (ih _ g.right.left) (ih _ g.right.right))
  · exact transfer g.left (rfind (ih _ g.right))

end Simulation

/-- Simulate a program-standard code with safe input and fuel. -/
theorem safe_evaln {c : Hy Code} (sc : Std M.stage c) (sn : Safe M W n) (sx : Safe M W x) :
    Safe M W (tag (Code.evaln n c x)) :=
  Simulation.all_good sc sn sx

/-! ## Fast sequences -/

open FastSeq

theorem Safe.position {c : Hy Code} (sn : Safe M W n) (sc : Std M.stage c) :
    Safe M W (position c n) := by
  refine sn.loop_of_bound (FastSeq.position c) .zero sn
    (here_all fun i hi => (position_le ..).trans hi.le) ?_
  intro _ _ i si _ s
  have v := safe_evaln sc (si.add .one) (s.add .one)
  exact (ite (Simulation.failed v.run) s (s.add .one)).congr
    (here_all by
      dsimp only
      rw [position_step]
      cases Code.evaln .. <;> rfl)

private theorem decode_rat (sx : Safe M W x) :
    ExactRat M W (rational x) :=
  (((ExactRat.nat sx.unpair₁).sub (.nat sx.unpair₂.unpair₁)).div
    (.nat sx.unpair₂.unpair₂)).congr
      (here_all by dsimp only [rational]; push_cast; rfl)

private theorem select_rat (sx : Safe M W x) (b : Bool) :
    ExactRat M W (select b x) := by
  cases b
  · exact decode_rat sx.unpair₁
  · exact decode_rat sx.unpair₂

private theorem safe_paced (sn : Safe M W n) {s : Hy Paced} (ss : Std M.stage s) :
    ExactRat M W (s.output n) := by
  have sc := ss.map Paced.code
  have v := safe_evaln sc sn (sn.position sc)
  have fb : ExactRat M W s.fallback := .rat_std (ss.map Paced.fallback)
  obtain ⟨_ | b, t⟩ := exists_constant s.channel
  · exact fb.congr (here_all by dsimp only; rw [Paced.output, ¡t]; rfl)
  · exact (ExactRat.ite (Simulation.failed v.run) fb
      (select_rat (Simulation.get v) b)).congr
        (here_all by
          dsimp only
          rw [Paced.output, ¡t, Option.elim_some]
          cases Code.evaln .. <;> rfl)

/-! ## Stack machines

Use finite dispatch on pc and top bits; bound stack growth by one bit
per step, enabling safe iteration.
-/

namespace Machine
open FastSeq.Stack

private theorem safe_peek (sx : Safe M W x) : Few M W (peek x) := by
  apply Few.fin (.const 3)
  apply Safe.run
  exact (Safe.ite (sx.run.eq .zero) .zero
    (.ite ((sx.mod (.const 2)).run.eq .zero) .one (.const 2))).congr
      (here_all by dsimp only [peek]; split; rfl; split <;> rfl)

private theorem safe_act {a : Var (Fin 4)} (fa : Few M W a) (sx : Safe M W x) :
    Safe M W (act a x) :=
  have d := sx.mul (.const 2)
  Safe.ite (fa.test (· = 0)) sx
    (.ite (fa.test (· = 1)) (sx.div (.const 2))
      (.ite (fa.test (· = 2)) d (d.add .one)))

private theorem unpair (h : Safe M W (Nat.pair x y)) : Safe M W x ∧ Safe M W y := by
  simpa only [Nat.unpair_pair] using And.intro h.unpair₁ h.unpair₂

private def pack {m} (s : State m) :=
  Nat.pair s.pc (Nat.pair s.x (Nat.pair s.y s.z))

private theorem safe_step {p : Hy Stack} (sp : Std M.stage p) (s : Vars (State p.m))
    (h : Safe M W (pack s)) : Safe M W (pack (p.step s)) := by
  obtain ⟨c, h⟩ := unpair h
  obtain ⟨x, h⟩ := unpair h
  obtain ⟨y, z⟩ := unpair h
  have m := sp.map fun p => p.m + 1
  have i : Few M W (p.instruction s) :=
    (((Few.fin m c.run).map₂ (safe_peek x) p.table).map₂ (safe_peek y) (fun f => f)).map₂
      (safe_peek z) (fun f => f)
  exact ((i.map Prod.fst).fin_safe m).pair
    ((safe_act (i.map (·.2.1)) x).pair
      ((safe_act (i.map (·.2.2.1)) y).pair (safe_act (i.map (·.2.2.2)) z)))

private theorem pair_le {a b c d} (ha : a ≤ c) (hb : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
  have l : StrictMono (fun x => Nat.pair x b) := fun _ _ => Nat.pair_lt_pair_left _
  have r : StrictMono (Nat.pair c) := fun _ _ => Nat.pair_lt_pair_right _
  (l.monotone ha).trans (r.monotone hb)

private theorem bound_act {x b} (hx : x < b) (a) : act a x < b * 2 := by
  unfold act
  split_ifs <;> omega

private theorem bound (p : Stack) (n N i) (hi : i < N) :
    let b := (n + 1) * 2 ^ N
    pack (p.run n i) ≤ Nat.pair p.m (Nat.pair b (Nat.pair b b)) := by
  have h (t : ℕ) :
      let s := p.run n t
      let c := (n + 1) * 2 ^ t
      s.x < c ∧ s.y < c ∧ s.z < c := by
    induction t with
    | zero => rw [pow_zero, mul_one]; exact ⟨Nat.lt_succ_self _, Nat.succ_pos _, Nat.succ_pos _⟩
    | succ t ih =>
      rw [pow_succ, ← mul_assoc]
      exact ⟨bound_act ih.1 _, bound_act ih.2.1 _, bound_act ih.2.2 _⟩
  obtain ⟨x, y, z⟩ := h i
  have l := Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)
  exact pair_le (Nat.le_of_lt_succ (p.run n i).pc.isLt)
    (pair_le (x.le.trans l) (pair_le (y.le.trans l) (z.le.trans l)))

private theorem safe_output {p : Hy Stack} (sp : Std M.stage p) (sn : Safe M W n)
    (room : Safe M W (2 ^ ((n + p.k) ^ p.k))) :
    Safe M W (p.output n) := by
  have k := sp.map Stack.k
  have b := (sn.add .one).mul room
  have s := ((sn.add (.std k)).pow k).loop_of_bound (fun i => pack (p.run n i))
    (.pair .zero (sn.pair (.pair .zero .zero)))
    ((Safe.std (sp.map Stack.m)).pair (b.pair (b.pair b)))
    (here_all bound p n _)
    (fun _ _ _ _ _ => safe_step sp _)
  exact (unpair (unpair s).2).1

end Machine

/-- Run a fast sequence, assuming ample room for polynomial in n bits. -/
theorem Safe.fast (sn : Safe M W n) {u} (le : u ≤ M.stage)
    (room : ∀ k : Hy ℕ, Std u k → Safe M W (2 ^ ((n + k) ^ k)))
    {a : Hy (ℕ → ℚ)} (sa : Std u a) (h : Ev (FastSeq a)) :
    ExactRat M W (a n) := by
  let out (p : Stack × Stack × Stack) :=
    (Source.stack p.1 p.2.1 p.2.2).output
  have t : Ev ((∃ s : Paced, s.output = a) ∨ (∃ p, out p = a)) := by
    apply h.mono
    rintro _ ⟨s, e⟩
    cases s with
    | paced p => exact Or.inl ⟨p, e⟩
    | stack f g h => exact Or.inr ⟨(f, g, h), e⟩
  rcases ev_or.mp t with l | r
  · obtain ⟨s, ss, e⟩ := (sa.map (fun a (s : Paced) => s.output = a)).ev_exists.mp l
    exact (safe_paced sn (ss.mono le)).congr (here_all by dsimp only; rw [¡e])
  · obtain ⟨p, sp, e⟩ := (sa.map (fun a p => out p = a)).ev_exists.mp r
    have run {s : Hy Stack} (ss : Std u s) : ExactRat M W (s.output n) :=
      .nat (Machine.safe_output (ss.mono le) sn (room _ (ss.map Stack.k)))
    exact (((run (sp.map Prod.fst)).sub (run (sp.map (·.2.1)))).div (run (sp.map (·.2.2)))).congr
      (here_all by dsimp only; rw [← ¡e]; simp only [out, Source.output]; push_cast; rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
