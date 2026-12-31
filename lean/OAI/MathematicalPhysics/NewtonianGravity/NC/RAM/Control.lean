module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RAM.Register
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Loops and subroutine calls in bounded space

* `Can.loop` for a two-register loop (one register "light").
* `Can.call` for running a sub-machine with an input provider.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

open Filter

/-! ### Low-level loop -/

namespace Cmd

/-- Copy to `d`, clearing the source. -/
def send (d t : ℕ) : Cmd Unit := (copy d t).seq (clear t)

theorem send_exec {O s w} {u v : Mem} {d t x : ℕ} (hdt : d ≠ t)
    (he : put u d x = v) (ht : v t = 0)
    (hu : Fits (put u t x) w) (hv : Fits (put v t x) w) :
    (send d t).Exec O s w (put u t x) v () := by
  apply Exec.seq (copy_exec hu)
  rw [put_self, put_comm hdt.symm, he]
  exact clear_put hv ht

end Cmd

abbrev Plus2 (R : Type) := Option (Option R)

def two {R : Type} (f : R → ℕ) (x y : ℕ) := addReg (addReg f x) y

structure Loop (R : Type) where
  x0 : Proc R
  y0 : Proc R
  /-- zero means exit -/
  go : Proc (Plus2 R)
  xnext : Proc (Plus2 R)
  ynext : Proc (Plus2 R)

namespace Loop

variable {R : Type} (L : Loop R)

def test (n) (l) (d) :=
  (L.go (n+2) (two l d n) (n+1)).seq (Cmd.take (n+1))

def update (n) (l) (d) :=
  (L.ynext (n+2) (two l d n) (n+1)).seq <|
  (L.xnext (n+3) (two l d n) (n+2)).seq <|
  (Cmd.send d (n+2)).seq <|
   Cmd.send n (n+1)

def body (n : ℕ) (l : R → ℕ) (d : ℕ) (_ : Unit) : Cmd (Unit ⊕ Unit) :=
  (L.test n l d).bind (fun stop =>
    if stop then (Cmd.clear n).map .inl
    else (L.update n l d).map .inr)

/-- X state in the destination register; Y state in the first scratch register.
Compute new Y before new X to save space. -/
def proc : Proc R :=
  fun n l d =>
    (L.y0 (n+1) l n).seq <|
    (L.x0 (n+1) l d).seq <|
     Cmd.loop (L.body n l d) ()

variable {O : Bits} {s : Set ℕ} {vars : R → ℕ}

def mem (v : Mem) (n d x y : ℕ) : Mem := put (put v d x) n y

variable {v : Mem} {n : ℕ} {l : R → ℕ} {d a : ℕ}
    (hl : Loaded n l vars v) (hd : Free n l v d) (hv : Fits v a)
variable {w b t : ℕ}

include hl hd in
theorem loaded (x y : ℕ) :
    Loaded (n+1) (two l d n) (two vars x y) (mem v n d x y) := by
  have hdx := ((hl.write (x := x) hd).addReg hd.low (put_self ..))
  exact ((hdx.mono (Nat.le_succ n)).write (hdx.fresh le_rfl (Nat.lt_succ_self _))).addReg
    (Nat.lt_succ_self _) (put_self ..)

include hv in
theorem fit {x y : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ t) :
    Fits (mem v n d x y) (a+w+t) :=
  ((hv.put d x).put n y).mono (by omega)

section

include hl hd hv

theorem test_exec {x y z : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ t)
    (h : Valid L.go O s (two vars x y) b z) :
    (L.test n l d).Exec O s (a+(w+b+2*t)) (mem v n d x y) (mem v n d x y)
      (decide (z = 0)) := by
  have hm := loaded hl hd x y
  have hf := hm.fresh le_rfl (Nat.lt_succ_self _)
  apply Cmd.Exec.seq
    ((h.run (hm.mono (Nat.le_succ _)) hf (fit hv hx hy)).mono (by omega))
  exact Cmd.take_put (((fit hv hx hy).put _ _).mono (by have := h.size; omega)) hf.zero

theorem update_exec {x y x' y' : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ t)
    (hx' : x'.size ≤ w) (hy' : y'.size ≤ t)
    (h : Valid L.xnext O s (two vars x y) b x')
    (k : Valid L.ynext O s (two vars x y) b y') :
    (L.update n l d).Exec O s (a+(w+b+2*t)) (mem v n d x y) (mem v n d x' y') () := by
  have hm := loaded hl hd x y
  have hf := hm.fresh le_rfl (Nat.lt_succ_self _)
  have hyNext := k.run (hm.mono (Nat.le_succ _)) hf (fit hv hx hy)
  have hm' := (hm.mono (Nat.le_succ _)).write (x := y') hf
  have hu := (fit (n := n) (d := d) hv hx hy).put (n+1) y'
  have hxNext := h.run (hm'.mono (Nat.le_succ _)) (hm'.fresh le_rfl (Nat.lt_succ_self _)) hu
  apply Cmd.Exec.seq (hyNext.mono (by omega))
  apply Cmd.Exec.seq (hxNext.mono (by omega))
  have hd' := hd.low
  have sx' := h.size
  have hv' := (fit (n := n) (d := d) hv hx' hy).put (n+1) y'
  -- X move: frame becomes mem ... x' y, Y temp remains
  apply Cmd.Exec.seq (v := put (mem v n d x' y) (n+1) y')
  · apply Cmd.send_exec (by omega)
    · unfold mem
      rw [put_comm (show n+1 ≠ d by omega), put_comm hd'.ne', put_put]
    · rw [put_other (by omega)]
      exact (loaded hl hd x' y).clean _ (by omega)
    · exact (hu.put _ _).mono (by omega)
    · exact (hv'.put _ _).mono (by omega)
  apply Cmd.send_exec (by omega)
  · exact put_put ..
  · exact (loaded hl hd x' y').clean _ le_rfl
  · exact hv'.mono (by omega)
  · exact ((fit hv hx' hy').put _ _).mono (by omega)

end

theorem valid (x y : ℕ → ℕ) (k : ℕ)
    (hx : ∀ i ≤ k, (x i).size ≤ w)
    (hy : ∀ i ≤ k, (y i).size ≤ t)
    (x0 : Valid L.x0 O s vars b (x 0))
    (y0 : Valid L.y0 O s vars b (y 0))
    (go : ∀ i ≤ k, Valid L.go O s (two vars (x i) (y i)) b (flag (i < k)))
    (xn : ∀ i, i < k → Valid L.xnext O s (two vars (x i) (y i)) b (x (i+1)))
    (yn : ∀ i, i < k → Valid L.ynext O s (two vars (x i) (y i)) b (y (i+1))) :
    Valid L.proc O s vars (w+b+2*t) (x k) := by
  refine ⟨(hx _ le_rfl).trans (by omega), ?_⟩
  intro n l d v a hl hd hv
  have hf := hl.fresh le_rfl (Nat.lt_succ_self _)
  have hl' := hl.mono (Nat.le_succ _)
  have hw := x0.run (hl'.write hf)
    ((hd.mono (Nat.le_succ _)).write hd.low.ne) (hv.put n (y 0))
  rw [put_comm hd.low.ne'] at hw
  apply Cmd.Exec.seq ((y0.run hl' hf hv).mono (by omega))
  apply Cmd.Exec.seq (hw.mono (by have := hy 0 (Nat.zero_le _); omega))
  suffices ∀ i ≤ k, (Cmd.loop (L.body n l d) ()).Exec O s (a+(w+b+2*t))
      (mem v n d (x i) (y i)) (put v d (x k)) () from this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    have ht := L.test_exec hl hd hv (hx _ le_rfl) (hy _ le_rfl) (go _ le_rfl)
    rw [flag_false (lt_irrefl _)] at ht
    apply Cmd.loop_done
    apply Cmd.Exec.bind ht
    exact (Cmd.clear_put ((fit hv (hx _ le_rfl) (hy _ le_rfl)).mono (by omega))
      (hf.write hd.low.ne').zero).map (f := Sum.inl)
  | of_succ i hi ih =>
    have hle : i ≤ k := Nat.le_of_succ_le hi
    have ht := L.test_exec hl hd hv (hx _ hle) (hy _ hle) (go _ hle)
    rw [flag_true hi] at ht
    apply Cmd.loop_next _ ih
    apply Cmd.Exec.bind ht
    exact (L.update_exec hl hd hv (hx _ hle) (hy _ hle)
      (hx _ hi) (hy _ hi) (xn _ hi) (yn _ hi)).map (f := Sum.inr)

end Loop

/-! ### Loop rule -/

universe u
variable {α : Type u}

/-- Space needed for a register value, uniformly over a loop. We test this in
extensions of the environment so it also holds at a generic step. -/
def Width (E : Env α) (len w : α → ℕ) (x : α → ℕ → ℕ) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃F : Env β⦄ ⦃p⦄, Extends E F p →
    ∀ ⦃i : β → ℕ⦄, (∀ᶠ a in F.l, i a ≤ len (p a)) →
      Le F (fun a => (x (p a) (i a)).size) (fun a => w (p a))

abbrev Narrow (E : Env α) (len) := Width E len (fun _ => 0)

variable {E : Env α} {w b len : α → ℕ}

theorem Width.bound {x} (h : Width E len w x) :
    ∃ j : ℕ, ∀ᶠ a in E.l, ∀ i ≤ len a, (x a i).size ≤ w a + j * E.z a := by
  obtain ⟨j, hj⟩ := h (.fiber _ (fun a i => i ≤ len a)) (i := Prod.snd) E.mem_fiber
  exact ⟨j, E.eventually_fiber.mp hj⟩

private def port (E : Env α) (x y : α → ℕ → ℕ) (r : α → ℕ → Prop) : Env (α × ℕ) :=
  ((E.fiber r).give (fun a => x a.1 a.2)).give (fun a => y a.1 a.2)

private theorem port_access {x y} (hx : Width E len w x) (hy : Narrow E len y)
    (r : α → ℕ → Prop) (hr : ∀ a i, r a i → i ≤ len a) :
    Extends E (port E x y r) Prod.fst ∧
    (∀ᶠ a in (port E x y r).l, r a.1 a.2) ∧
    Can (port E x y r) (fun a => w a.1) (fun a => x a.1 a.2) ∧
    Light (port E x y r) (fun a => y a.1 a.2) := by
  have e : Extends E (port E x y r) Prod.fst :=
    ((Extends.fiber E r).trans (.give ..)).trans (.give ..)
  have hi : ∀ᶠ a in (port E x y r).l, a.2 ≤ len a.1 :=
    E.mem_fiber.mono fun _ => hr _ _
  exact ⟨e, E.mem_fiber,
    .resident ((Resident.given ..).lift (.give ..)) (hx e hi),
    .resident (.given ..) (hy e hi)⟩

private theorem port_proc {x y r} {f : α → ℕ → ℕ}
    (h : Can (port E x y r) (fun a => b a.1) (fun a => f a.1 a.2)) :
    ∃ (p : Proc (Plus2 E.Reg)) (j : ℕ), ∀ᶠ a in E.l, ∀ i, r a i →
      Valid p (E.o a) (E.reads a) (two (E.vals a) (x a i) (y a i)) (b a + j * E.z a) (f a i) := by
  obtain ⟨p, j, hj⟩ := h
  exact ⟨p, j, E.eventually_fiber.mp hj⟩

/-- Two-register loop. Given the current values, we can compute the
termination flag and (when not yet done) the new values, spending budget
`b` above storage. If one register is light (Y), total budget is `w+b` for
X width `w`. There is no iteration counter unless included in X or Y. -/
theorem Can.loop (len : α → ℕ) (x y : α → ℕ → ℕ)
    (wx : Width E len w x) (wy : Narrow E len y)
    (x0 : Can E b (fun a => x a 0))
    (y0 : Can E b (fun a => y a 0))
    (go : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      (∀ᶠ a in F.l, i a ≤ len (p a)) →
      Can F (fun a => w (p a)) (fun a => x (p a) (i a)) →
      Light F (fun a => y (p a) (i a)) →
      Can F (fun a => b (p a)) (fun a => flag (i a < len (p a))))
    (next : ∀ {β : Type u} {F : Env β} {p}, Extends E F p → ∀ {i : β → ℕ},
      (∀ᶠ a in F.l, i a < len (p a)) →
      Can F (fun a => w (p a)) (fun a => x (p a) (i a)) →
      Light F (fun a => y (p a) (i a)) →
      Can F (fun a => b (p a)) (fun a => x (p a) (i a + 1)) ∧
      Can F (fun a => b (p a)) (fun a => y (p a) (i a + 1))) :
    Can E (fun a => w a + b a) (fun a => x a (len a)) := by
  obtain ⟨px, jx, hx⟩ := x0
  obtain ⟨py, jy, hy⟩ := y0
  obtain ⟨e, hi, cx, cy⟩ := port_access wx wy (fun a i => i ≤ len a) (fun _ _ => id)
  obtain ⟨pg, jg, hg⟩ := port_proc (f := fun a i => flag (i < len a)) (go e hi cx cy)
  obtain ⟨e, hi, cx, cy⟩ := port_access wx wy (fun a i => i < len a) (fun _ _ => le_of_lt)
  obtain ⟨nx, ny⟩ := next e hi cx cy
  obtain ⟨px', jx', hx'⟩ := port_proc (f := fun a i => x a (i+1)) nx
  obtain ⟨py', jy', hy'⟩ := port_proc (f := fun a i => y a (i+1)) ny
  obtain ⟨k, hk⟩ := wx.bound
  obtain ⟨t, ht⟩ := wy.bound
  let j := jx + jy + jg + jx' + jy'
  let L : Loop E.Reg := ⟨px, py, pg, px', py'⟩
  refine ⟨L.proc, k+j+t+t, ?_⟩
  filter_upwards [hk, ht, hx, hy, hg, hx', hy'] with a hw ht hx hy hg hx' hy'
  have up (i) (h : i ≤ j) : b a + i * E.z a ≤ b a + j * E.z a :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have qx := hx.mono (up _ (by unfold j; omega))
  have qy := hy.mono (up _ (by unfold j; omega))
  refine (L.valid _ _ _ hw ht qx qy
    (fun i h => (hg i h).mono (up _ (by unfold j; omega)))
    (fun i h => (hx' i h).mono (up _ (by unfold j; omega)))
    (fun i h => (hy' i h).mono (up _ (by unfold j; omega)))).mono ?_
  rw [Nat.add_mul (k+j+t), Nat.add_mul (k+j), Nat.add_mul k]
  omega

/-! ### Inlining a machine -/

namespace Cmd

/-- Clear a list of private registers. -/
def wipe : List ℕ → Cmd Unit
  | [] => jump ()
  | r :: rs => (clear r).seq (wipe rs)

theorem wipe_exec (l : List ℕ) {O s w} {u v : Mem} (hu : Fits u w)
    (h : ∀ r ∈ l, v r = 0) (he : ∀ r, r ∉ l → u r = v r) :
    (wipe l).Exec O s w u v () := by
  induction l generalizing u with
  | nil =>
    obtain rfl : u = v := funext fun r => he r List.not_mem_nil
    exact jump_exec hu
  | cons r rs ih =>
    apply Exec.seq (clear_exec hu)
    apply ih (show Fits (put u r 0) w from by simpa using hu.put r 0)
      (fun t ht => h t (List.mem_cons_of_mem _ ht))
    intro t ht
    by_cases e : t = r
    · rw [e, put_self, h r (List.mem_cons_self ..)]
    · rw [put_other e]
      exact he t (by simp [e, ht])

end Cmd

namespace Inline

variable (M : Machine) (n : ℕ)

def slot (r : M.Reg) : ℕ := n + (Fintype.equivFin M.Reg r).val

def endReg : ℕ := n + Fintype.card M.Reg

theorem slot_inj : Function.Injective (slot M n) :=
  fun _ _ h => (Fintype.equivFin M.Reg).injective (Fin.ext (Nat.add_left_cancel h))

theorem slot_lo (r) : n ≤ slot M n r := Nat.le_add_right ..

theorem slot_hi (r) : slot M n r < endReg M n :=
  Nat.add_lt_add_left (Fintype.equivFin M.Reg r).isLt n

def overlay (v : Mem) (z : M.Reg → ℕ) := Function.extend (slot M n) z v

theorem read (v z r) : overlay M n v z (slot M n r) = z r :=
  (slot_inj ..).extend_apply ..

variable {M n} {v : Mem} {z : M.Reg → ℕ}

theorem outside {t} (h : t ∉ Set.range (slot M n)) : overlay M n v z t = v t :=
  Function.extend_apply' _ _ _ h

theorem update [DecidableEq M.Reg] (r x) :
    put (overlay M n v z) (slot M n r) x =
      overlay M n v (Function.update z r x) := by
  funext t
  by_cases h : t ∈ Set.range (slot M n)
  · obtain ⟨j, rfl⟩ := h
    rw [read]
    by_cases e : j = r
    · rw [e, put_self, Function.update_self]
    · rw [put_other ((slot_inj M n).ne e), read, Function.update_of_ne e]
  · rw [put_other (fun e => h ⟨r, e.symm⟩), outside h, outside h]

theorem fits {a : ℕ} (h : Fits v a) : Fits (overlay M n v z) (a + bitSpace z) := by
  intro s
  calc
    _ ≤ ∑ t ∈ s, ((v t).size + ∑ r, if t = slot M n r then (z r).size else 0) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t ∈ Set.range (slot M n)
      · obtain ⟨r, rfl⟩ := ht
        rw [read]
        classical
        simp only [(slot_inj M n).eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact Nat.le_add_left ..
      · rw [outside ht]
        exact Nat.le_add_right ..
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      apply Nat.add_le_add (h s)
      apply Finset.sum_le_sum
      intro r _
      rw [Finset.sum_ite_eq']
      split
      · exact le_rfl
      · exact Nat.zero_le _

variable {R : Type} {l vars : R → ℕ}

theorem loaded (hl : Loaded n l vars v) :
    Loaded (endReg M n) l vars (overlay M n v z) := by
  have hl' := hl.mono (show n ≤ endReg M n from Nat.le_add_right ..)
  refine ⟨hl'.low, fun r => (outside ?_).trans (hl.val r), ?_⟩
  · rintro ⟨t, e⟩
    exact (lt_of_lt_of_le (hl.low r) (slot_lo M n t)).ne' e
  · intro i hi
    refine (outside ?_).trans (hl'.clean i hi)
    rintro ⟨t, e⟩
    exact (lt_of_lt_of_le (slot_hi M n t) hi).ne e

variable (M n l) (q : Proc (Option R))

/-- Run the input provider at the address in the supplied register,
using scratch *above* all the simulated registers. -/
def query (r : M.Reg) : Cmd Bool :=
  let t := endReg M n
  (q (t+1) (addReg l (slot M n r)) t).seq ((Cmd.take t).map Bool.not)

def single : Instr M.Reg M.PC → Cmd (Bool ⊕ M.PC)
  | .push r b p => (Cmd.push (slot M n r) b).map (fun _ => .inr p)
  | .pop r k => (Cmd.pop (slot M n r)).map (fun b => .inr (k b))
  | .zero r p t => (Cmd.test (slot M n r)).map (fun b => .inr (if b then p else t))
  | .copy r t p => (Cmd.copy (slot M n r) (slot M n t)).map (fun _ => .inr p)
  | .clear r p => (Cmd.clear (slot M n r)).map (fun _ => .inr p)
  | .ask r k => (query M n l q r).map (fun b => .inr (k b))
  | .halt b => Cmd.jump (.inl b)

def play (p : M.PC) : Cmd Bool :=
  Cmd.loop (fun t => single M n l q (M.instr t)) p

variable {M n l q}
variable {O I : Bits} {s W : Set ℕ} {a b k : ℕ}

/-- Package hypotheses about the outer program and the virtual input. -/
structure Ready (n : ℕ) (l : R → ℕ) (q : Proc (Option R)) (O I : Bits)
    (s W : Set ℕ) (vars : R → ℕ) (v : Mem) (a b : ℕ) : Prop where
  load : Loaded n l vars v
  fit : Fits v a
  provider : ∀ i, i ∈ W → Valid q O s (addReg vars i) b (I i).toNat

section
variable (h : Ready n l q O I s W vars v a b)
include h

theorem query_exec (r : M.Reg) (hz : bitSpace z ≤ k) (hr : z r ∈ W) :
    (query M n l q r).Exec O s (a+k+b) (overlay M n v z) (overlay M n v z) (I (z r)) := by
  have val := h.provider _ hr
  have hl := (loaded h.load).addReg (slot_hi ..) (read M n v z r)
  have hf := hl.fresh le_rfl (Nat.lt_succ_self _)
  have hv := (fits (M := M) (n := n) h.fit).mono (Nat.add_le_add_left hz _)
  apply Cmd.Exec.seq (val.run (hl.mono (Nat.le_succ _)) hf hv)
  have he := (Cmd.take_put (O := O) (s := s)
    ((hv.put _ _).mono (Nat.add_le_add_left val.size _)) hf.zero).map (f := Bool.not)
  have id (b : Bool) : (!(decide (b.toNat = 0))) = b := by cases b <;> rfl
  rw [id] at he
  exact he

theorem single_exec (hz : bitSpace z ≤ k) (i : Instr M.Reg M.PC) (hr : i.reads W z) :
    let done := (single M n l q i).Exec O s (a+k+b) (overlay M n v z)
    (i.step I z).elim
      (fun bit => done (overlay M n v z) (.inl bit))
      (fun y => done (overlay M n v y.2) (.inr y.1)) := by
  classical
  have hf : Fits (overlay M n v z) (a+k+b) := (fits h.fit).mono (by omega)
  cases i <;> simp only [Instr.step, single, Sum.elim_inr, Sum.elim_inl]
  case push r bit p =>
    have he := Cmd.push_exec (O := O) (s := s) (r := slot M n r) (b := bit) hf
    rw [read] at he
    rw [← update]
    exact he.map (f := fun _ => Sum.inr p)
  case pop r next =>
    have he := Cmd.pop_exec (O := O) (s := s) (r := slot M n r) hf
    rw [read] at he
    rw [← update]
    exact he.map (f := fun b => Sum.inr (next b))
  case zero r p t =>
    have he := (Cmd.test_exec (O := O) (s := s) (r := slot M n r) hf).map
      (f := fun b => (Sum.inr (if b then p else t) : Bool ⊕ M.PC))
    simpa only [read, decide_eq_true_eq] using he
  case copy r t p =>
    have he := Cmd.copy_exec (O := O) (s := s) (r := slot M n r) (t := slot M n t) hf
    rw [read] at he
    rw [← update]
    exact he.map (f := fun _ => Sum.inr p)
  case clear r p =>
    rw [← update]
    exact (Cmd.clear_exec hf).map (f := fun _ => Sum.inr p)
  case ask r next => exact (query_exec h r hz hr).map (f := fun b => Sum.inr (next b))
  case halt => exact Cmd.jump_exec hf

theorem play_exec {x : M.Config} {bit} (hm : M.Halts I k W x bit) :
    ∃ z, bitSpace z ≤ k ∧
      (play M n l q x.1).Exec O s (a+k+b) (overlay M n v x.2) (overlay M n v z) bit := by
  induction hm with
  | done ok step =>
    have hst := single_exec h ok.1 _ ok.2
    unfold Machine.step at step
    rw [step] at hst
    exact ⟨_, ok.1, Cmd.loop_done hst⟩
  | next ok step _ ih =>
    obtain ⟨z, hz, he⟩ := ih
    have hst := single_exec h ok.1 _ ok.2
    unfold Machine.step at step
    rw [step] at hst
    exact ⟨z, hz, Cmd.loop_next hst he⟩

end

variable (M) (n)

def scratch : List ℕ := Finset.univ.toList.map (slot M n)

def setup (dx dy : ℕ) : Cmd Unit :=
  (Cmd.copy (slot M n (M.input 0)) dx).seq (Cmd.copy (slot M n (M.input 1)) dy)

theorem setup_exec {rx ry : R} {x y : ℕ} (hl : Loaded n l vars v)
    (hx : vars rx = x) (hy : vars ry = y)
    (hv : Fits v a) (hk : bitSpace (M.init x y 0).2 ≤ k) :
    (setup M n (l rx) (l ry)).Exec O s (a+k) v (overlay M n v (M.init x y 0).2) () := by
  have sx : x.size ≤ k := by
    simpa [Machine.init_reg] using (Machine.reg_size_le _ (M.input 0)).trans hk
  have eqm : overlay M n v (M.init x y 0).2 =
      put (put v (slot M n (M.input 0)) x) (slot M n (M.input 1)) y := by
    funext t
    by_cases ht : t ∈ Set.range (slot M n)
    · obtain ⟨r, rfl⟩ := ht
      rw [read]
      by_cases e : r = M.input 1
      · rw [e, put_self, Machine.init_reg]
        simp
      rw [put_other ((slot_inj M n).ne e)]
      by_cases f : r = M.input 0
      · rw [f, put_self, Machine.init_reg]
        simp
      rw [put_other ((slot_inj M n).ne f), hl.clean _ (slot_lo ..)]
      simp only [Machine.init, ite_eq_right f, ite_eq_right e, ite_self]
    · rw [put_other (fun e => ht ⟨_, e.symm⟩), put_other (fun e => ht ⟨_, e.symm⟩), outside ht]
  have h₁ := Cmd.copy_exec (O := O) (s := s) (r := slot M n (M.input 0)) (t := l rx)
    (hv.mono (Nat.le_add_right _ k))
  rw [hl.val, hx] at h₁
  have h₂ := Cmd.copy_exec (O := O) (s := s) (r := slot M n (M.input 1)) (t := l ry)
    ((hv.put (slot M n (M.input 0)) x).mono (Nat.add_le_add_left sx _))
  rw [put_other (lt_of_lt_of_le (hl.low _) (slot_lo ..)).ne, hl.val, hy] at h₂
  rw [eqm]
  exact h₁.seq h₂

theorem wipe (hl : Loaded n l vars v) (hv : Fits v a) (hz : bitSpace z ≤ k) :
    (Cmd.wipe (scratch M n)).Exec O s (a+k) (overlay M n v z) v () := by
  apply Cmd.wipe_exec _ ((fits hv).mono (Nat.add_le_add_left hz _))
  · intro t ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    exact hl.clean _ (slot_lo ..)
  · intro t ht
    apply outside
    rintro ⟨r, rfl⟩
    exact ht (List.mem_map.mpr ⟨r, by simp, rfl⟩)

def invoke (rx ry : R) (q : Proc (Option R)) : Proc R :=
  fun n l d =>
    (setup M n (l rx) (l ry)).seq <|
    (play M n l q M.start).bind <| fun bit =>
      (Cmd.wipe (scratch M n)).seq (Cmd.push d bit)

theorem valid {rx ry : R} {x y : ℕ} {bit : Bool} (hx : vars rx = x) (hy : vars ry = y)
    (hm : M.Halts I k W (M.init x y 0) bit)
    (hq : ∀ i, i ∈ W → Valid q O s (addReg vars i) b (I i).toNat) :
    Valid (invoke M rx ry q) O s vars (k+b+1) bit.toNat := by
  refine ⟨(size_bit _).trans (Nat.succ_pos _), ?_⟩
  intro n l d v w hl hd hv
  obtain ⟨z, hz, he⟩ := play_exec ⟨hl, hv, hq⟩ hm
  apply Cmd.Exec.seq ((setup_exec M n hl hx hy hv hm.ok.1).mono (by omega))
  apply Cmd.Exec.bind (he.mono (by omega))
  apply Cmd.Exec.seq ((wipe M n hl hv hz).mono (by omega))
  simpa only [hd.zero, mul_zero, zero_add] using
    Cmd.push_exec (O := O) (s := s) (r := d) (b := bit)
      (hv.mono (Nat.le_add_right _ (k+b+1)))

end Inline

/-- Run a machine with light inputs and with its oracle supplied by a procedure.
Space adds (not multiplies); this precision matters for rate composition. -/
theorem Can.call (M : Machine) {I : α → Bits} {W : α → Set ℕ}
    {x y : α → ℕ} {out : α → Bool}
    (hm : ∀ᶠ a in E.l, M.Halts (I a) (w a) (W a) (M.init (x a) (y a) 0) (out a))
    (hx : Light E x) (hy : Light E y)
    (provider : ∀ {β : Type u} {F : Env β} {p}, Extends E F p →
      ∀ {i : β → ℕ}, (∀ᶠ a in F.l, i a ∈ W (p a)) → Resident F i →
        Can F (fun a => b (p a)) (fun a => (I (p a) (i a)).toNat)) :
    Can E (fun a => w a + b a) (fun a => (out a).toNat) := by
  apply hx.up.bindSmall hx.small
  have hy' := hy.lift (Extends.give E x)
  apply hy'.up.bindSmall hy'.small
  let F := (E.give x).give y
  have e : Extends E F id := (Extends.give E x).trans (.give ..)
  let r (a : α) (i : ℕ) := i ∈ W a
  obtain ⟨q, j, hq⟩ := provider
    ((e.trans (.fiber F r)).trans (.give _ Prod.snd)) F.mem_fiber (.given ..)
  have hq' := F.eventually_fiber.mp hq
  change ∀ᶠ a in E.l, ∀ i, i ∈ W a →
    Valid q (E.o a) (E.reads a) (addReg (F.vals a) i)
      (b a + j * E.z a) (I a i).toNat at hq'
  let rx : F.Reg := some none
  let ry : F.Reg := none
  refine ⟨Inline.invoke M rx ry q, j+1, (hm.and hq').mono fun a h => ?_⟩
  refine (Inline.valid (rx := rx) (ry := ry) (vars := F.vals a) M
    (x := x a) (y := y a) rfl rfl h.1 h.2).mono ?_
  change _ ≤ w a + b a + (j+1)*E.z a
  have := E.pos a
  rw [Nat.succ_mul]
  omega

end OAI.MathematicalPhysics.NewtonianGravity.NC.RAM
