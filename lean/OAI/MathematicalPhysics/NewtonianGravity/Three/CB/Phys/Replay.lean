module

public import OAI.MathematicalPhysics.NewtonianGravity.Body

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

variable {d k : ℕ} {A : Alphabet d}

@[expose] public section

/-! ## Network

Include one spare node and loop; useful as a fallback.
-/

inductive Node (g : Whole A k)
  | hub
  | mouth (l : A.Label) (output : Bool)
  | inner (n : g.N)
  | spare

inductive Edge (g : Whole A k)
  | instr (e : g.E)
  | spare
  deriving Inhabited -- spare

variable {g : Whole A k}

instance : Finite (Node g) := by
  let f : Bool ⊕ (A.Label × Bool) ⊕ g.N → Node g
    | .inl false => .hub
    | .inl true => .spare
    | .inr (.inl (l, b)) => .mouth l b
    | .inr (.inr n) => .inner n
  apply Finite.of_surjective f
  intro x; cases x with
  | hub => exact ⟨.inl false, rfl⟩
  | spare => exact ⟨.inl true, rfl⟩
  | mouth l b => exact ⟨.inr (.inl (l, b)), rfl⟩
  | inner n => exact ⟨.inr (.inr n), rfl⟩

instance : Finite (Edge g) := by
  apply Finite.of_surjective (fun x : Option g.E => x.elim Edge.spare Edge.instr)
  intro e; cases e with
  | instr e => exact ⟨some e, rfl⟩
  | spare => exact ⟨none, rfl⟩

namespace Node

def attach (g : Whole A k) (out : Bool) : End A → Node g
  | .inl _ => .hub
  | .inr l => .mouth l out

def plug (g : Whole A k) (out : Bool) : End A ⊕ g.N → Node g :=
  Sum.elim (attach g out) .inner

theorem plug_injective (g : Whole A k) (out : Bool) :
    Function.Injective (plug g out) := by
  rintro ((⟨⟩ | _) | _) ((⟨⟩ | _) | _) e <;> cases e <;> rfl

theorem plug_ne (g : Whole A k) (out : Bool) (x) : plug g out x ≠ .spare := by
  rcases x with ((_ | _) | _) <;> nofun

end Node

namespace Edge

def src : Edge g → Node g
  | .instr e => .plug g false (g.src e)
  | .spare => .spare

def dst : Edge g → Node g
  | .instr e => .plug g true (g.dst e)
  | .spare => .spare

def lab : Edge g → Stencil d k
  | .instr e => g.lab e
  | .spare => .tick 0

theorem split : ∀ {e e' : Edge g}, e ≠ e' → e.src = e'.src →
    e.lab.left.Apart e'.lab.left
  | .instr _, .instr _, ne, h =>
    g.split (ne ∘ congrArg instr) (Node.plug_injective g false h)
  | .instr e, .spare, _, h => (Node.plug_ne _ _ (g.src e) h).elim
  | .spare, .instr e, _, h => (Node.plug_ne _ _ (g.src e) h.symm).elim
  | .spare, .spare, ne, _ => (ne rfl).elim

theorem join : ∀ {e e' : Edge g}, e ≠ e' → e.dst = e'.dst →
    e.lab.right.Apart e'.lab.right
  | .instr _, .instr _, ne, h =>
    g.join (ne ∘ congrArg instr) (Node.plug_injective g true h)
  | .instr e, .spare, _, h => (Node.plug_ne _ _ (g.dst e) h).elim
  | .spare, .instr e, _, h => (Node.plug_ne _ _ (g.dst e) h.symm).elim
  | .spare, .spare, ne, _ => (ne rfl).elim

theorem src_ne (e : Edge g) (l) : e.src ≠ .mouth l true := by
  cases e with
  | instr e =>
    rw [src]
    rcases g.src e with ((_ | _) | _) <;> nofun
  | spare => nofun

theorem dst_ne (e : Edge g) (l) : e.dst ≠ .mouth l false := by
  cases e with
  | instr e =>
    rw [dst]
    rcases g.dst e with ((_ | _) | _) <;> nofun
  | spare => nofun

end Edge

/-! ## Symbolic steps

Given cue (fixed), node and contents of stacks, we can select the
next instruction. Even in fallback cases we preserve stack size.
-/

abbrev Snapshot (g : Whole A k) := Node g × Stack d k

def Enabled (c : ℕ) (x : Snapshot g) (e : Edge g) : Prop :=
  x.1 = e.src ∧ e.lab.left.Lit c x.2

def select (c : ℕ) (x : Snapshot g) : Edge g := by
  classical
  exact if h : ∃ e, Enabled c x e then h.choose else .spare

theorem Enabled.unique {c} {x : Snapshot g} {e e' : Edge g}
    (h : Enabled c x e) (h' : Enabled c x e') : e = e' := by
  by_contra ne
  exact (Edge.split ne (h.1.symm.trans h'.1)).not_lit h.2 h'.2

theorem Enabled.selected {c} {x : Snapshot g} {e} (h : Enabled c x e) : select c x = e := by
  rw [select, dite_eq_left (show ∃ e, Enabled c x e from ⟨e, h⟩)]
  exact Enabled.unique (Exists.choose_spec _) h

theorem select_iff (c : ℕ) (x : Snapshot g) (e : Edge g) :
    select c x = e ↔ Enabled c x e ∨ ((¬ ∃ e', Enabled c x e') ∧ Edge.spare = e) := by
  constructor
  · rintro rfl
    unfold select
    split
    · exact .inl (Exists.choose_spec _)
    · rename_i h
      exact .inr ⟨h, rfl⟩
  · rintro (h | ⟨h, e⟩)
    · exact h.selected
    · rw [select, dite_eq_right h, e]

def update (c : ℕ) (x : Snapshot g) : Snapshot g :=
  let e := select c x
  (e.dst, e.lab.next x.2)

theorem size_update (c : ℕ) (x : Snapshot g) : (update c x).2.size = x.2.size := by
  have h : (select c x).lab.left.Lit c x.2 := by
    rcases (select_iff c x _).mp rfl with h | ⟨-, e⟩
    · exact h.2
    · rw [← e]
      trivial
  exact Stencil.size_next _ h

theorem weight_exists (g : Whole A k) :
    ∃ K, ∀ (e : Edge g) i, (e.lab.wt i).natAbs ≤ K := by
  obtain ⟨K, h⟩ := (Set.finite_range
    (fun p : Edge g × Fin d => (p.1.lab.wt p.2).natAbs)).bddAbove
  exact ⟨K, fun e i => h ⟨(e, i), rfl⟩⟩

def weightLimit (g : Whole A k) := (weight_exists g).choose

theorem weight_le (e : Edge g) (i) : (e.lab.wt i).natAbs ≤ weightLimit g :=
  (weight_exists g).choose_spec _ _

abbrev Annotated (g : Whole A k) := Node g × State d k

def attach (g : Whole A k) (out : Bool) (p : End A × State d k) : Annotated g :=
  (.attach g out p.1, p.2)

/-- Network edge execution. -/
structure Play (r : Scene d) (e : Edge g) (x y : Annotated g) : Prop where
  src : x.1 = e.src
  dst : y.1 = e.dst
  localOK : Local r e.lab x.2 y.2

end -- public

namespace Replay

variable (g : Whole A k)

/-! ## Lift executions to the network -/

private def points (a : Stencil d k) (u v : Node g) : Prop :=
  ∃ e : Edge g, a = e.lab ∧ u = e.src ∧ v = e.dst

private theorem trace {i o l} (h : g.Trace i o l) :
    Plays (points g) l (.plug g false i) (.plug g true o) := by
  induction h with
  | edge e => exact .single ⟨.instr e, rfl, rfl, rfl⟩
  | join _ _ h h' => exact h.append h'

private def joint (r : Scene d) (a : Stencil d k) (x y : Annotated g) : Prop :=
  ∃ e : Edge g, a = e.lab ∧ Play r e x y

private theorem zip {r l u v} (h : Plays (points g) l u v)
    {x y} (hp : Plays (Local r) l x y) :
    Plays (joint g r) l (u, x) (v, y) := by
  induction h generalizing x y with
  | nil =>
    cases hp
    exact .nil _
  | cons ha _ ih =>
    obtain ⟨e, rfl, hu, hv⟩ := ha
    cases hp with
    | cons hlo hp => exact .cons ⟨e, rfl, hu, hv, hlo⟩ (ih hp)

/-! ## Prefix formulas -/

variable [Space d] (s : Step A)

@[expose] public section

def snap : ℕ → Snapshot g
  | 0 => (.attach g false (src k s).1, (src k s).2.stack)
  | i + 1 => update (cue s) (snap i)

theorem snap_size (i) : (snap g s i).2.size = Dig.len s.w := by
  induction i with
  | zero => exact size_src k s
  | succ _ ih => rw [snap, size_update, ih]

def edge (i : ℕ) := select (cue s) (snap g s i)

/-- One raw pose update. -/
def virt (i : ℕ) :=
  (edge g s i).lab.virt (snap g s i).2 (snap g s (i + 1)).2

def deposit (i : ℕ) : ℂ :=
  bif (edge g s i).lab.button then 0 else (virt g s i).k 0

def cash (n : ℕ) := ∑ i ∈ Finset.range n, deposit g s i

def net (n : ℕ) (x : Fin d) := ∑ i ∈ Finset.range n, (edge g s i).lab.wt x

def cap := weightLimit g * budget s.w

/-- Zero out oversized exponents for safety (off the domain of execution). -/
def short (n : ℕ) (x : Fin d) : ℤ :=
  if (net g s n x).natAbs ≤ cap g s then net g s n x else 0

theorem short_le (n x) : (short g s n x).natAbs ≤ cap g s := by
  rw [short]
  split
  · assumption
  · exact Nat.zero_le _

def serial (n : ℕ) :=
  ∑ i ∈ Finset.range n, bif (edge g s i).lab.button then i + 1 else 0

/-- In a valid execution, position just after the unique button if
the length-`n` prefix includes it; zero if not. -/
def cut (n : ℕ) := min (serial g s n) n

/- Raw pose: total central deposits, total diagonal,
and a button factor conjugated by the pre-button diagonal. -/
def adjustment (j : ℕ) : Lift d ℂ :=
  if j = 0 then 1
  else (diag (short g s j))⁻¹ * (virt g s (j - 1) * diag (short g s j))

def pose (n : ℕ) : Lift d ℂ :=
  Lift.central (cash g s n) *
    (diag (short g s n) * (adjustment g s (cut g s n) * (src k s).2.pose))

def state (n : ℕ) : Annotated g :=
  ((snap g s n).1, ⟨(snap g s n).2, pose g s n⟩)

def presses (n : ℕ) :=
  ∑ i ∈ Finset.range n, (edge g s i).lab.button.toNat

@[simp] theorem presses_zero : presses g s 0 = 0 := by simp [presses]
theorem presses_succ (n) :
    presses g s (n + 1) = presses g s n + (edge g s n).lab.button.toNat :=
  Finset.sum_range_succ ..

theorem presses_mono : Monotone (presses g s) :=
  monotone_nat_of_le_succ (fun i => by rw [presses_succ]; exact Nat.le_add_right ..)

end -- public

private def charges (n) :=
  ∑ i ∈ Finset.range n, (edge g s i).lab.charge.toNat

private theorem charges_succ (n) :
    charges g s (n + 1) = charges g s n + (edge g s n).lab.charge.toNat :=
  Finset.sum_range_succ ..

/-! ## Updating the prefix -/

private theorem net_succ (n x) :
    net g s (n + 1) x = net g s n x + (edge g s n).lab.wt x :=
  Finset.sum_range_succ ..

private theorem net_le (n x) :
    (net g s n x).natAbs ≤ weightLimit g * charges g s n := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    rw [net_succ, charges_succ, Nat.mul_add]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ih ?_)
    by_cases h : (edge g s n).lab.wt = 0
    · rw [h]; exact Nat.zero_le _
    · rw [Stencil.charge, decide_eq_true h, Bool.toNat_true, Nat.mul_one]
      exact weight_le ..

private theorem short_eq (n) (h : charges g s n ≤ budget s.w) :
    short g s n = net g s n := by
  funext x
  exact ite_eq_left ((net_le g s n x).trans (Nat.mul_le_mul_left _ h))

private theorem short_succ (n) (h : charges g s (n + 1) ≤ budget s.w) :
    short g s (n + 1) = (edge g s n).lab.wt + short g s n := by
  rw [short_eq _ _ _ h, short_eq]
  · funext x
    rw [net_succ, Pi.add_apply, add_comm]
  · apply le_trans _ h
    rw [charges_succ]
    exact Nat.le_add_right ..

private theorem serial_succ (n) :
    serial g s (n + 1) = serial g s n + bif (edge g s n).lab.button then n + 1 else 0 :=
  Finset.sum_range_succ ..

private theorem serial_le (n) : serial g s n ≤ presses g s n * n := by
  induction n with
  | zero => simp [serial]
  | succ n ih =>
    rw [serial_succ, presses_succ, Nat.add_mul]
    refine Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.le_succ n))) ?_
    cases (edge g s n).lab.button <;> simp

private theorem cut_eq (n) (h : presses g s n ≤ 1) :
    cut g s n = serial g s n :=
  min_eq_left ((serial_le g s n).trans (by simpa using Nat.mul_le_mul_right n h))

private theorem cash_succ (n) : cash g s (n + 1) = deposit g s n + cash g s n :=
  (Finset.sum_range_succ ..).trans (add_comm ..)

/-- Prefix product recurrence. -/
private theorem pose_succ (n)
    (hp : presses g s (n + 1) ≤ 1) (hq : charges g s (n + 1) ≤ budget s.w)
    (hn : (edge g s n).lab.button = false →
      ∃ c, virt g s n = Lift.central c * diag (edge g s n).lab.wt) :
    pose g s (n + 1) = virt g s n * pose g s n := by
  have hp0 := (presses_mono g s (Nat.le_succ n)).trans hp
  rw [pose, pose, cut_eq _ _ _ hp, cut_eq _ _ _ hp0, serial_succ, cash_succ, deposit]
  cases b : (edge g s n).lab.button with
  | false =>
    obtain ⟨c, hc⟩ := hn b
    have e : (virt g s n).k 0 = c := by
      rw [hc, Lift.k_mul, diag_k, zero_add, Lift.k_central]
    rw [Bool.cond_false, Bool.cond_false, e, add_zero, short_succ _ _ _ hq, diag_add,
      Lift.central_add, hc]
    simp only [mul_assoc]
    rw [(Lift.central_commute (cash g s n) (diag (edge g s n).lab.wt)).left_comm]
  | true =>
    have p0 : presses g s n = 0 := by
      rw [presses_succ, b, Bool.toNat_true] at hp
      omega
    have s0 : serial g s n = 0 := by
      simpa [p0] using serial_le g s n
    rw [Bool.cond_true, Bool.cond_true, zero_add, s0, zero_add,
      adjustment, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      adjustment, ite_eq_left rfl, short_succ _ _ _ hq,
      (edge g s n).lab.weightless b, zero_add, one_mul]
    simp only [mul_assoc]
    rw [mul_inv_cancel_left, (Lift.central_commute (cash g s n) (virt g s n)).left_comm]

/-! ## Replay matches execution -/

public theorem state_zero :
    state g s 0 = attach g false (src k s) := by
  have h : short g s 0 = 0 := by
    funext x
    simp [short, net]
  simp [state, attach, snap, pose, cash, cut, adjustment, h]

private theorem follows {r : Scene d} (hc : r.cue = cue s) {n : ℕ} {e y}
    (h : Play r e (state g s n) y) :
    edge g s n = e := by
  have hl := h.localOK.litL
  rw [hc] at hl
  exact Enabled.selected ⟨h.src, hl⟩

private theorem advances {r : Scene d} {n : ℕ} {y}
    (h : Play r (edge g s n) (state g s n) y)
    (hp : presses g s (n + 1) ≤ 1) (hq : charges g s (n + 1) ≤ budget s.w) :
    state g s (n + 1) = y := by
  have ns : snap g s (n + 1) = (y.1, y.2.stack) := by
    rw [snap]
    exact Prod.ext h.dst.symm h.localOK.next
  have hv : virt g s n =
      (edge g s n).lab.virt (state g s n).2.stack y.2.stack := by
    rw [virt, ns]
    rfl
  have hn : (edge g s n).lab.button = false →
      ∃ c, virt g s n = Lift.central c * diag (edge g s n).lab.wt := by
    rw [hv]
    exact h.localOK.normal
  have ep : pose g s (n + 1) = y.2.pose := by
    rw [pose_succ _ _ _ hp hq hn, hv]
    exact h.localOK.step.symm
  rw [state, ns, ep]

private theorem aligns {r : Scene d} {l x y}
    (hc : r.cue = cue s) (h : Plays (joint g r) l x y)
    (n : ℕ) (hx : state g s n = x)
    (hp : presses g s n + l.countP Stencil.button ≤ 1)
    (hq : charges g s n + l.countP Stencil.charge ≤ budget s.w) :
    state g s (n + l.length) = y ∧ presses g s (n + l.length) ≤ 1 ∧
      ∀ i, n ≤ i → i < n + l.length →
        Play r (edge g s i) (state g s i) (state g s (i + 1)) := by
  induction h generalizing n with
  | nil =>
    rw [List.length_nil, Nat.add_zero]
    exact ⟨hx, hp, fun _ hi hi' => False.elim (Nat.not_lt_of_ge hi hi')⟩
  | @cons _ l x _ _ h _ ih =>
    subst x
    obtain ⟨e, rfl, he⟩ := h
    obtain rfl := follows g s hc he
    simp only [List.countP_cons] at hp hq
    have hp' : presses g s (n + 1) + l.countP Stencil.button ≤ 1 := by
      rw [presses_succ, Nat.add_assoc, Nat.add_comm (Bool.toNat _)]
      simpa [Bool.toNat, Bool.cond_eq_ite] using hp
    have hq' : charges g s (n + 1) + l.countP Stencil.charge ≤ budget s.w := by
      rw [charges_succ, Nat.add_assoc, Nat.add_comm (Bool.toNat _)]
      simpa [Bool.toNat, Bool.cond_eq_ite] using hq
    have hx' := advances g s he
      ((Nat.le_add_right ..).trans hp') ((Nat.le_add_right ..).trans hq')
    obtain ⟨hend, hk, hplay⟩ := ih (n + 1) hx' hp' hq'
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    refine ⟨hend, hk, fun i hi hi' => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hni
    · rw [hx']
      exact he
    · exact hplay _ hni hi'

public theorem correct {z : Pairs d ℂ} {n}
    (h : Exec (scene A z (cue s)) g
      (src k s).1 (src k s).2
      (dst k s).1 (dst k s).2 n (budget s.w) 1) :
    state g s n = attach g true (dst k s) ∧ presses g s n ≤ 1 ∧
      ∀ i < n, Play (scene A z (cue s)) (edge g s i)
        (state g s i) (state g s (i + 1)) := by
  obtain ⟨l, ht, hl, rfl, hq, hp⟩ := h
  have hj : Plays (joint g (scene A z (cue s))) l
      (attach g false (src k s)) (attach g true (dst k s)) :=
    zip g (trace g ht) hl
  have h := aligns g s rfl hj 0 (state_zero g s)
    (by rw [presses_zero, hp, Nat.zero_add])
    (by simpa [charges] using hq)
  rw [Nat.zero_add] at h
  exact ⟨h.1, h.2.1, fun i => h.2.2 _ (Nat.zero_le i)⟩

end Replay
end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys
