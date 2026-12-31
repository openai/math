module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.MacroCore
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Runs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NC

/-!
# Laws of macro execution

## At a single size

First, work independently of prediction context. In particular, to see that a
recorded execution is forced on another domain one may reason on even a single overlap point:
the band witnesses are unambiguous.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open CB

variable {d : ℕ} {f : Format} {dom dom' : Set (Pairs d ℂ)} {s a b : State d}
  {p q : Plan d} {t u : Tape d}

namespace Step

variable {o : Token d} {w w' : ℕ}

protected theorem mono (h : Step f o dom s a w) (hdom : dom' ⊆ dom) :
    Step f o dom' s a w :=
  {h with valid := fun _ hz => h.valid _ (hdom hz)}

theorem frame (h : Step f o dom s a w) (x : Lift d ℂ) (hx : Set.MapsTo x.f dom' dom) :
    Step f o dom' (s.frame x) (a.frame x) w where
  fits := h.fits
  valid _ hz := h.valid _ (hx hz)
  mem := h.mem
  pose := (mul_assoc _ _ _).symm.trans (congrArg (· * x) h.pose)
  unused := h.unused

theorem rev (h : Step f o dom s a w) : Step f o.rev dom a s w where
  fits := (Token.fits_rev ..).mpr h.fits
  valid z hz := by
    rw [← h.mem, ← h.pose]
    exact (h.valid z hz).rev
  mem := by rw [← h.mem, Token.next_rev_next]
  pose := by rw [← h.mem, Token.act_rev_next, ← h.pose, inv_mul_cancel_left]
  unused := by
    have h' : uses o.rev a.mem = uses o s.mem := by
      rw [← h.mem]
      cases o with
      | read => exact Token.want_toggle ..
      | pulse | skip | gate => rfl
    rw [h']
    exact h.unused

private theorem wit_unique {z : ℂ} (h : ‖z - w‖ ≤ 1 / 4) (h' : ‖z - w'‖ ≤ 1 / 4) :
    w = w' := by
  have hlt : ‖(w : ℂ) - w'‖ < 1 :=
    (norm_sub_le_norm_sub_add_norm_sub _ z _).trans_lt
      ((add_le_add ((norm_sub_rev _ _).le.trans h) h').trans_lt (by norm_num))
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast w',
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hlt
  have : (w : ℝ) < w' + 1 ∧ (w' : ℝ) < w + 1 := by
    exact ⟨sub_lt_iff_lt_add'.mp h₂, sub_lt_iff_lt_add'.mp (by rwa [← neg_sub, neg_lt])⟩
  norm_cast at this
  omega

theorem wit_eq (h : Step f o dom s a w) (h' : Step f o dom s b w')
    (hne : dom.Nonempty) : w = w' := by
  obtain ⟨z, hz⟩ := hne
  cases hw : uses o s.mem
  · rw [h.unused hw, h'.unused hw]
  cases o with
  | read => exact wit_unique ((h.valid z hz).extra hw).2 ((h'.valid z hz).extra hw).2
  | pulse | skip | gate => contradiction

theorem dst_eq (h : Step f o dom s a w) (h' : Step f o dom s b w')
    (hne : dom.Nonempty) : a = b :=
  State.ext (by rw [← h.mem, ← h'.mem, h.wit_eq h' hne]) (h.pose.symm.trans h'.pose)

theorem src_bound (h : Step f o dom s a w) : ∀ z ∈ dom, ‖s.pose.f z‖ ≤ f.eps :=
  fun _ hz => (h.valid _ hz).small

theorem dst_in (h : Step f o dom s a w) (hm : s.mem.size ≤ f.width) :
    a.In f dom := by
  refine ⟨?_, h.rev.src_bound⟩
  rw [← h.mem]
  exact h.fits.size_next hm _

end Step

structure Tape.Agree (t u : Tape d) (len : ℕ) : Prop where
  state (i) : i ≤ len → t.state i = u.state i
  wit (i) : i < len → t.wit i = u.wit i

namespace Valid

protected theorem mono (h : Valid f p dom a b t) (hdom : dom' ⊆ dom) :
    Valid f p dom' a b t :=
  ⟨h.start, h.stop, fun _ hi => ⟨(h.ok _ hi).1, fun _ hz => (h.ok _ hi).2 _ (hdom hz)⟩,
    fun _ hi => (h.step _ hi).mono hdom⟩

theorem frame (h : Valid f p dom a b t) (x : Lift d ℂ) (hx : Set.MapsTo x.f dom' dom) :
    Valid f p dom' (a.frame x) (b.frame x) (t.frame x) where
  start := congrArg (·.frame x) h.start
  stop := congrArg (·.frame x) h.stop
  ok _ hi := ⟨(h.ok _ hi).1, fun _ hz => (h.ok _ hi).2 _ (hx hz)⟩
  step _ hi := (h.step _ hi).frame x hx

theorem start_in (h : Valid f p dom a b t) : a.In f dom :=
  h.start ▸ h.ok 0 (Nat.zero_le _)

theorem stop_in (h : Valid f p dom a b t) : b.In f dom :=
  h.stop ▸ h.ok _ le_rfl

theorem agree (h : Valid f p dom s a t) (h' : Valid f p dom s b u) (hne : dom.Nonempty) :
    t.Agree u p.length := by
  have e i (hi : i ≤ p.length) : t.state i = u.state i := by
    induction i with
    | zero => rw [h.start, h'.start]
    | succ i ih =>
      have h₁ := h.step i hi
      rw [ih (Nat.le_of_succ_le hi)] at h₁
      exact h₁.dst_eq (h'.step _ hi) hne
  refine ⟨e, fun i hi => ?_⟩
  have h₁ := h.step _ hi
  rw [e _ hi.le] at h₁
  exact h₁.wit_eq (h'.step _ hi) hne

theorem dst_eq (h : Valid f p dom s a t) (h' : Valid f p dom s b u) (hne : dom.Nonempty) :
    a = b := by
  rw [← h.stop, ← h'.stop]
  exact (h.agree h' hne).state _ le_rfl

theorem congr (h : Valid f p dom a b t) (e : t.Agree u p.length) : Valid f p dom a b u where
  start := (e.state 0 (Nat.zero_le _)).symm.trans h.start
  stop := (e.state _ le_rfl).symm.trans h.stop
  ok _ hi := e.state _ hi ▸ h.ok _ hi
  step i hi := by
    rw [← e.state i hi.le, ← e.state (i + 1) hi, ← e.wit i hi]
    exact h.step i hi

end Valid

open Classical in
/-- Canonical tape through a point, if a valid one exists. -/
def run (f : Format) (p : Plan d) (s : State d) (z : Pairs d ℂ) : Tape d :=
  if h : ∃ t, ∃ a, Valid f p {z} s a t then h.choose else default

theorem Valid.agree_run (h : Valid f p dom a b t) {z} (hz : z ∈ dom) :
    t.Agree (run f p a z) p.length := by
  have h' := h.mono (Set.singleton_subset_iff.mpr hz)
  have e : ∃ t, ∃ b, Valid f p {z} a b t := ⟨_, _, h'⟩
  rw [run, dite_eq_left e]
  obtain ⟨_, h''⟩ := e.choose_spec
  exact h'.agree h'' (Set.singleton_nonempty _)

theorem Valid.run (h : Valid f p dom a b t) {z} (hz : z ∈ dom) :
    Valid f p dom a b (Macro.run f p a z) :=
  h.congr (h.agree_run hz)

/-! ### Composition -/

def Tape.single (a b : State d) (w : ℕ) : Tape d :=
  ⟨fun i => if i = 0 then a else b, fun _ => w⟩

def Tape.idle (a : State d) : Tape d := ⟨fun _ => a, fun _ => 0⟩

def Tape.rev (t : Tape d) (len : ℕ) : Tape d :=
  ⟨fun i => t.state (len - i), fun i => t.wit (len - 1 - i)⟩

def Tape.append (t : Tape d) (len : ℕ) (u : Tape d) : Tape d :=
  ⟨fun i => if i < len then t.state i else u.state (i - len),
   fun i => if i < len then t.wit i else u.wit (i - len)⟩

def Tape.shift (t : Tape d) (off : ℕ) : Tape d :=
  ⟨fun i => t.state (off + i), fun i => t.wit (off + i)⟩

namespace Valid

theorem single {o : Token d} {w} (h : Step f o dom a b w) (hm : a.mem.size ≤ f.width) :
    Valid f [o] dom a b (.single a b w) where
  start := rfl
  stop := rfl
  ok i _ := by
    cases i with
    | zero => exact ⟨hm, h.src_bound⟩
    | succ => exact h.dst_in hm
  step i hi := by
    have : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    exact h

theorem idle (h : a.In f dom) (n : ℕ) :
    Valid f (List.replicate n .skip) dom a a (.idle a) where
  start := rfl
  stop := rfl
  ok _ _ := h
  step i hi := by
    rw [List.getElem_replicate]
    refine ⟨trivial, fun z hz => ?_, rfl, one_mul _, fun _ => rfl⟩
    have hs := h.2 z hz
    exact ⟨hs, hs, trivial⟩

theorem rev (h : Valid f p dom a b t) :
    Valid f (undo p) dom b a (t.rev p.length) where
  start := h.stop
  stop := by simpa only [length_undo, Tape.rev, Nat.sub_self] using h.start
  ok _ _ := h.ok _ (Nat.sub_le ..)
  step i hi := by
    have hi' : i < p.length := (length_undo p) ▸ hi
    have hs := (h.step (p.length - 1 - i) (by omega)).rev
    rw [show p.length - 1 - i + 1 = p.length - i by omega] at hs
    simp only [undo, List.getElem_map, List.getElem_reverse, Tape.rev]
    rw [show p.length - (i + 1) = p.length - 1 - i by omega]
    exact hs

theorem left (h : Valid f (p ++ q) dom a b t) :
    Valid f p dom a (t.state p.length) t where
  start := h.start
  stop := rfl
  ok _ hi := h.ok _ (hi.trans (by simp))
  step i hi := by
    have hs := h.step i (hi.trans_le (by simp))
    rwa [List.getElem_append_left hi] at hs

theorem right (h : Valid f (p ++ q) dom a b t) :
    Valid f q dom (t.state p.length) b (t.shift p.length) where
  start := rfl
  stop := by simpa only [Tape.shift, List.length_append] using h.stop
  ok i hi := h.ok _ (by simpa using hi)
  step i hi := by
    have hs := h.step (p.length + i) (by simpa using hi)
    simpa only [List.getElem_append_right (Nat.le_add_right p.length i),
      Nat.add_sub_cancel_left, Nat.add_assoc, Tape.shift] using hs

theorem glue (h : Valid f p dom s a t) (h' : Valid f q dom a b (t.shift p.length)) :
    Valid f (p ++ q) dom s b t where
  start := h.start
  stop := by rw [List.length_append]; exact h'.stop
  ok i hi := by
    rcases lt_or_ge i p.length with hlt | hle
    · exact h.ok _ hlt.le
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact h'.ok j (by simpa using hi)
  step i hi := by
    rcases lt_or_ge i p.length with hlt | hle
    · rw [List.getElem_append_left hlt]
      exact h.step i hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [List.getElem_append_right hle, Nat.add_sub_cancel_left]
    exact h'.step j (by simpa using hi)

theorem append (h : Valid f p dom s a t) (h' : Valid f q dom a b u) :
    Valid f (p ++ q) dom s b (t.append p.length u) := by
  refine glue (h.congr ⟨?_, ?_⟩) (h'.congr ⟨?_, ?_⟩)
  · intro i hi
    rcases hi.lt_or_eq with hlt | rfl
    · exact (ite_eq_left hlt).symm
    simp [Tape.append, h.stop, h'.start]
  · intro i hi
    exact (ite_eq_left hi).symm
  · intro i _
    simp [Tape.shift, Tape.append]
  · intro i _
    simp [Tape.shift, Tape.append]

end Valid

/-! ### Sweeps -/

/-- Repeat (possibly varying the step). -/
def sweep (n : ℕ) (g : ℕ → Plan d) : Plan d := (List.range n).flatMap g

open NC

variable {n k : ℕ} {g : ℕ → Plan d}

theorem blocks_sweep (h : ∀ i < n, (g i).length = k) :
    UniformBlocks (List.range n) g k :=
  fun i hi => h i (List.mem_range.mp hi)

theorem length_sweep (h : ∀ i < n, (g i).length = k) : (sweep n g).length = n * k := by
  rw [sweep, (blocks_sweep h).length, List.length_range]

/-- Flatten boundary data on blocks (preferring the value from the next block over
the previous one where they touch). -/
def chain {α : Type*} (n k : ℕ) (f : ℕ → ℕ → α) (last : α) (i : ℕ) : α :=
  if i < n * k then f (i / k) (i % k) else last

namespace chain

variable {α : Type*} {F : ℕ → ℕ → α} {S : ℕ → α}

theorem boundary (h : ∀ i < n, F i 0 = S i ∧ F i k = S (i + 1)) (i : ℕ) (hi : i ≤ n) :
    chain n k F (S n) (i * k) = S i := by
  induction hi using Nat.decreasingInduction with
  | self => simp [chain]
  | of_succ i hi ih =>
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · rwa [Nat.mul_zero, ← (h i hi).1, (h i hi).2]
    rw [chain, ite_eq_left (Nat.mul_lt_mul_of_pos_right hi pos), Nat.mul_div_cancel _ pos,
      Nat.mul_mod_left, (h i hi).1]

theorem start (h : ∀ i < n, F i 0 = S i ∧ F i k = S (i + 1)) :
    chain n k F (S n) 0 = S 0 := by simpa only [Nat.zero_mul] using boundary h 0 (Nat.zero_le _)

theorem block (h : ∀ i < n, F i 0 = S i ∧ F i k = S (i + 1)) {i j}
    (hi : i < n) (hj : j ≤ k) :
    chain n k F (S n) (i * k + j) = F i j := by
  rcases hj.lt_or_eq with hj | rfl
  · have lt : i * k + j < n * k := calc
      _ < i * k + k := by gcongr
      _ = (i + 1) * k := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hi
    rw [chain, ite_eq_left lt, Nat.mul_comm i k, Nat.mul_add_div (Nat.zero_le j |>.trans_lt hj),
      Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.add_zero]
  rw [← Nat.succ_mul, boundary h (i + 1) hi, (h i hi).2]

theorem range {i} (hi : i < n * k) : i / k < n ∧ i % k < k :=
  ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
   Nat.mod_lt i (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hi))⟩

theorem next (h : ∀ i < n, F i 0 = S i ∧ F i k = S (i + 1)) {i} (hi : i < n * k) :
    chain n k F (S n) (i + 1) = F (i / k) (i % k + 1) :=
  (congrArg _ (by rw [← Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod])).trans
    (block h (range hi).1 (range hi).2)

end chain

def Tape.sweep (n k : ℕ) (t : ℕ → Tape d) (last : State d) : Tape d where
  state := chain n k (fun i => (t i).state) last
  wit i := (t (i / k)).wit (i % k)

theorem Valid.sweep (s : ℕ → State d) {t : ℕ → Tape d}
    (len : ∀ i < n, (g i).length = k) (last : (s n).In f dom)
    (ht : ∀ i < n, Valid f (g i) dom (s i) (s (i + 1)) (t i)) :
    Valid f (sweep n g) dom (s 0) (s n) (.sweep n k t (s n)) := by
  have h (i) (hi : i < n) : (t i).state 0 = s i ∧ (t i).state k = s (i + 1) := by
    rw [← len i hi]
    exact ⟨(ht i hi).start, (ht i hi).stop⟩
  refine ⟨chain.start h, ?_, ?_, ?_⟩
  · simp [length_sweep len, Tape.sweep, chain]
  · intro i _
    dsimp only [Tape.sweep, chain]
    split
    · rename_i lt
      obtain ⟨hi, hj⟩ := chain.range lt
      exact (ht _ hi).ok _ (by rw [len _ hi]; exact hj.le)
    · exact last
  intro i hi
  have lt := (length_sweep len) ▸ hi
  obtain ⟨hi', hj⟩ := chain.range lt
  simp only [Macro.sweep, (blocks_sweep len).getElem, List.getElem_range, Tape.sweep]
  rw [chain.next h lt, chain, ite_eq_left lt]
  exact (ht _ hi').step _ (by rw [len _ hi']; exact hj)

theorem Valid.sweep_pos (s : ℕ → State d) {t : ℕ → Tape d}
    (len : ∀ i < n, (g i).length = k) (pos : 0 < n)
    (ht : ∀ i < n, Valid f (g i) dom (s i) (s (i + 1)) (t i)) :
    Valid f (Macro.sweep n g) dom (s 0) (s n) (.sweep n k t (s n)) := by
  cases n with
  | zero => contradiction
  | succ n => exact sweep s len (ht n (Nat.lt_succ_self n)).stop_in ht

theorem sweep_succ (n) (g : ℕ → Plan d) :
    sweep (n + 1) g = sweep n g ++ g n := by
  simp [sweep, List.range_succ]

theorem sweep_split {i} (hi : i < n) (g : ℕ → Plan d) :
    ∃ rest, sweep n g = sweep i g ++ g i ++ rest := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨[], by rw [sweep_succ, List.append_nil]⟩
  | succ n _ ih =>
    obtain ⟨rest, h⟩ := ih
    exact ⟨rest ++ g n, by rw [sweep_succ, h, List.append_assoc]⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

end
end

/-!
## Composition of macro executions

Prediction versions of the laws above. Used for composing
higher-level macros while retaining random access to all poses and
witnesses, even in the presence of long loops.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

variable {α β : Type} {C : Ctx α} {D : Ctx β} {k : β → α} {m m' : NC.Mode}
variable {d : ℕ} {s s' u : α → State d} {r : α → Prop}

namespace RunsState

theorem congr (h : RunsState m C s) (he : s =ᶠ[C.l] s') : RunsState m C s' :=
  ⟨h.mem.congr (he.mono fun _ => congrArg _), h.pose.congr (he.mono fun _ => congrArg _)⟩

@[nc_forward] theorem lift (h : RunsState m C s) (e : Ext C D k) :
    RunsState m D (fun b => s (k b)) :=
  ⟨h.mem.lift e, h.pose.lift e⟩

theorem on (h : RunsState m C s) (t : Set α) : RunsState m (C.on t) s :=
  h.lift (Ext.on C t)

theorem mono (h : RunsState m C s) (he : Below m m') : RunsState m' C s :=
  ⟨he.runs h.mem, h.pose.mono he⟩

@[nc_via] theorem up (h : RunsState .nc C s) : RunsState m C s :=
  h.mono (Below.nc _)

@[nc] theorem make {x : α → ℕ} {y : α → Lift d ℂ}
    (hx : Runs m C x) (hy : RunsLift m C y) :
    RunsState m C (fun a => ⟨x a, y a⟩) := ⟨hx, hy⟩

attribute [nc] RunsState.mem RunsState.pose

@[nc] theorem frame (h : RunsState m C s) {x} (hx : RunsLift m C x) :
    RunsState m C (fun a => (s a).frame (x a)) :=
  ⟨h.mem, h.pose.mul hx⟩

theorem cases (hr : Runs m C r)
    (ht : RunsState m (C.on {a | r a}) s)
    (hf : RunsState m (C.on {a | ¬ r a}) s) :
    RunsState m C s :=
  ⟨hr.cases ht.mem hf.mem, RunsLift.cases hr ht.pose hf.pose⟩

theorem ite_on [DecidablePred r] (hr : Runs m C r)
    (ht : RunsState m (C.on {a | r a}) s)
    (hf : RunsState m (C.on {a | ¬ r a}) s') :
    RunsState m C (fun a => if r a then s a else s' a) :=
  cases hr (ht.congr (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hf.congr (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

@[nc] theorem ite [DecidablePred r] (hr : Runs m C r)
    (ht : RunsState m C s) (hf : RunsState m C s') :
    RunsState m C (fun a => if r a then s a else s' a) :=
  ite_on hr (ht.on _) (hf.on _)

theorem of_false (h : ∀ᶠ _ in C.l, False) : RunsState m C s :=
  ⟨Runs.of_false h, RunsLift.of_false h⟩

theorem of_subtype {t : Set α} (ht : ∀ᶠ a in C.l, a ∈ t)
    (h : RunsState m (C.pull (Subtype.val : t → α)) (fun a => s a.val)) :
    RunsState m C s :=
  ⟨Runs.of_subtype ht h.mem, RunsLift.of_subtype ht h.pose⟩

end RunsState

variable {f : α → Format} {p q : α → Plan d} {dom dom' : α → Set (Pairs d ℂ)}
variable {t t' : α → Tape d}

theorem onPre (e : Ext C D k) (r : α → Prop) :
    Ext (C.on {a | r a}) (D.on {b | r (k b)}) k :=
  (e.trans (Ext.on D _)).of_on D.mem_on

namespace Cert

theorem exec (h : Cert m C f p dom s s' t) :
    Exec m C f p dom s s' := ⟨_, h⟩

theorem lift (h : Cert m C f p dom s s' t) (e : Ext C D k) :
    Cert m D (fun b => f (k b)) (fun b => p (k b)) (fun b => dom (k b))
      (fun b => s (k b)) (fun b => s' (k b)) (fun b => t (k b)) :=
  ⟨e.tendsto.eventually h.valid, h.length.lift e, fun e' => h.state (e.trans e'),
    fun e' => h.wit (e.trans e')⟩

theorem mode (h : Cert m C f p dom s s' t) (he : Below m m') :
    Cert m' C f p dom s s' t :=
  ⟨h.valid, h.length, fun e _ hi hb => (h.state e hi hb).mono he,
    fun e _ hi hb => he.runs (h.wit e hi hb)⟩

/-- Modify validity data without changing length/tape. -/
theorem revalidate (h : Cert m C f p dom s s' t) {f' q dom' u v}
    (he : ∀ᶠ a in C.l, (p a).length = (q a).length)
    (hv : ∀ᶠ a in C.l, Valid (f' a) (q a) (dom' a) (u a) (v a) (t a)) :
    Cert m C f' q dom' u v t :=
  ⟨hv, h.length.congr he,
    fun e _ hi hb => h.state e hi
      (((e.tendsto.eventually he).and hb).mono fun _ h => h.2.trans_eq h.1.symm),
    fun e _ hi hb => h.wit e hi
      (((e.tendsto.eventually he).and hb).mono fun _ h => h.2.trans_eq h.1.symm)⟩

theorem agree (h : Cert m C f p dom s s' t)
    (ha : ∀ᶠ a in C.l, (t a).Agree (t' a) (p a).length) :
    Cert m C f p dom s s' t' :=
  ⟨(h.valid.and ha).mono (fun _ h => h.1.congr h.2), h.length,
    fun e _ hi hb => (h.state e hi hb).congr
      (((e.tendsto.eventually ha).and hb).mono fun _ h => h.1.state _ h.2),
    fun e _ hi hb => (h.wit e hi hb).congr
      (((e.tendsto.eventually ha).and hb).mono fun _ h => h.1.wit _ h.2)⟩

theorem tape (h : Cert m C f p dom s s' t) (he : t =ᶠ[C.l] t') :
    Cert m C f p dom s s' t' :=
  h.agree (he.mono fun _ h => by rw [h]; constructor <;> intros <;> rfl)

theorem cases_mode (hr : Runs m C r)
    (hl : Runs .nc C (fun a => (p a).length))
    (ht : Cert m (C.on {a | r a}) f p dom s s' t)
    (hf : Cert m (C.on {a | ¬ r a}) f p dom s s' t) :
    Cert m C f p dom s s' t where
  valid := ((C.eventually_on.mp ht.valid).and (C.eventually_on.mp hf.valid)).mono
    fun _ h => Classical.byCases h.1 h.2
  length := hl
  state e _ hi hb := RunsState.cases (hr.lift e)
    (ht.state (onPre e r) (hi.on _) (hb.filter_mono inf_le_left))
    (hf.state (onPre e _) (hi.on _) (hb.filter_mono inf_le_left))
  wit e _ hi hb := Runs.cases (hr.lift e)
    (ht.wit (onPre e r) (hi.on _) (hb.filter_mono inf_le_left))
    (hf.wit (onPre e _) (hi.on _) (hb.filter_mono inf_le_left))

theorem of_false (h : ∀ᶠ _ in C.l, False) :
    Cert m C f p dom s s' t :=
  ⟨h.mono (fun _ => False.elim), Runs.of_false h,
    fun e _ _ _ => RunsState.of_false (e.tendsto.eventually h),
    fun e _ _ _ => Runs.of_false (e.tendsto.eventually h)⟩

theorem of_subtype {v : Set α} (hv : ∀ᶠ a in C.l, a ∈ v)
    (h : Cert m (C.pull (Subtype.val : v → α))
      (fun a => f a.val) (fun a => p a.val) (fun a => dom a.val)
      (fun a => s a.val) (fun a => s' a.val) (fun a => t a.val)) :
    Cert m C f p dom s s' t where
  valid := ((eventually_comap.mp h.valid).and hv).mono fun a h => h.1 ⟨a, h.2⟩ rfl
  length := Runs.of_subtype hv h.length
  state := by
    intro β D k e i hi hb
    have e' := Ext.pull D (Subtype.val : {b | k b ∈ v} → β)
    exact RunsState.of_subtype (t := {b | k b ∈ v}) (e.tendsto.eventually hv)
      (h.state (Ext.of_pull (p := fun b => ⟨_, b.property⟩) (e.trans e'))
        (hi.lift e') (e'.tendsto.eventually hb))
  wit := by
    intro β D k e i hi hb
    have e' := Ext.pull D (Subtype.val : {b | k b ∈ v} → β)
    exact Runs.of_subtype (s := {b | k b ∈ v}) (e.tendsto.eventually hv)
      (h.wit (Ext.of_pull (p := fun b => ⟨_, b.property⟩) (e.trans e'))
        (hi.lift e') (e'.tendsto.eventually hb))

theorem frame (h : Cert m C f p dom s s' t)
    {x} (hx : RunsLift m C x)
    (hm : ∀ᶠ a in C.l, Set.MapsTo (x a).f (dom' a) (dom a)) :
    Cert m C f p dom'
      (fun a => (s a).frame (x a)) (fun a => (s' a).frame (x a))
      (fun a => (t a).frame (x a)) :=
  ⟨(h.valid.and hm).mono (fun _ h => h.1.frame _ h.2), h.length,
    fun e _ hi hb => (h.state e hi hb).frame (hx.lift e), h.wit⟩

theorem rev (h : Cert m C f p dom s s' t) :
    Cert m C f (fun a => undo (p a)) dom s' s
      (fun a => (t a).rev (p a).length) where
  valid := h.valid.mono fun _ => Valid.rev
  length := by simpa only [length_undo] using h.length
  state e _ hi _ := h.state e ((h.length.lift e).sub hi)
    (Eventually.of_forall fun _ => Nat.sub_le ..)
  wit e _ hi hb := h.wit e (((h.length.lift e).sub (Runs.const 1)).sub hi)
    (hb.mono fun _ h => by simp only [length_undo] at h; dsimp only; omega)

theorem append (h : Cert m C f p dom s u t) (h' : Cert m C f q dom u s' t') :
    Cert m C f (fun a => p a ++ q a) dom s s'
      (fun a => (t a).append (p a).length (t' a)) where
  valid := (h.valid.and h'.valid).mono fun _ h => h.1.append h.2
  length := by simpa only [List.length_append] using h.length.add h'.length
  state := by
    intro β D k e i hi hb
    have hl := h.length.lift e
    dsimp only [Tape.append]
    refine RunsState.ite_on (hi.lt hl).up
      (h.state (e.trans (Ext.on D _)) (hi.on _) (D.mem_on.mono fun _ h => h.le))
      (h'.state (e.trans (Ext.on D _)) ((hi.sub hl).on _) ?_)
    exact D.eventually_on.mpr (hb.mono fun _ h _ => by
      simp only [List.length_append] at h
      omega)
  wit := by
    intro β D k e i hi hb
    have hl := h.length.lift e
    dsimp only [Tape.append]
    refine Runs.ite_on (hi.lt hl).up
      (h.wit (e.trans (Ext.on D _)) (hi.on _) D.mem_on)
      (h'.wit (e.trans (Ext.on D _)) ((hi.sub hl).on _) ?_)
    exact D.eventually_on.mpr (hb.mono fun _ h h' => Nat.sub_lt_left_of_lt_add
      (le_of_not_gt h') (by simpa only [List.length_append] using h))

end Cert

/-! ### Execution API -/

attribute [nc_pred 3] Exec

namespace Exec

theorem length (h : Exec m C f p dom s s') :
    Runs .nc C (fun a => (p a).length) :=
  h.choose_spec.length

theorem src_in (h : Exec m C f p dom s s') :
    ∀ᶠ a in C.l, (s a).In (f a) (dom a) :=
  h.choose_spec.valid.mono fun _ => Valid.start_in

theorem dst_in (h : Exec m C f p dom s s') :
    ∀ᶠ a in C.l, (s' a).In (f a) (dom a) :=
  h.choose_spec.valid.mono fun _ => Valid.stop_in

theorem src_runs (h : Exec m C f p dom s s') : RunsState m C s := by
  obtain ⟨t, ht⟩ := h
  exact (ht.state (Ext.refl C) (Runs.const 0)
    (Eventually.of_forall fun _ => Nat.zero_le _)).congr (ht.valid.mono fun _ => Valid.start)

theorem dst_runs (h : Exec m C f p dom s s') : RunsState m C s' := by
  obtain ⟨t, ht⟩ := h
  exact (ht.state (Ext.refl C) ht.length
    (Eventually.of_forall fun _ => le_rfl)).congr (ht.valid.mono fun _ => Valid.stop)

/-- Use the canonical tape through a point. -/
theorem run (h : Exec m C f p dom s s') {z : α → Pairs d ℂ}
    (hz : ∀ᶠ a in C.l, z a ∈ dom a) :
    Cert m C f p dom s s' (fun a => run (f a) (p a) (s a) (z a)) := by
  obtain ⟨t, ht⟩ := h
  exact ht.agree ((ht.valid.and hz).mono fun _ h => h.1.agree_run h.2)

@[nc_forward] theorem lift (h : Exec m C f p dom s s') (e : Ext C D k) :
    Exec m D (fun b => f (k b)) (fun b => p (k b)) (fun b => dom (k b))
      (fun b => s (k b)) (fun b => s' (k b)) :=
  (h.choose_spec.lift e).exec

theorem on (h : Exec m C f p dom s s') (v : Set α) :
    Exec m (C.on v) f p dom s s' := h.lift (Ext.on C v)

theorem mode (h : Exec m C f p dom s s') (he : Below m m') :
    Exec m' C f p dom s s' :=
  (h.choose_spec.mode he).exec

@[nc_via] theorem up (h : Exec .nc C f p dom s s') :
    Exec m C f p dom s s' := h.mode (Below.nc _)

/-- Modify all data up to eventual agreement; may also shrink the domain. -/
theorem convert (h : Exec m C f p dom s s') {f' q dom' u v}
    (he : ∀ᶠ a in C.l, f a = f' a ∧ p a = q a ∧ dom' a ⊆ dom a ∧
      s a = u a ∧ s' a = v a) :
    Exec m C f' q dom' u v := by
  obtain ⟨t, ht⟩ := h
  refine (ht.revalidate (he.mono fun _ h => congrArg _ h.2.1)
    ((ht.valid.and he).mono ?_)).exec
  rintro a ⟨ha, hf, hp, hd, hs, hs'⟩
  rw [← hf, ← hp, ← hs, ← hs']
  exact ha.mono hd

protected theorem mono (h : Exec m C f p dom s s') (hd : ∀ᶠ a in C.l, dom' a ⊆ dom a) :
    Exec m C f p dom' s s' :=
  h.convert (hd.mono fun _ h => ⟨rfl, rfl, h, rfl, rfl⟩)

/-- Modify plan and endpoints. -/
theorem congr (h : Exec m C f p dom s s') {u v}
    (he : ∀ᶠ a in C.l, p a = q a ∧ s a = u a ∧ s' a = v a) :
    Exec m C f q dom u v :=
  h.convert (he.mono fun _ h => ⟨rfl, h.1, subset_rfl, h.2⟩)

theorem plan (h : Exec m C f p dom s s') (he : p =ᶠ[C.l] q) :
    Exec m C f q dom s s' := h.congr (he.mono fun _ h => ⟨h, rfl, rfl⟩)

theorem src (h : Exec m C f p dom s s') (he : s =ᶠ[C.l] u) :
    Exec m C f p dom u s' := h.congr (he.mono fun _ h => ⟨rfl, h, rfl⟩)

theorem dst (h : Exec m C f p dom s s') (he : s' =ᶠ[C.l] u) :
    Exec m C f p dom s u := h.congr (he.mono fun _ h => ⟨rfl, rfl, h⟩)

theorem frame (h : Exec m C f p dom s s')
    {x} (hx : RunsLift m C x)
    (hm : ∀ᶠ a in C.l, Set.MapsTo (x a).f (dom' a) (dom a)) :
    Exec m C f p dom'
      (fun a => (s a).frame (x a)) (fun a => (s' a).frame (x a)) :=
  (h.choose_spec.frame hx hm).exec

/-- The common case: start from pose `1`. -/
theorem frame_one {a b : α → ℕ} {y : α → Lift d ℂ}
    (h : Exec m C f p dom (fun i => ⟨a i, 1⟩) (fun i => ⟨b i, y i⟩))
    {x} (hx : RunsLift m C x)
    (hm : ∀ᶠ i in C.l, Set.MapsTo (x i).f (dom' i) (dom i)) :
    Exec m C f p dom' (fun i => ⟨a i, x i⟩) (fun i => ⟨b i, y i * x i⟩) := by
  simpa only [State.frame, one_mul] using h.frame hx hm

theorem rev (h : Exec m C f p dom s s') :
    Exec m C f (fun a => undo (p a)) dom s' s :=
  h.choose_spec.rev.exec

theorem append (h : Exec m C f p dom s u) (h' : Exec m C f q dom u s') :
    Exec m C f (fun a => p a ++ q a) dom s s' :=
  (h.choose_spec.append h'.choose_spec).exec

theorem idle {n} (hn : Runs .nc C n) (hs : RunsState m C s)
    (ok : ∀ᶠ a in C.l, (s a).In (f a) (dom a)) :
    Exec m C f (fun a => List.replicate (n a) .skip) dom s s :=
  ⟨_, ok.mono (fun _ h => Valid.idle h _),
    by simpa only [List.length_replicate],
    fun e _ _ _ => hs.lift e, fun _ _ _ _ => Runs.const 0⟩

theorem nil (hs : RunsState m C s) (ok : ∀ᶠ a in C.l, (s a).In (f a) (dom a)) :
    Exec m C f (fun _ => []) dom s s :=
  idle (Runs.const 0) hs ok

theorem pad (h : Exec m C f p dom s s') {n} (hn : Runs .nc C n)
    (le : ∀ᶠ a in C.l, (p a).length ≤ n a) :
    Exec m C f (fun a => fit (n a) .skip (p a)) dom s s' :=
  (h.append (idle (hn.sub h.length) h.dst_runs h.dst_in)).plan
    (le.mono fun _ h => (fit_of_le h).symm)

theorem single {o : α → Token d} (hs : RunsState m C s) (hs' : RunsState m C s')
    {w} (hw : Runs m C w)
    (ok : ∀ᶠ a in C.l, (s a).mem.size ≤ (f a).width ∧
      Step (f a) (o a) (dom a) (s a) (s' a) (w a)) :
    Exec m C f (fun a => [o a]) dom s s' :=
  ⟨_, ok.mono (fun _ h => Valid.single h.2 h.1), Runs.const 1,
    fun e _ hi _ => RunsState.ite (hi.eq (Runs.const 0)).up (hs.lift e) (hs'.lift e),
    fun e _ _ _ => hw.lift e⟩

theorem cases_mode (hr : Runs m C r)
    (hl : Runs .nc C (fun a => (p a).length))
    (ht : Exec m (C.on {a | r a}) f p dom s s')
    (hf : Exec m (C.on {a | ¬ r a}) f p dom s s') :
    Exec m C f p dom s s' := by
  classical
  obtain ⟨t, ht⟩ := ht
  obtain ⟨u, hu⟩ := hf
  exact ⟨fun a => if r a then t a else u a, Cert.cases_mode hr hl
    (ht.tape (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hu.tape (C.mem_on.mono fun _ h => (ite_eq_right h).symm))⟩

theorem cases (hr : Runs .nc C r)
    (ht : Exec m (C.on {a | r a}) f p dom s s')
    (hf : Exec m (C.on {a | ¬ r a}) f p dom s s') :
    Exec m C f p dom s s' :=
  cases_mode hr.up (hr.cases ht.length hf.length) ht hf

theorem ite_on [DecidablePred r] (hr : Runs .nc C r)
    (ht : Exec m (C.on {a | r a}) f p dom s s')
    (hf : Exec m (C.on {a | ¬ r a}) f q dom s s') :
    Exec m C f (fun a => if r a then p a else q a) dom s s' :=
  cases hr (ht.plan (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hf.plan (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

theorem of_false (h : ∀ᶠ _ in C.l, False) :
    Exec m C f p dom s s' :=
  ⟨fun _ => default, Cert.of_false h⟩

theorem of_subtype {v : Set α} (hv : ∀ᶠ a in C.l, a ∈ v)
    (h : Exec m (C.pull (Subtype.val : v → α))
      (fun a => f a.val) (fun a => p a.val) (fun a => dom a.val)
      (fun a => s a.val) (fun a => s' a.val)) :
    Exec m C f p dom s s' := by
  classical
  obtain ⟨t, ht⟩ := h
  exact ⟨fun a => if ha : a ∈ v then t ⟨a, ha⟩ else default,
    Cert.of_subtype hv (ht.tape (Eventually.of_forall fun a => by simp only [dite_eq_left a.property]))⟩

theorem of_subtype_on {v : Set α}
    (h : Exec m (C.pull (Subtype.val : v → α))
      (fun a => f a.val) (fun a => p a.val) (fun a => dom a.val)
      (fun a => s a.val) (fun a => s' a.val)) :
    Exec m (C.on v) f p dom s s' :=
  of_subtype C.mem_on
    (h.lift (Ext.of_pull ((Ext.on C v).trans (Ext.pull _ Subtype.val))))

theorem cover {ι : Type*} [Finite ι] {P : ι → α → Prop} (hp : ∀ i, Runs .nc C (P i))
    (hall : ∀ᶠ a in C.l, ∃ i, P i a)
    (h : ∀ i, Exec m (C.on {a | P i a}) f p dom s s') :
    Exec m C f p dom s s' := by
  classical
  let := Fintype.ofFinite ι
  have aux (v : Finset ι) :
      Exec m (C.on {a | ∃ i ∈ v, P i a}) f p dom s s' := by
    induction v using Finset.induction_on with
    | empty =>
      exact of_false (C.mem_on.mono fun _ ⟨_, h, _⟩ => Finset.notMem_empty _ h)
    | insert i v _ ih =>
      apply cases ((hp i).on _)
      · exact (h i).lift (((Ext.on C _).trans (Ext.on _ _)).of_on (Ctx.mem_on _))
      refine ih.lift (((Ext.on C _).trans (Ext.on _ _)).of_on ?_)
      exact (Ctx.eventually_on _).mpr (C.mem_on.mono
        fun a h => ((Finset.exists_mem_insert i v (fun j => P j a)).mp h).resolve_left)
  exact (aux Finset.univ).lift ((Ext.refl C).of_on
    (hall.mono fun _ ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩))

theorem finite_cases {ι : Type*} [Finite ι] [Encode ι] {z : α → ι} (hz : Runs .nc C z)
    (h : ∀ i, Exec m (C.on {a | z a = i}) f p dom s s') :
    Exec m C f p dom s s' :=
  cover (fun i => hz.eq (Runs.const i)) (Eventually.of_forall fun _ => ⟨_, rfl⟩) h

theorem gate {g : α → Rev.Gate}
    (hs : RunsState m C s) (hg : Runs m C g)
    (poly : C.Poly (fun a => (f a).width))
    (ok : ∀ᶠ a in C.l, (s a).In (f a) (dom a) ∧ (g a).Fits (f a).width) :
    Exec m C f (fun a => [.gate (g a)]) dom s
      (fun a => ⟨(g a).act (s a).mem, (s a).pose⟩) :=
  single hs
    ⟨Rev.Gate.runs_act hg hs.mem
      (poly.mono (ok.mono fun _ h => Nat.le_of_lt h.2.1)), hs.pose⟩
    (Runs.const 0)
    (ok.mono fun _ h => ⟨h.1.1, h.2,
      fun z hz => ⟨h.1.2 z hz, h.1.2 z hz, trivial⟩,
      rfl, one_mul _, fun _ => rfl⟩)

end Exec

@[nc] theorem index_undo (h : Index m C p) :
    Index m C (fun a => undo (p a)) := by
  unfold undo
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

/-!
## Macro loops

Given specified boundary states, it suffices to discharge the step
obligation uniformly in an additional loop index. Execution is
existential over a tape; take care choosing a single family of tapes
from the generic indexed context before flattening.

Each step must have a common length within a loop; consider padding
(`Exec.pad`). This makes flattening simple, and is essential for
indexing very long loops.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

variable {α : Type} {C : Ctx α} {m : NC.Mode} {d : ℕ}
variable {f : α → Format} {dom : α → Set (Pairs d ℂ)}
variable {n k : α → ℕ} {g : α → ℕ → Plan d}

/-- The public indexing side. -/
theorem index_sweep (hn : Runs .nc C n) (hk : Runs .nc C k)
    (step : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      (∀ᶠ b in D.l, (g (p b) (i b)).length = k (p b)) ∧
      Index m D (fun b => g (p b) (i b))) :
    Index m C (fun a => sweep (n a) (g a)) := by
  have len := (step (Ext.over hn.small) (Runs.index hn.small)
    (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id))).1
  exact (Index.range (m := .nc) hn).flatMap hk
    ((C.eventually_over.mp len).mono fun _ h => blocks_sweep h)
    fun e _ hi hb => (step e hi (Eventually.of_forall fun _ => List.mem_range.mp (hb _))).2

/-- With a specific tape. -/
theorem Cert.sweep (hn : Runs .nc C n) (hk : Runs .nc C k)
    (s : α → ℕ → State d)
    (last : RunsState m C (fun a => s a (n a)))
    (ok : ∀ᶠ a in C.l, (s a (n a)).In (f a) (dom a))
    (t : α → ℕ → Tape d)
    (step : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      (∀ᶠ b in D.l, (g (p b) (i b)).length = k (p b)) ∧
      Cert m D (fun b => f (p b)) (fun b => g (p b) (i b)) (fun b => dom (p b))
        (fun b => s (p b) (i b)) (fun b => s (p b) (i b + 1)) (fun b => t (p b) (i b))) :
    Cert m C f (fun a => sweep (n a) (g a)) dom
      (fun a => s a 0) (fun a => s a (n a))
      (fun a => .sweep (n a) (k a) (t a) (s a (n a))) := by
  obtain ⟨len, ct⟩ := step (Ext.over hn.small) (Runs.index hn.small)
    (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id))
  have len : ∀ᶠ a in C.l, ∀ i < n a, (g a i).length = k a := C.eventually_over.mp len
  refine ⟨?_, (hn.mul hk).congr (len.mono fun _ h => (length_sweep h).symm), ?_, ?_⟩
  · filter_upwards [len, ok, C.eventually_over.mp ct.valid] with a h₁ h₂ h₃
    exact Valid.sweep (s a) h₁ h₂ h₃
  · intro β D p e i hi _
    have hk := hk.lift e
    dsimp only [Tape.sweep, chain]
    refine RunsState.ite_on (hi.lt ((hn.lift e).mul hk)).up ?_ ((last.lift e).on _)
    let v := {b | i b < n (p b) * k (p b)}
    have hv : ∀ᶠ b in (D.on v).l, i b < n (p b) * k (p b) := D.mem_on
    obtain ⟨hl, hc⟩ := step (e.trans (Ext.on D v)) ((hi.div hk).on _)
      (hv.mono fun _ h => (chain.range h).1)
    exact hc.state (Ext.refl _) ((hi.mod hk).on _)
      ((hl.and hv).mono fun _ h => (chain.range h.2).2.le.trans_eq h.1.symm)
  · intro β D p e i hi hb
    have hk := hk.lift e
    have hr : ∀ᶠ b in D.l, i b < n (p b) * k (p b) :=
      (hb.and (e.tendsto.eventually len)).mono fun _ h => h.1.trans_eq (length_sweep h.2)
    obtain ⟨hl, hc⟩ := step e (hi.div hk) (hr.mono fun _ h => (chain.range h).1)
    exact hc.wit (Ext.refl D) (hi.mod hk)
      ((hl.and hr).mono fun _ h => (chain.range h.2).2.trans_eq h.1.symm)

/-- Execute a loop, specifying correctness and predictability of
the last boundary even if the loop can be empty. -/
theorem Exec.sweep (hn : Runs .nc C n) (hk : Runs .nc C k)
    (s : α → ℕ → State d)
    (last : RunsState m C (fun a => s a (n a)))
    (ok : ∀ᶠ a in C.l, (s a (n a)).In (f a) (dom a))
    (step : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      (∀ᶠ b in D.l, (g (p b) (i b)).length = k (p b)) ∧
      Exec m D (fun b => f (p b)) (fun b => g (p b) (i b)) (fun b => dom (p b))
        (fun b => s (p b) (i b)) (fun b => s (p b) (i b + 1))) :
    Exec m C f (fun a => Macro.sweep (n a) (g a)) dom
      (fun a => s a 0) (fun a => s a (n a)) := by
  obtain ⟨hl, t, ht⟩ := step (Ext.over hn.small) (Runs.index hn.small)
    (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id))
  refine (Cert.sweep hn hk s last ok (fun a i => t (a, i)) ?_).exec
  intro β D p e i hi hb
  exact ⟨(e.of_over hi hb).tendsto.eventually hl, ht.lift (e.of_over hi hb)⟩

/-- Nonempty loops need no separate terminal condition. -/
theorem Exec.sweep_pos (hn : Runs .nc C n) (hk : Runs .nc C k)
    (s : α → ℕ → State d)
    (pos : ∀ᶠ a in C.l, 0 < n a)
    (step : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      (∀ᶠ b in D.l, (g (p b) (i b)).length = k (p b)) ∧
      Exec m D (fun b => f (p b)) (fun b => g (p b) (i b)) (fun b => dom (p b))
        (fun b => s (p b) (i b)) (fun b => s (p b) (i b + 1))) :
    Exec m C f (fun a => Macro.sweep (n a) (g a)) dom
      (fun a => s a 0) (fun a => s a (n a)) := by
  have h := (step (Ext.refl C) (hn.sub (Runs.const 1))
    (pos.mono fun _ h => Nat.sub_lt h (by decide))).2
  have h := h.dst (u := fun a => s a (n a))
    (pos.mono fun _ h => congrArg _ (Nat.sub_add_cancel h))
  exact Exec.sweep hn hk s h.dst_runs h.dst_in step

/-- Can specify correctness and predictability of the first boundary instead. -/
theorem Exec.sweep_start (hn : Runs .nc C n) (hk : Runs .nc C k)
    (s : α → ℕ → State d)
    (first : RunsState m C (fun a => s a 0))
    (ok : ∀ᶠ a in C.l, (s a 0).In (f a) (dom a))
    (step : ∀ {β : Type} {D : Ctx β} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ b in D.l, i b < n (p b)) →
      (∀ᶠ b in D.l, (g (p b) (i b)).length = k (p b)) ∧
      Exec m D (fun b => f (p b)) (fun b => g (p b) (i b)) (fun b => dom (p b))
        (fun b => s (p b) (i b)) (fun b => s (p b) (i b + 1))) :
    Exec m C f (fun a => Macro.sweep (n a) (g a)) dom
      (fun a => s a 0) (fun a => s a (n a)) := by
  apply Exec.cases ((Runs.const 0).lt hn)
  · exact Exec.sweep_pos (hn.on _) (hk.on _) s C.mem_on
      (fun e => step ((Ext.on C _).trans e))
  refine (Exec.nil (first.on _) (ok.filter_mono inf_le_left)).congr ?_
  refine C.mem_on.mono fun a h => ?_
  rw [Nat.eq_zero_of_not_pos h]
  exact ⟨rfl, rfl, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro
