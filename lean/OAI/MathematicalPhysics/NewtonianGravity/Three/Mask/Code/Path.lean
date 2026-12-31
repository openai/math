module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Emulation

/-!
# Pulse paths and memory layouts

## Paths of pulses

Helpers for scripting the mask compiler: compose paths of pulses equipped
with *random access* to their snapshots. We track the `Stage` correctness
conditions at this finer granularity (used down to the level of a Barrington
word, while proving `EmulationTheorem`).

Then (second part below): Parent memory layout.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC Filter

variable {K d : ℕ} {A ι : Type}

/-- Scenario input to the leg: entry state and role. -/
abbrev Input := State × ℕ

/-- Snapshot as a function of scenario. -/
abbrev View := Input → ℕ

/-- Parameters of correctness conditions (`Stage.OK`). Also tracks
bit width `w` for slot allocation. -/
structure World (K : ℕ) (A : Type) where
  child : Mealy K A
  /-- parent segment width -/
  m : ℕ
  /-- slot width -/
  w : ℕ
  /-- number of roles -/
  q : ℕ
  cross : ℕ → Bool
  out : State → A
  /-- privacy threshold -/
  T : ℕ
  /-- locality cost -/
  cost : ℕ

namespace World
variable (W : World K A)

def Valid (x : Input) : Prop := W.child.Valid x.1 ∧ x.2 < W.q

/-- Authorized emission. -/
def call (blank : A) (x : Input) : A :=
  if W.cross x.2 then W.out x.1 else blank

/-- Role population. -/
abbrev Pop (b : Bool) := {a // a < W.q ∧ W.cross a = b}

def Same (f g : View) : Prop :=
  ∀ ⦃x⦄, W.Valid x → f x = g x

theorem Same.refl (f) : W.Same f f := fun _ _ => rfl

variable {W} {f g h : View}

theorem Same.trans (h₁ : W.Same f g) (h₂ : W.Same g h) : W.Same f h :=
  fun _ hx => (h₁ hx).trans (h₂ hx)

theorem Same.symm (h : W.Same f g) : W.Same g f :=
  fun _ hx => (h hx).symm

variable (W)

/-- Relation compatible with the privacy threshold; equality of
locals by permutation of the population, as in `Stage.Counts`. -/
def Secret (rel : Input → Input → Prop) : Prop :=
  ∀ b x y, W.child.Valid x → W.child.Valid y → (b = true → W.out x = W.out y) →
    ∃ σ : Equiv.Perm (W.Pop b), ∀ a, rel (x, a.val) (y, (σ a).val)

/-- Condition for support inclusion at fixed role and pointer. -/
def Supported (a p : ℕ) (s : Finset (Fin K)) (rel : Input → Input → Prop) : Prop :=
  ∀ ⦃x y : ℕ⦄, x.size ≤ W.child.cap → y.size ≤ W.child.cap →
    Agrees W.child.width s x y → rel ((p, x), a) ((p, y), a)

/-- Cost bound for support, as in `Stage.Locality`. -/
def Local (rel : Input → Input → Prop) : Prop :=
  ∀ a, a < W.q → ∀ p, p < W.child.len →
    ∃ s : Finset (Fin K), s.card ≤ W.cost ∧ W.Supported a p s rel

structure Safe (f : View) : Prop where
  size : ∀ ⦃x⦄, W.Valid x → (f x).size ≤ K * W.m
  secret : ∀ s : Finset (Fin K), s.card ≤ W.T → W.Secret fun x y => Agrees W.m s (f x) (f y)
  locality : ∀ j : Fin K, W.Local fun x y => Agrees W.m {j} (f x) (f y)

variable {W} {r r' : Input → Input → Prop}

theorem Secret.mono (h : W.Secret r)
    (hr : ∀ x y, W.Valid x → W.Valid y → r x y → r' x y) :
    W.Secret r' := by
  intro b x y hx hy he
  obtain ⟨σ, hσ⟩ := h b x y hx hy he
  exact ⟨σ, fun a => hr _ _ ⟨hx, a.property.1⟩ ⟨hy, (σ a).property.1⟩ (hσ a)⟩

theorem Local.mono (h : W.Local r)
    (hr : ∀ x y, W.Valid x → W.Valid y → x.2 = y.2 → x.1.1 = y.1.1 → r x y → r' x y) :
    W.Local r' := by
  intro a ha p hp
  obtain ⟨s, hcard, hs⟩ := h a ha p hp
  exact ⟨s, hcard, fun _ _ hx hy he =>
    hr _ _ ⟨⟨hp, hx⟩, ha⟩ ⟨⟨hp, hy⟩, ha⟩ rfl rfl (hs hx hy he)⟩

theorem Safe.congr (h : W.Safe f) (he : W.Same f g) : W.Safe g where
  size _ hx := he hx ▸ h.size hx
  secret s hs := (h.secret s hs).mono fun _ _ hx hy r => he hx ▸ he hy ▸ r
  locality j := (h.locality j).mono fun _ _ hx hy _ _ r => he hx ▸ he hy ▸ r

end World

structure Path (d : ℕ) (A : Type) where
  len : ℕ
  pulse : ℕ → Pulse d A
  snap : ℕ → View

namespace Path

structure Step (W : World K A) (p : Pulse d A) (f g : View) (e : Input → A) : Prop where
  ok : p.OK (K * W.m)
  next : W.Same (fun x => p.fwd (f x)) g
  cmd : ∀ ⦃x⦄, W.Valid x → p.cmd (f x) = e x

structure Tracks (t : Path d A) (W : World K A) (f g : View) (e : ℕ → Input → A) : Prop where
  safe : ∀ i, i ≤ t.len → W.Safe (t.snap i)
  step : ∀ i, i < t.len → Step W (t.pulse i) (t.snap i) (t.snap (i + 1)) (e i)
  start : W.Same (t.snap 0) f
  stop : W.Same (t.snap t.len) g

/-- Validates for silent emissions. -/
def Silent (t : Path d A) (W : World K A) (blank : A) (f g : View) : Prop :=
  t.Tracks W f g fun _ _ => blank

variable {t u : Path d A} {W : World K A} {f g h : View} {e e₁ e₂ : ℕ → Input → A} {blank : A}

theorem Step.end_eq {p : Pulse d A} {e} (h₁ : Step W p f g e)
    (he : W.Same g h) : Step W p f h e :=
  ⟨h₁.ok, h₁.next.trans he, h₁.cmd⟩

theorem Tracks.safe_start (h : t.Tracks W f g e) : W.Safe f :=
  (h.safe 0 (Nat.zero_le _)).congr h.start

theorem Tracks.safe_stop (h : t.Tracks W f g e) : W.Safe g :=
  (h.safe t.len le_rfl).congr h.stop

theorem Tracks.congr (ht : t.Tracks W f g e)
    {f' g'} (hf : W.Same f f') (hg : W.Same g g') :
    t.Tracks W f' g' e :=
  ⟨ht.safe, ht.step, ht.start.trans hf, ht.stop.trans hg⟩

theorem Silent.congr (ht : t.Silent W blank f g)
    {f' g'} (hf : W.Same f f') (hg : W.Same g g') :
    t.Silent W blank f' g' :=
  Tracks.congr ht hf hg

def one (p : Pulse d A) (f g : View) : Path d A where
  len := 1
  pulse _ := p
  snap i := if i = 0 then f else g

theorem tracks_one {p : Pulse d A}
    (hf : W.Safe f) (hg : W.Safe g) (hs : Step W p f g (e 0)) :
    (one p f g).Tracks W f g e where
  safe i _ := by cases i <;> assumption
  step i hi := by obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi); exact hs
  start := .refl ..
  stop := .refl ..

theorem silent_one {p : Pulse d A}
    (hf : W.Safe f) (hg : W.Safe g) (hs : Step W p f g fun _ => blank) :
    (one p f g).Silent W blank f g :=
  tracks_one hf hg hs

/-- Append paths, using the second path exactly at the joint. -/
def append (t u : Path d A) : Path d A where
  len := t.len + u.len
  pulse i := if i < t.len then t.pulse i else u.pulse (i - t.len)
  snap i := if i < t.len then t.snap i else u.snap (i - t.len)

theorem Tracks.append (ht : t.Tracks W f g e₁) (hu : u.Tracks W g h e₂)
    (he₁ : ∀ i, i < t.len → e i = e₁ i)
    (he₂ : ∀ i, i < u.len → e (t.len + i) = e₂ i) :
    (t.append u).Tracks W f h e := by
  have left (i) (hi : i ≤ t.len) : W.Same (t.snap i) ((t.append u).snap i) := by
    dsimp only [Path.append]; split
    · exact .refl ..
    · have : i = t.len := hi.antisymm (le_of_not_gt ‹_›)
      rw [this, Nat.sub_self]
      exact ht.stop.trans hu.start.symm
  constructor
  · intro i hi
    dsimp only [Path.append] at hi ⊢
    split
    · exact ht.safe i (Nat.le_of_lt ‹_›)
    · exact hu.safe _ (Nat.sub_le_iff_le_add'.mpr hi)
  · intro i hi
    rcases lt_or_ge i t.len with hi' | hi'
    · rw [he₁ i hi']
      refine Step.end_eq ?_ (left _ hi')
      dsimp only [Path.append]
      rw [ite_eq_left hi', ite_eq_left hi']
      exact ht.step i hi'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      have hj : j < u.len := Nat.lt_of_add_lt_add_left hi
      dsimp only [Path.append]
      rw [ite_eq_right hi'.not_gt, ite_eq_right hi'.not_gt, ite_eq_right (Nat.le_succ_of_le hi').not_gt,
        he₂ j hj, Nat.add_sub_cancel_left, add_assoc, Nat.add_sub_cancel_left]
      exact hu.step j hj
  · exact (left _ (Nat.zero_le _)).symm.trans ht.start
  · dsimp only [Path.append]
    rw [ite_eq_right (Nat.le_add_right ..).not_gt, Nat.add_sub_cancel_left]
    exact hu.stop

theorem Silent.append (ht : t.Silent W blank f g) (hu : u.Silent W blank g h) :
    (t.append u).Silent W blank f h :=
  Tracks.append ht hu (fun _ _ => rfl) (fun _ _ => rfl)

/-- Invert a pulse but ignore emissions. -/
def inverse (blank : A) (p : Pulse d A) : Pulse d A where
  addr := p.addr
  gate := p.gate.symm
  emit _ := blank

theorem Step.inverse {p : Pulse d A} {e}
    (h : Step W p f g e) (blank : A) :
    Step W (Path.inverse blank p) g f fun _ => blank where
  ok := ⟨h.ok.inj, h.ok.lt⟩
  next _ hx := by dsimp only; rw [← h.next hx]; exact h.ok.bwd_fwd _
  cmd _ _ := rfl

def back (blank : A) (t : Path d A) : Path d A where
  len := t.len
  pulse i := inverse blank (t.pulse (t.len - (i + 1)))
  snap i := t.snap (t.len - i)

theorem Silent.back (ht : t.Silent W blank f g) : (t.back blank).Silent W blank g f := by
  constructor
  · exact fun _ _ => ht.safe _ (Nat.sub_le ..)
  · intro i hi
    dsimp only [Path.back] at hi ⊢
    rw [show t.len - i = t.len - (i + 1) + 1 by omega]
    exact (ht.step _ (Nat.sub_lt (Nat.zero_lt_of_lt hi) (Nat.succ_pos i))).inverse _
  · exact ht.stop
  · dsimp only [Path.back]; rw [Nat.sub_self]; exact ht.start

/-- Repeat `n` times, each block of the same length. -/
def loop (n : ℕ) (t : ℕ → Path d A) : Path d A :=
  let k := (t 0).len
  { len := n * k
    pulse i := (t (i / k)).pulse (i % k)
    snap i := if i < n * k then (t (i / k)).snap (i % k) else (t (n - 1)).snap k }

theorem silent_loop {n : ℕ} (t : ℕ → Path d A) (v : ℕ → View)
    (hn : 0 < n) (hk : 0 < (t 0).len)
    (he : ∀ i, i < n → (t i).len = (t 0).len)
    (ht : ∀ i, i < n → (t i).Silent W blank (v i) (v (i + 1))) :
    (loop n t).Silent W blank (v 0) (v n) := by
  set k := (t 0).len
  have stopAt (q : ℕ) (hq : q < n) : W.Same ((t q).snap k) (v (q + 1)) := by
    rw [← he q hq]; exact (ht q hq).stop
  have last : n - 1 < n := Nat.pred_lt hn.ne'
  have stop : W.Same ((loop n t).snap (n * k)) (v n) := by
    have h := stopAt _ last
    rw [Nat.sub_add_cancel hn] at h
    dsimp only [loop]; rw [ite_eq_right (lt_irrefl _)]
    exact h
  have loc {i} (hi : i < n * k) :
      (loop n t).snap i = (t (i / k)).snap (i % k) := ite_eq_left hi
  have start (q : ℕ) (hq : q ≤ n) : W.Same ((loop n t).snap (q * k)) (v q) := by
    rcases lt_or_eq_of_le hq with hq | rfl
    · rw [loc (Nat.mul_lt_mul_of_pos_right hq hk), Nat.mul_div_cancel _ hk,
        Nat.mul_mod_left]
      exact (ht q hq).start
    · exact stop
  have divlt {i} (hi : i < n * k) := (Nat.div_lt_iff_lt_mul hk).mpr hi
  constructor
  · intro i _
    dsimp only [loop]
    split
    · rename_i hi
      apply (ht _ (divlt hi)).safe
      rw [he _ (divlt hi)]
      exact (Nat.mod_lt _ hk).le
    · exact (ht _ last).safe _ (he _ last).ge
  · intro i hi
    rw [loc hi]
    have hr := Nat.mod_lt i hk
    have hr' : i % k < (t (i / k)).len := by rw [he _ (divlt hi)]; exact hr
    refine ((ht _ (divlt hi)).step _ hr').end_eq ?_
    have dec : i + 1 = (i % k + 1) + k * (i / k) := by
      rw [add_right_comm, Nat.mod_add_div]
    rcases lt_or_eq_of_le (show i % k + 1 ≤ k from hr) with h | h
    · have div : (i + 1) / k = i / k := by
        rw [dec, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt h, zero_add]
      have hi' := (Nat.div_lt_iff_lt_mul hk).mp (div.trans_lt (divlt hi))
      have mod : (i + 1) % k = i % k + 1 := by rw [dec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
      rw [loc hi', div, mod]
      exact .refl ..
    · rw [dec, h, add_comm, ← Nat.mul_succ, mul_comm]
      exact (stopAt _ (divlt hi)).trans (start _ (divlt hi)).symm
  · have hs := start 0 (Nat.zero_le _); rwa [Nat.zero_mul] at hs
  · exact stop

/-! ### Making a complete stage -/

def stage (t : Path d A) (i : ℕ) : Stage d A where
  prog := ⟨(List.range t.len).map t.pulse⟩
  hit := i
  snap x a j := t.snap j (x, a)

structure Correct (S : Stage d A) (W : World K A) (blank : A) (f g : View)
    : Prop extends S.OK W.child W.m W.q blank W.cross W.out W.T W.cost where
  started : W.Same (fun x => S.start x.1 x.2) f
  stopped : W.Same (fun x => S.stop x.1 x.2) g

theorem Tracks.correct {i} (hi : i < t.len)
    (ht : t.Tracks W f g fun j => if j = i then W.call blank else fun _ => blank) :
    Correct (t.stage i) W blank f g := by
  have len : (t.stage i).len = t.len := by
    simp only [Stage.len, stage, Program.len, List.length_map, List.length_range]
  have pulse (j : ℕ) (hj : j < (t.stage i).len) :
      (t.stage i).prog.pulse blank j = t.pulse j := by
    rw [Program.pulse_eq blank hj]
    simp only [stage, List.getElem_map, List.getElem_range]
  exact
    { started := ht.start
      stopped := by simp only [Stage.stop, len]; exact ht.stop
      ok := {
        pos := (Nat.zero_lt_of_lt hi).trans_le len.ge
        all := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          exact (ht.step _ (List.mem_range.mp hj)).ok }
      hit_lt := by rw [len]; exact hi
      size := fun _ hx _ ha _ hj => (ht.safe _ (hj.trans len.le)).size ⟨hx, ha⟩
      next := by
        intro x hx a ha j hj
        rw [pulse j hj]
        exact (ht.step _ (hj.trans_le len.le)).next ⟨hx, ha⟩
      cmd := by
        intro x hx a ha j hj
        rw [pulse j hj]
        refine Eq.trans ((ht.step _ (hj.trans_le len.le)).cmd (x := (x, a)) ⟨hx, ha⟩) ?_
        by_cases he : j = i <;> simp only [he, ↓reduceIte, World.call, stage, and_true, and_false]
      counts := fun j hj s hs => (ht.safe j (hj.le.trans len.le)).secret s hs
      locality := fun j hj a ha p hp k => (ht.safe j (hj.le.trans len.le)).locality k a ha p hp }

def finish (t : Path d A) (p : Pulse d A) (u : Path d A) : Stage d A :=
  let v := t.snap t.len
  (t.append ((one p v v).append u)).stage t.len

theorem correct_finish {p : Pulse d A}
    (ht : t.Silent W blank f g)
    (hp : Step W p g g (W.call blank)) (hu : u.Silent W blank g h) :
    Correct (finish t p u) W blank f h := by
  let v := t.snap t.len
  have hv := ht.safe _ le_rfl
  have hs : Step W p v v (W.call blank) :=
    { ok := hp.ok
      next := fun _ hx => by dsimp only [v]; rw [ht.stop hx]; exact hp.next hx
      cmd := fun _ hx => by dsimp only [v]; rw [ht.stop hx]; exact hp.cmd hx }
  have hb : (one p v v).Tracks W g g (fun _ => W.call blank) :=
    (tracks_one hv hv hs).congr ht.stop ht.stop
  have hr : ((one p v v).append u).Tracks W g h
      (fun j => if j = 0 then W.call blank else fun _ => blank) := by
    apply hb.append hu
    · exact fun _ hj => ite_eq_left (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj))
    · exact fun _ _ => ite_eq_right (Nat.ne_zero_of_lt (Nat.add_pos_left Nat.zero_lt_one _))
  apply Tracks.correct
  · exact Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one _)
  apply Tracks.append ht hr
  · exact fun _ hj => ite_eq_right hj.ne
  · intro _ _; simp only [Nat.add_eq_left]

/-! ### Complexity specs -/

@[nc_pred]
structure Easy [Finite A] (C : Ctx ι) (t : ι → Path d A) : Prop where
  len : Runs .nc C (fun i => (t i).len)
  short : Polylog C.l C.n (fun i => (t i).len.size)
  pulse : Access C (fun i => (t i).pulse)
  snap : ∀ {ι' : Type} {D : Ctx ι'} {p}, Ext C D p →
    ∀ {j x}, Runs .nc D j → Runs .nc D x →
      Runs .nc D (fun i => (t (p i)).snap (j i) (x i))

end Path

/-- Silent path exists (with computational access). -/
def Reach [Finite A] (C : Ctx ι) (d : ℕ) (W : ι → World K A) (blank : A)
    (f g : ι → View) : Prop :=
  ∃ t : ι → Path d A, Path.Easy C t ∧
    ∀ᶠ i in C.l, (t i).Silent (W i) blank (f i) (g i)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

/-!
## Parent memory layout

Physical memory (in the parent digital machine) holds two buffers and
one scratch accumulator. Each segment contains fixed-width slots
in each buffer.

During secure XOR, each gate acts on the accumulator *and* one bit
of a slot, both in a single pulse: secrecy needn't apply to intermediate
suboperations of such a permutation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC

/-! ### Columns of one buffer -/

inductive Channel where
  | u | v | w
  deriving DecidableEq

def Channel.index : Channel → ℕ
  | u => 0
  | v => 1
  | w => 2

theorem Channel.index_lt (c : Channel) : c.index < 3 := by cases c <;> decide

theorem Channel.index_injective : Function.Injective Channel.index := by
  intro x y
  cases x <;> cases y <;> decide

instance : Fintype Channel :=
  Fintype.ofList [.u, .v, .w] (fun c => by cases c <;> decide)

instance : Encode Channel := ⟨Channel.index, Channel.index_injective⟩

/-- A channel and a choice of one of its two keys. -/
abbrev Key := Channel × Bool

inductive Col where
  | cmd
  | cipher
  | coin (c : Channel)
  | seed (k : Key)
  deriving DecidableEq

def Col.index : Col → ℕ
  | .cmd => 0
  | .cipher => 1
  | .coin c => 2 + c.index
  | .seed (c, b) => 5 + 2 * c.index + b.toNat

def Col.enum : List Col :=
  [.cmd, .cipher, .coin .u, .coin .v, .coin .w,
   .seed (.u, false), .seed (.u, true), .seed (.v, false),
   .seed (.v, true), .seed (.w, false), .seed (.w, true)]

theorem Col.get_index (c : Col) : enum[c.index]? = some c := by
  cases c with
  | cmd | cipher => rfl
  | coin c => cases c <;> rfl
  | seed k =>
    obtain ⟨c, b⟩ := k
    cases c <;> cases b <;> rfl

theorem Col.index_lt (c : Col) : c.index < 11 :=
  (List.getElem?_eq_some_iff.mp c.get_index).choose

theorem Col.index_injective : Function.Injective Col.index := by
  intro c c' h
  apply Option.some.inj
  rw [← get_index, ← get_index, h]

instance : Fintype Col := Fintype.ofList Col.enum fun c =>
  List.mem_iff_getElem?.mpr ⟨_, c.get_index⟩

instance : Encode Col := ⟨Col.index, Col.index_injective⟩

/-- Addressing one slot. -/
abbrev Slot (K : ℕ) := Fin K × Col

/-- One buffer's content. -/
abbrev Buf (K : ℕ) := Slot K → ℕ

/-- Two buffers. -/
abbrev Buffers (K : ℕ) := Bool → Buf K

variable {K ℓ : ℕ} {A ι : Type}

/-- Agreement on a segment set in a buffer. -/
def Match (s : Finset (Fin K)) (u v : Buf K) : Prop :=
  ∀ j ∈ s, ∀ col, u (j, col) = v (j, col)

theorem Match.at_slot {s : Finset (Fin K)} {u v : Buf K} (h : Match s u v)
    {j : Slot K} (hj : j.1 ∈ s) : u j = v j :=
  h _ hj _

/-- Put `u` on side `side`, and `v` on the other side. -/
def both (side : Bool) (u v : Buf K) : Buffers K :=
  fun b => if b = side then u else v

theorem both_self (b : Bool) (u v : Buf K) :
    both b u v b = u := ite_eq_left rfl

theorem both_other (b : Bool) (u v : Buf K) :
    both b u v (!b) = v := ite_eq_right (by cases b <;> decide)

theorem both_swap (b : Bool) (u v : Buf K) :
    both b u v = both (!b) v u := by
  funext i; cases b <;> cases i <;> rfl

/-! ### Physical packing -/

def fieldIdx (b : Bool) (c : Col) := 2 * c.index + b.toNat + 1

theorem fieldIdx_pos (b : Bool) (c : Col) : 1 ≤ fieldIdx b c := Nat.succ_pos _

theorem pair_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    b * i + j < a * b :=
  calc
    _ < b * (i + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
    _ ≤ b * a := Nat.mul_le_mul_left _ hi
    _ = _ := mul_comm ..

theorem pair_div {b j : ℕ} (i : ℕ) (hj : j < b) :
    (b * i + j) / b = i := by
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem pair_inj {b i j i' j' : ℕ} (hj : j < b) (hj' : j' < b)
    (h : b * i + j = b * i' + j') : i = i' ∧ j = j' := by
  obtain rfl : i = i' :=
    (pair_div i hj).symm.trans ((congrArg (· / b) h).trans (pair_div i' hj'))
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem fieldIdx_lt (b : Bool) (c : Col) : fieldIdx b c < 23 :=
  Nat.succ_lt_succ (pair_lt c.index_lt (Nat.lt_succ_of_le b.toNat_le))

theorem fieldIdx_inj {b b' : Bool} {c c' : Col} (h : fieldIdx b c = fieldIdx b' c') :
    b = b' ∧ c = c' := by
  have ⟨hc, hb⟩ := pair_inj (Nat.lt_succ_of_le b.toNat_le) (Nat.lt_succ_of_le b'.toNat_le)
    (Nat.succ.inj h)
  have f : Function.Injective Bool.toNat := by intro x y; cases x <;> cases y <;> decide
  exact ⟨f hb, Col.index_injective hc⟩

namespace World
variable (W : World K A)

/-- Address of a bit. Fields start at 1 (field 0 of segment 0 for scratch). -/
def addr (b : Bool) (j : Slot K) (i : ℕ) : ℕ :=
  W.m * j.1.val + (W.w * fieldIdx b j.2 + i)

structure Room (ℓ : ℕ) : Prop where
  seg : 0 < K
  width : ℓ + 1 ≤ W.w
  space : 23 * W.w ≤ W.m

theorem le_addr (b : Bool) (j : Slot K) (i : ℕ) :
    W.w ≤ W.addr b j i :=
  le_trans
    (Nat.le_mul_of_pos_right _ (fieldIdx_pos b j.2))
    ((Nat.le_add_right _ i).trans (Nat.le_add_left ..))

/-- Which source field contains this address? -/
def fieldBit (u : Buffers K) (n : ℕ) : Bool :=
  decide (∃ b j,
    let i := n - W.addr b j 0
    i < W.w ∧ n = W.addr b j i ∧ (u b j).testBit i = true)

/-- Scratch spliced into word, without allocating scratch if empty. -/
def pack (u : Buffers K) (scratch : ℕ) : ℕ :=
  bits (K * W.m) fun n =>
    if n < W.w then scratch.testBit n else W.fieldBit u n

/-- Pack along with the first `ℓ` scratch bits. -/
def store (u : Buffers K) (a : Bits ℓ) : ℕ :=
  W.pack u (Nat.ofBits a)

/-- At rest on one side. -/
def frame (side : Bool) (f : Buf K) : ℕ :=
  W.pack (both side f 0) 0

theorem store_zero (u : Buffers K) :
    W.store u (fun _ : Fin ℓ => false) = W.pack u 0 := by
  apply congrArg (W.pack u)
  apply Nat.eq_of_testBit_eq
  intro i; simp only [Nat.testBit_ofBits, dite_eq_ite, ite_self, Nat.zero_testBit]

theorem size_pack (u : Buffers K) (v : ℕ) : (W.pack u v).size ≤ K * W.m := size_bits ..

theorem same_fieldBit (n : ℕ) {u v : Buffers K}
    (h : ∀ b j i, i < W.w → n = W.addr b j i →
      (u b j).testBit i = (v b j).testBit i) :
    W.fieldBit u n = W.fieldBit v n := by
  rw [fieldBit, fieldBit, decide_eq_decide]
  exact exists_congr fun b => exists_congr fun j =>
    and_congr_right fun hi => and_congr_right fun he => by rw [h b j _ hi he]

namespace Room
variable {W} (H : W.Room ℓ)
include H

theorem scratch_lt (i : Fin ℓ) : i.val < K * W.m :=
  lt_of_lt_of_le i.isLt <| (Nat.le_succ _).trans <| H.width.trans <|
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 23)).trans <|
      H.space.trans (Nat.le_mul_of_pos_left _ H.seg)

theorem offset_lt (b : Bool) (c : Col) {i : ℕ} (hi : i < W.w) :
    W.w * fieldIdx b c + i < W.m :=
  (pair_lt (fieldIdx_lt b c) hi).trans_le H.space

theorem addr_lt (b : Bool) (j : Slot K) {i : ℕ} (hi : i < W.w) :
    W.addr b j i < K * W.m :=
  pair_lt j.1.isLt (H.offset_lt _ _ hi)

theorem addr_inj {b b' : Bool} {j j' : Slot K} {i i' : ℕ} (hi : i < W.w) (hi' : i' < W.w)
    (he : W.addr b j i = W.addr b' j' i') : b = b' ∧ j = j' ∧ i = i' := by
  have ⟨e₁, e⟩ := pair_inj (H.offset_lt _ _ hi) (H.offset_lt _ _ hi') he
  have ⟨e₂, ei⟩ := pair_inj hi hi' e
  have ⟨eb, ec⟩ := fieldIdx_inj e₂
  exact ⟨eb, Prod.ext (Fin.ext e₁) ec, ei⟩

theorem fieldBit_addr (u : Buffers K) (b : Bool) (j : Slot K) {i} (hi : i < W.w) :
    W.fieldBit u (W.addr b j i) = (u b j).testBit i := by
  rw [fieldBit, Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨b', j', hi', he, hv⟩
    obtain ⟨eb, ej, ei⟩ := H.addr_inj hi hi' he
    rw [eb, ej, ei]
    exact hv
  · intro hv
    have e : W.addr b j i - W.addr b j 0 = i := by
      rw [addr, addr, Nat.add_zero, ← add_assoc, Nat.add_sub_cancel_left]
    refine ⟨b, j, ?_⟩
    rw [e]
    exact ⟨hi, rfl, hv⟩

theorem get (u : Buffers K) (v : ℕ) (b : Bool) (j : Slot K) {i} (hi : i < W.w) :
    (W.pack u v).testBit (W.addr b j i) = (u b j).testBit i := by
  rw [pack, testBit_bits, ite_eq_left (H.addr_lt b j hi), ite_eq_right (W.le_addr ..).not_gt,
    H.fieldBit_addr _ _ _ hi]

theorem agrees {s : Finset (Fin K)} {u v : Buffers K} (he : ∀ b, Match s (u b) (v b))
    (z : ℕ) :
    Agrees W.m s (W.pack u z) (W.pack v z) := by
  intro n hn hs
  have q : W.fieldBit u n = W.fieldBit v n := by
    apply same_fieldBit
    rintro b j i hi rfl
    have e : Mask.seg hn = j.1 := Fin.ext (pair_div _ (H.offset_lt _ _ hi))
    rw [(he b).at_slot (e ▸ hs)]
  rw [pack, pack, testBit_bits, testBit_bits, q]

end Room

/-! ### Working around one bit -/

/-- Map of local addresses: data bit, then scratch. -/
def pins (ℓ : ℕ) (b : Bool) (j : Slot K) (i : ℕ) : Fin (ℓ + 1) → ℕ :=
  Fin.cons (W.addr b j i) Fin.val

theorem pins_zero (b : Bool) (j : Slot K) (i : ℕ) :
    W.pins ℓ b j i 0 = W.addr b j i := rfl

theorem pins_succ (b : Bool) (j : Slot K) (i : ℕ) (n : Fin ℓ) :
    W.pins ℓ b j i n.succ = n := Fin.cons_succ ..

/-- Gate around this bit. -/
def joint (blank : A) (b : Bool) (j : Slot K) (i : ℕ) (g : Equiv.Perm (Bits (ℓ + 1))) :
    Pulse (ℓ + 1) A where
  addr := W.pins ℓ b j i
  gate := g
  emit _ := blank

/-- Unchanged data apart from possibly the selected bit. -/
def Outside (b : Bool) (j : Slot K) (i : ℕ) (u v : Buffers K) : Prop :=
  ∀ b' j' i', (¬ (b = b' ∧ j = j' ∧ i = i')) →
    (u b' j').testBit i' = (v b' j').testBit i'

theorem Outside.refl (b : Bool) (j : Slot K) (i : ℕ) (u) : Outside b j i u u :=
  fun _ _ _ _ => rfl

theorem Outside.other {b : Bool} {j : Slot K} {i : ℕ} {u v : Buffers K}
    (he : Outside b j i u v) (a a' : Bits ℓ) {n : ℕ}
    (hn : ∀ k, W.pins ℓ b j i k ≠ n) :
    (W.store u a).testBit n = (W.store v a').testBit n := by
  have hl : ¬ n < ℓ := by
    intro h
    exact hn (Fin.succ ⟨n, h⟩) (W.pins_succ ..)
  have q : W.fieldBit u n = W.fieldBit v n := by
    apply same_fieldBit
    intro b' j' i' _ h
    apply he
    rintro ⟨rfl, rfl, rfl⟩
    exact hn 0 h.symm
  rw [store, store, pack, pack, testBit_bits, testBit_bits, q,
    Nat.testBit_ofBits, Nat.testBit_ofBits, dite_eq_right hl, dite_eq_right hl]

namespace Room
variable {W} (H : W.Room ℓ)
include H

theorem ok_joint (blank : A) (b : Bool) (j : Slot K) {i} (hi : i < W.w) (g) :
    (W.joint (ℓ := ℓ) blank b j i g).OK (K * W.m) := by
  have ht : ℓ ≤ W.addr b j i := (Nat.le_succ _).trans (H.width.trans (W.le_addr ..))
  constructor
  · intro n n'
    dsimp only [joint]
    cases n using Fin.cases <;> cases n' using Fin.cases <;>
      simp only [pins_zero, pins_succ] <;> intro e
    · exact e
    · rename_i n
      exact False.elim ((n.isLt.trans_le ht).ne e.symm)
    · rename_i n
      exact False.elim ((n.isLt.trans_le ht).ne e)
    · exact congrArg Fin.succ (Fin.ext e)
  · intro n
    dsimp only [joint]
    cases n using Fin.cases
    · exact H.addr_lt _ _ hi
    · rw [pins_succ]; exact H.scratch_lt _

theorem read_pins (b : Bool) (j : Slot K) {i} (hi : i < W.w)
    (u : Buffers K) (a : Bits ℓ) (n : Fin (ℓ + 1)) :
    (W.store u a).testBit (W.pins ℓ b j i n) =
      Fin.cons (α := fun _ => Bool) ((u b j).testBit i) a n := by
  cases n using Fin.cases with
  | zero => exact H.get _ _ _ _ hi
  | succ n =>
    have hw := n.isLt.trans_le ((Nat.le_succ _).trans H.width)
    rw [pins_succ, Fin.cons_succ, store, pack, testBit_bits, ite_eq_left (H.scratch_lt n),
      ite_eq_left hw, Nat.testBit_ofBits, dite_eq_left n.isLt]

/-- Simulation via the finite truth table. -/
theorem fwd_joint (blank : A) {b : Bool} {j : Slot K} {i} (hi : i < W.w)
    {g : Equiv.Perm (Bits (ℓ + 1))}
    {u v : Buffers K} {a a' : Bits ℓ} (he : Outside b j i u v)
    (ht : g (Fin.cons ((u b j).testBit i) a) = Fin.cons ((v b j).testBit i) a') :
    (W.joint blank b j i g).fwd (W.store u a) = W.store v a' := by
  let p := W.joint blank b j i g
  have hr : p.read (W.store u a) = Fin.cons ((u b j).testBit i) a :=
    funext (H.read_pins b j hi u a)
  change p.write _ (g (p.read _)) = _
  rw [hr, ht]
  have hp := H.ok_joint blank b j hi g
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : ∃ k, p.addr k = n
  · obtain ⟨k, rfl⟩ := hn
    exact (hp.write_addr ..).trans (H.read_pins b j hi v a' k).symm
  · have h := not_exists.mp hn
    exact (p.write_other _ _ h).trans (he.other W a a' h)

end Room

end World

/-! ### Display pulse -/

variable [Finite A]

def label (a : A) : ℕ := (Finite.equivFin _ a).val

theorem label_inj : Function.Injective (@label A _) :=
  Fin.val_injective.comp (Finite.equivFin _).injective

theorem size_label (a : A) : (label a).size ≤ arity A :=
  le_trans (Nat.size_le_size (Finite.equivFin _ a).isLt.le) (le_max_right ..)

open Classical in
def fromLabel (blank : A) (n : ℕ) : A :=
  if h : ∃ a : A, label a = n then h.choose else blank

theorem fromLabel_label (blank a : A) : fromLabel blank (label a) = a := by
  have h : ∃ a' : A, label a' = label a := ⟨_, rfl⟩
  rw [fromLabel, dite_eq_left h]
  exact label_inj h.choose_spec

namespace World
variable (W : World K A)

/-- Display the command in a frame. -/
def display (ℓ : ℕ) (blank : A) (side : Bool) (j : Fin K) : Pulse (ℓ + 1) A where
  addr i := W.addr side (j, .cmd) i.val
  gate := Equiv.refl _
  emit v := fromLabel blank (Nat.ofBits v)

namespace Room
variable {W} (H : W.Room ℓ)
include H

theorem display_step (hd : arity A ≤ ℓ + 1)
    (blank : A) (side : Bool) (j : Fin K)
    (u : Input → Buf K) (out : Input → A)
    (h : ∀ x, W.Valid x → u x (j, .cmd) = label (out x)) :
    let f := fun x => W.frame side (u x)
    Path.Step W (W.display ℓ blank side j) f f out := by
  intro f
  let p := W.display ℓ blank side j
  have width (i : Fin (ℓ + 1)) := i.isLt.trans_le H.width
  constructor
  · exact ⟨fun i i' he => Fin.ext (H.addr_inj (width i) (width i') he).2.2,
      fun i => H.addr_lt _ _ (width i)⟩
  · exact fun _ _ => p.write_read _
  · intro x hx
    suffices Nat.ofBits (p.read (f x)) = label (out x) from
      (congrArg (fromLabel blank) this).trans (fromLabel_label ..)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ofBits]
    split
    · rename_i hi
      refine (H.get _ _ side (j, .cmd) (width ⟨i, hi⟩)).trans ?_
      rw [both_self, h x hx]
    · exact (testBit_of_size_le ((size_label _).trans (hd.trans (le_of_not_gt ‹_›)))).symm

end Room
end World
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
