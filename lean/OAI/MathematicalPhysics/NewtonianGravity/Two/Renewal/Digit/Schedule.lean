module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Routing

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Dial Function Exec

variable {X Y : Type}

/-! ## Frame alignment and active times -/

theorem Steps.key {f : X → X} {l : List X} {x y : X} (h : Steps (turn f) l x y)
    {i : ℕ} (hi : i < l.length) : (f^[i]) x = l[i] := by
  induction l generalizing i x with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons _ _ ih =>
    obtain ⟨z, hz, h⟩ := h
    cases i with
    | zero => exact hz.1.symm
    | succ i =>
      rw [iterate_succ_apply, hz.2]
      exact ih h (Nat.lt_of_succ_lt_succ hi)

/-- Early in a product clock, only the low factor has ticked. -/
theorem Drum.early (a : Drum X) (b : Drum Y) {i : ℕ} (h : i < b.wheel.length) :
    ((a.prod b).next^[i]) (a.prod b).first =
      (a.first, (b.next^[i]) b.first) := by
  obtain ⟨l, hl⟩ := a.head
  have e : (a.prod b).wheel =
      b.wheel.map (a.first, ·) ++ l.flatMap (fun x => b.wheel.map (x, ·)) := by
    change a.wheel.flatMap _ = _
    rw [hl]; rfl
  have c := (a.prod b).cycle
  rw [e] at c
  have hm : i < (b.wheel.map (a.first, ·)).length := by rwa [List.length_map]
  rw [c.key (by rw [List.length_append]; exact hm.trans_le (Nat.le_add_right ..)),
    List.getElem_append_left hm, List.getElem_map, b.cycle.key h]

namespace Dial

/-- The subclock in each frame. -/
def inner (n) := (row n).prod (col n)

theorem blockSize_pos (n) : 0 < blockSize n :=
  Nat.mul_pos (cap.pos ..) (cap.pos ..)

theorem length_inner (n) : (inner n).wheel.length = blockSize n := by
  rw [Drum.length, Nat.card_prod, card_row, card_col]
  rfl

variable {n : ℕ}

def pos (p : Label n) := ((label n).symm p).2

theorem pos_iter (p : Label n) (k : ℕ) :
    pos (((dial n).next^[k]) p) = ((inner n).next^[k]) (pos p) :=
  Semiconj.iterate_right (show Semiconj pos (dial n).next (inner n).next from fun _ => rfl) k p

/-- The label starts a frame. -/
def Aligned (p : Label n) : Prop := pos p = (inner n).first

namespace Aligned

variable {p : Label n}

lemma first (n) : Aligned (dial n).first := rfl

lemma block (h : Aligned p) : Aligned (((dial n).next^[blockSize n]) p) := by
  unfold Aligned
  rwa [pos_iter, ← length_inner, Drum.restores]

lemma blocks (h : Aligned p) (k : ℕ) : Aligned (((dial n).next^[k * blockSize n]) p) := by
  induction k with
  | zero => rwa [Nat.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, iterate_add_apply]
    exact ih.block

lemma high (h : Aligned p) {k : ℕ} (hk : k < cap n 64) :
    (((dial n).next^[k]) p).1 = (dial n).first.1 := by
  have he : ((inner n).next^[k]) (inner n).first =
      ((row n).first, (page n).first, ((tail n).next^[k]) (tail n).first) := by
    unfold inner
    have hk' : k < (col n).wheel.length := by
      rw [length_col]
      exact hk.trans_le (cap.mono _ (by decide))
    rw [Drum.early _ _ hk']
    unfold col
    rw [Drum.early _ _ (by rwa [length_tail])]
  have hp := pos_iter p k
  rw [h, he] at hp
  exact congrArg (fun x : Row n × Col n => (x.1, x.2.1)) hp

end Aligned

lemma gate_high (h : 2 ≤ resolution n) : (ports n).gate.1 = (dial n).first.1 := by
  change (((dial n).next^[airTime n]) (dial n).first).1 = _
  rw [airTime, Nat.add_comm, iterate_add_apply]
  apply ((Aligned.first n).blocks _).high
  rw [cap.pow, cap.pow]
  exact Nat.pow_lt_pow_right h (by decide)

end Dial

variable {d : ℕ} {s : Stock d} {b : Bench s}

lemma Live.active (H : Live b) {p : Label s.n} (h : Aligned p)
    {k : ℕ} (hk : k < cap s.n 64) :
    s.cfg.active (((dial s.n).next^[k]) p) :=
  (h.high hk).trans (gate_high H.two).symm

/-! ## Books and frames -/

/-- Encoding of dictionary symbols by positive tags. -/
structure Codec (s : Stock d) where
  enc : Option s.Tok → Tag s.n
  nonzero (x) : enc x ≠ 0
  inj : Injective enc

lemma Live.codec (H : Live b) : Nonempty (Codec s) := by
  have := H.finite_tok
  let e := Finite.equivFin (Option s.Tok)
  have h : Nat.card (Option s.Tok) + 1 ≤ cap s.n 1 :=
    H.cardCache.trans_eq (cap.base _).symm
  let f (x) : Tag s.n := ⟨(e x).val + 1, (Nat.succ_lt_succ (e x).isLt).trans_le h⟩
  exact ⟨⟨f, fun _ he => Nat.succ_ne_zero _ (congrArg Fin.val he),
    fun _ _ he => e.injective (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))⟩⟩

/-- Dictionary: one symbol per row. -/
structure Book (c : Codec s) where
  read : Row s.n → Option s.Tok
  start (z) : read z = none ↔ z = (row s.n).first

/-- Our syntax, one frame describing one outer block of labels. At each row,
emit a row of tokens depending just on that row's dictionary symbol. -/
structure Frame (s : Stock d) where
  write : Option s.Tok → List s.Tok
  length (x) : (write x).length = cap s.n 2464

variable {c : Codec s}

namespace Book

variable (D : Book c)

/-- Token prescribed at a label, via two dictionary lookups. -/
def token (p : Label s.n) : s.Tok :=
  let x := (label s.n).symm p
  (D.read (c.enc (D.read x.2.1), x.1, x.2.2)).getD s.air

lemma lookup (o z a) :
    D.read (c.enc (D.read z), o, a) = some (D.token (label s.n (o, z, a))) := by
  change _ = some ((D.read (c.enc (D.read z), o, a)).getD s.air)
  cases h : D.read (c.enc (D.read z), o, a) with
  | none =>
    have e := congrArg Prod.fst ((D.start _).mp h)
    exact (c.nonzero _ e).elim
  | some => rfl

def block (F : Frame s) : List s.Tok :=
  (row s.n).wheel.flatMap fun z => F.write (D.read z)

def emit (Fs : List (Frame s)) : List s.Tok := Fs.flatMap D.block

lemma emit_append (Fs Gs) :
    D.emit (Fs ++ Gs) = D.emit Fs ++ D.emit Gs :=
  List.flatMap_append

lemma emit_single (F) : D.emit [F] = D.block F := List.append_nil _

lemma length_block (F) : (D.block F).length = blockSize s.n := by
  rw [block, length_flat (fun _ => F.length _), length_row]
  rfl

lemma length_emit (Fs) : (D.emit Fs).length = Fs.length * blockSize s.n :=
  length_flat D.length_block Fs

/-- The environment built on this book. We will arrange that the emitted
tokens are exactly the book's prescriptions, in order. -/
def env (b : Bench s) : Env s.cfg where
  next := (dial s.n).next
  cut := (dial s.n).first
  token := D.token
  home x := b.place (s.cell x)
  plan := b.plan

/-! ## Encoding full programs into books -/

private lemma enumerate (l : List X) (ys : List Y) (y₀ : Y)
    (hn : l.Nodup) (he : ys.length = l.length) : ∃ f : X → Y, ys = l.map f := by
  classical
  induction l generalizing ys with
  | nil => exact ⟨fun _ => y₀, List.length_eq_zero_iff.mp he⟩
  | cons x l ih =>
    cases ys with
    | nil => exact (Nat.succ_ne_zero _ he.symm).elim
    | cons y ys =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hn
      obtain ⟨f, rfl⟩ := ih ys ht (Nat.succ.inj he)
      refine ⟨fun t => if t = x then y else f t, ?_⟩
      rw [List.map_cons, ite_eq_left rfl]
      exact congrArg (y :: ·) (List.map_congr_left fun t h =>
        (ite_eq_right (show t ≠ x by rintro rfl; exact hn h)).symm)

private lemma enumerate_frames (Fs : List (Frame s))
    (h : Fs.length = resolution s.n) :
    ∃ frames : Outer s.n → Frame s, Fs = (outer s.n).wheel.map frames := by
  let F : Frame s :=
    ⟨fun _ => .replicate _ s.air, fun _ => List.length_replicate⟩
  exact enumerate _ _ F (outer s.n).nodup (h.trans (length_outer _).symm)

private lemma store (c : Codec s) (f : Outer s.n → Option s.Tok → Col s.n → s.Tok) :
    ∃ D : Book c, ∀ o x a, D.read (c.enc x, o, a) = some (f o x a) := by
  classical
  let g (z : Row s.n) := some (f z.2.1 (invFun c.enc z.1) z.2.2)
  let D : Book c := {
    read := fun z => if z = (row s.n).first then none else g z
    start := fun z => by
      split
      · exact iff_of_true rfl ‹_›
      · exact iff_of_false (Option.some_ne_none _) ‹_›
  }
  refine ⟨D, fun o x a => ?_⟩
  have hn : (c.enc x, o, a) ≠ (row s.n).first := by
    intro e
    have e' := congrArg Prod.fst e
    exact c.nonzero x e'
  dsimp only [D, g]
  rw [ite_eq_right hn, leftInverse_invFun c.inj x]

/-- The self-description lemma. The whole program can be stored in
the dictionary, so that running these frames emits exactly the tokens
the dictionary prescribes. -/
theorem write (c : Codec s) (Fs : List (Frame s)) (h : Fs.length = resolution s.n) :
    ∃ D : Book c, D.emit Fs = (dial s.n).wheel.map D.token := by
  obtain ⟨frames, rfl⟩ := enumerate_frames Fs h
  have rowTable (o x) : ∃ f, (frames o).write x = (col s.n).wheel.map f :=
    enumerate _ _ s.air (col s.n).nodup (((frames o).length x).trans (length_col _).symm)
  choose f hf using rowTable
  obtain ⟨D, hD⟩ := store c f
  refine ⟨D, ?_⟩
  -- In nested-list order, check each emitted token.
  rw [emit, List.flatMap_map]
  change _ = (((clock s.n).wheel.map (label s.n)).map D.token)
  rw [List.map_map]
  change _ = ((outer s.n).wheel.flatMap _).map _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun o _ => ?_
  rw [block, List.map_map]
  change _ = ((row s.n).wheel.flatMap _).map _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rw [hf, List.map_map]
  exact List.map_congr_left fun a _ =>
    Option.some.inj ((hD o (D.read z) a).symm.trans (D.lookup o z a))

/-! ## Synchronization -/

/-- One step of the dial synchronized with a given token. -/
def beat (t : s.Tok) (p q : Label s.n) : Prop :=
  D.token p = t ∧ (dial s.n).next p = q

lemma cycle : Steps D.beat ((dial s.n).wheel.map D.token) (dial s.n).first (dial s.n).first :=
  (dial s.n).cycle.map (f := id) (by rintro x p q ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)

end Book

variable {D : Book c} {ts : List s.Tok} {p q : Label s.n} {k : ℕ}

namespace Steps

lemma time (h : Steps D.beat ts p q) : ((dial s.n).next^[ts.length]) p = q :=
  h.iter _ (fun h => h.2)

lemma aligned (h : Steps D.beat ts p q) (hp : Aligned p)
    (hk : ts.length = k * blockSize s.n) : Aligned q := by
  rw [← h.time, hk]
  exact hp.blocks k

lemma sealed (b : Bench s) (h : Steps D.beat ts p q) {f g : Aut d}
    (hs : s.sealed ts f g) :
    (D.env b).Sealed p f q g ts.length := by
  induction ts generalizing p f with
  | nil =>
    obtain rfl : p = q := h
    obtain rfl : f = g := hs
    exact .nil
  | cons t ts ih =>
    obtain ⟨_, ⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨_, ⟨ht, v, hv, hc, hm, he⟩, hs⟩ := hs
    rw [List.length_cons, Nat.add_comm]
    exact Env.Sealed.append (.single hv hm hc ht he) (ih h hs)

lemma send (b : Bench s) (h : Steps D.beat ts p q) {f g : Aut d}
    {i} (hs : s.send i ts f g) :
    ∃ rs : List (Read (D.env b).machine), rs.length = ts.length ∧
      PathOn (i.val.band s.cfg.M false) p f rs q g ∧
      ∀ a ∈ rs, IsAffineBound (s.cfg.M ^ 2) a.before := by
  induction ts generalizing p f with
  | nil =>
    obtain rfl : p = q := h
    obtain rfl : f = g := hs
    exact ⟨[], rfl, .nil, List.forall_mem_nil _⟩
  | cons t ts ih =>
    obtain ⟨_, ⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨_, ⟨ht, v, hv, hc, hm, rfl⟩, hs⟩ := hs
    obtain ⟨rs, hl, hr, ha⟩ := ih h hs
    let r : Read (D.env b).machine := ⟨⟨v, p, hv⟩, f, f 0⟩
    exact ⟨r :: rs, congrArg Nat.succ hl, (PathOn.single r hm hc).append hr,
      List.forall_mem_cons.mpr ⟨ht, ha⟩⟩

private lemma activity (b : Bench s) (h : Steps D.beat ts p q)
    (hp : ∀ i < ts.length, s.cfg.active (((dial s.n).next^[i]) p)) :
    (D.env b).Active p ts q := by
  induction ts generalizing p with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨_, ⟨ht, rfl⟩, h⟩ := h
    exact ⟨hp 0 (Nat.succ_pos _), ht, ih h (fun i hi => hp (i+1) (Nat.succ_lt_succ hi))⟩

lemma active (h : Steps D.beat ts p q) (H : Live b) (hp : Aligned p)
    (hk : ts.length ≤ cap s.n 64) : (D.env b).Active p ts q :=
  h.activity b fun _ hi => H.active hp (hi.trans_le hk)

lemma includes (b : Bench s) (h : Steps D.beat ts p q) {l : List (Slot d)}
    (hg : s.gathers ts l) : (D.env b).machine.Includes p l q := by
  induction hg generalizing p with
  | nil => exact h
  | cons ht _ ih =>
    obtain ⟨_, ⟨rfl, rfl⟩, h⟩ := h
    exact ⟨ht.2, ih h⟩

end Steps

/-! ## Layout around gate -/

lemma Stock.gathers.no_air {l : List (Slot d)} (h : s.gathers ts l) :
    s.air ∉ ts := by
  induction h with
  | nil => exact List.not_mem_nil
  | cons ht _ ih => exact mt List.mem_cons.mp (not_or.mpr ⟨Ne.symm ht.1, ih⟩)

/-- Tokens for use in the return gap of the external request
(so they include wrap). -/
def Clean (s : Stock d) (ts : List s.Tok) : Prop :=
  ∀ t ∈ ts, s.internal t

namespace Clean

lemma nil : Clean s [] := List.forall_mem_nil _

lemma append (h : Clean s ts) {us} (h' : Clean s us) :
    Clean s (ts ++ us) :=
  List.forall_mem_append.mpr ⟨h, h'⟩

lemma no_air (h : Clean s ts) : s.air ∉ ts := fun e => (h _ e).1 rfl

lemma gathers (h : Clean s ts) :
    s.gathers ts (List.replicate ts.length {s.req.q.wrap}) := by
  induction ts with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    obtain ⟨ht, h⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons ⟨ht.1, Set.singleton_subset_iff.mpr ht.2⟩ (ih h)

end Clean

def Bench.samples (b : Bench s) (ts : List s.Tok) : Prop :=
  ∀ t, ∀ shot ∈ b.plan.shots t, shot.token ∈ ts

/-- Layout around the gate (on any segment with `k` whole blocks before
the gate block). -/
structure Around (b : Bench s) (k : ℕ) (ts : List s.Tok) : Prop where
  schedule : ∃ l r, ts = (l ++ b.left) ++ (s.air :: (b.right ++ r)) ∧
    Clean s l ∧ Clean s r ∧
    (l ++ b.left).length = k * blockSize s.n + cap s.n 10
  samples : ∃ u v w, ts = u ++ (v ++ w) ∧
    u.length = k * blockSize s.n ∧ v.length ≤ cap s.n 64 ∧ b.samples v

namespace Around

/-- Extend layout on either side. -/
lemma extend (h : Around b k ts) {xs ys} {i : ℕ} (hx : Clean s xs) (hy : Clean s ys)
    (hlen : xs.length = i * blockSize s.n) :
    Around b (i+k) (xs ++ ts ++ ys) where
  schedule := by
    obtain ⟨l, r, rfl, hl, hr, hk⟩ := h.schedule
    refine ⟨xs ++ l, r ++ ys, ?_, hx.append hl, hr.append hy, ?_⟩
    · simp only [List.append_assoc, List.cons_append]
    · rw [List.append_assoc, List.length_append, hlen, hk, Nat.add_mul, Nat.add_assoc]
  samples := by
    obtain ⟨u, v, w, rfl, hu, h⟩ := h.samples
    refine ⟨xs ++ u, v, w ++ ys, ?_, ?_, h⟩
    · simp only [List.append_assoc]
    · rw [List.length_append, hlen, hu, Nat.add_mul]

private lemma unique {f : X → Y} {xs : List X} {y : Y} {l r : List Y}
    (full : ∀ x, x ∈ xs) (e : xs.map f = l ++ (y :: r)) (hl : y ∉ l) (hr : y ∉ r)
    {x₁ x₂ : X} (h₁ : f x₁ = y) (h₂ : f x₂ = y) : x₁ = x₂ := by
  obtain ⟨l', t, rfl, rfl, e'⟩ := List.map_eq_append_iff.mp e
  obtain ⟨a, r', rfl, _, rfl⟩ := List.map_eq_cons_iff.mp e'
  have eq (x : X) (hx : f x = y) : x = a := by
    rcases List.mem_append.mp (full x) with h | h
    · exact (hl (List.mem_map.mpr ⟨_, h, hx⟩)).elim
    rcases List.mem_cons.mp h with h | h
    · exact h
    · exact (hr (List.mem_map.mpr ⟨_, h, hx⟩)).elim
  exact (eq x₁ h₁).trans (eq x₂ h₂).symm

private lemma reps (H : Live b) (h : Around b k ts)
    (sync : Steps D.beat ts (dial s.n).first q)
    (t) (shot) (hm : shot ∈ b.plan.shots t) :
    ∃ p, s.cfg.active p ∧ D.token p = shot.token := by
  obtain ⟨u, v, w, rfl, hu, hv, hs⟩ := h.samples
  obtain ⟨p, left, more⟩ := sync.split
  obtain ⟨_, mid, _⟩ := more.split
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (hs t shot hm)
  obtain ⟨i, before, rest⟩ := mid.split
  obtain ⟨_, beat, _⟩ := rest
  refine ⟨i, ?_, beat.1⟩
  rw [← before.time]
  apply H.active (left.aligned (Aligned.first _) hu)
  rw [List.length_append, List.length_cons] at hv
  exact (Nat.lt_add_of_pos_right (Nat.succ_pos _)).trans_le hv

private lemma length_slots (H : Live b) (l r : List s.Tok) :
    s.req.q.slots.length + (r ++ l).length =
      ((l ++ b.left) ++ (s.air :: (b.right ++ r))).length := by
  have hl : b.left.length = s.req.q.left.length := List.Forall₂.length_eq H.left
  have hr : b.right.length = s.req.q.right.length := List.Forall₂.length_eq H.right
  simp only [Request.slots, List.length_append, List.length_cons, List.length_nil, hl, hr]
  omega

/-- The layout on the whole clock guarantees validity of the environment. -/
theorem valid (H : Live b)
    (h : Around b (3*s.n) ((dial s.n).wheel.map D.token)) :
    (D.env b).Valid := by
  obtain ⟨l, r, e, hl, hr, hk⟩ := h.schedule
  have sync := D.cycle
  rw [e] at sync
  obtain ⟨g, left, right⟩ := sync.split
  -- The air token is at the prescribed gate by timing.
  obtain rfl : (ports s.n).gate = g := by
    have t := left.time
    rw [hk] at t
    exact t
  obtain ⟨_, ⟨hair, rfl⟩, rest⟩ := right
  obtain ⟨p, before, leftSlots⟩ := left.split
  obtain ⟨q, rightSlots, after⟩ := rest.split
  have slot : (D.env b).machine.slot (D.env b).machine.gate = s.slot s.air :=
    congrArg s.slot hair
  have len : s.req.q.slots.length + (r ++ l).length = Nat.card (Label s.n) := by
    rw [length_slots H, ← e, List.length_map, Drum.length]

  exact {
    enlarges := {
      finite := (dial s.n).finite
      cyclic := (dial s.n).cyclic
      slot := fun _ => H.config.regular _
      input := fun a => H.config.input _ _ a.mem
      output := fun a => H.config.output _ _ a.mem
      radius := H.config.radius
      schedule := ⟨p, q, _, len,
        (leftSlots.includes b H.left :), (rightSlots.includes b H.right :),
        ((after.append before).includes b (hr.append hl).gathers :)⟩
      air := by rw [slot]; exact H.air
      wait := by rw [slot]; exact H.config.wait
    }
    air := fun x => by
      refine ⟨fun hx => unique (dial s.n).full e ?_ ?_ hx hair, ?_⟩
      · exact mt List.mem_append.mp (not_or.mpr ⟨hl.no_air, H.left.no_air⟩)
      · exact mt List.mem_append.mp (not_or.mpr ⟨H.right.no_air, hr.no_air⟩)
      · rintro rfl; exact hair
    tight := fun _ => H.size _
    offset := fun _ => H.offset _
    placement := fun _ => H.placement _
    room := fun _ => H.room _
    disjoint := fun _ _ ne => H.separate (s.cell_inj.ne ne)
    tick := H.plan
    reps := h.reps H D.cycle
  }

end Around

/-! ## Correctness of programs -/

/-- Frames implement the operations whenever synchronized as a segment
of a valid run. -/
def Correct (b : Bench s) (c : Codec s) (Fs : List (Frame s)) (ops : List (Op s.cfg)) : Prop :=
  ∀ (D : Book c) (p q), Aligned p → Steps D.beat (D.emit Fs) p q →
    (D.env b).Valid → (D.env b).Drives p ops q (D.emit Fs).length

namespace Correct

variable {Fs Gs : List (Frame s)} {ops cmds : List (Op s.cfg)}

lemma nil : Correct b c [] [] := by
  intro D p q _ h _
  obtain rfl : p = q := h
  exact Env.Drives.nil (e := D.env b) p

lemma append (h : Correct b c Fs ops) (h' : Correct b c Gs cmds) :
    Correct b c (Fs ++ Gs) (ops ++ cmds) := by
  intro D p q hp sync v
  rw [D.emit_append] at sync ⊢
  obtain ⟨_, l, r⟩ := sync.split
  rw [List.length_append]
  exact (h D _ _ hp l v).append (h' D _ _ (l.aligned hp (D.length_emit _)) r v)

lemma single {op : Op s.cfg} (h : 0 < Fs.length)
    (hr : ∀ (D : Book c) (p q), Aligned p → Steps D.beat (D.emit Fs) p q →
      (D.env b).Valid → (D.env b).Runs p q (D.emit Fs).length op) :
    Correct b c Fs [op] :=
  fun D p q hp sync v => Env.Drives.single
    (by rw [D.length_emit]; exact Nat.mul_pos h (blockSize_pos _))
    (hr D p q hp sync v)

/-- Run a full correct schedule. -/
theorem drive (h : Correct b c Fs ops) (H : Live b)
    (hlen : Fs.length = resolution s.n)
    (layout : ∀ D : Book c, Around b (3*s.n) (D.emit Fs)) :
    ∃ e : Env s.cfg, e.Valid ∧ Nat.card (Label s.n) ≤ resolution s.cfg.n ^ 10000 ∧
      e.Drives e.cut ops e.cut (Nat.card (Label s.n)) := by
  obtain ⟨D, hD⟩ := Book.write c Fs hlen
  have l := layout D
  rw [hD] at l
  have v := l.valid H
  have sync := D.cycle
  rw [← hD] at sync
  refine ⟨D.env b, v, ?_, ?_⟩
  · rw [card_label, ← cap.pow]
    exact cap.mono _ (by decide)
  · have len : (D.emit Fs).length = Nat.card (Label s.n) := by
      rw [hD, List.length_map, Drum.length]
    rw [← len]
    exact h D _ _ (Aligned.first _) sync v

end Correct

/-! ## Building blocks -/

/-- Idle padding. -/
structure Pause (b : Bench s) (ts : List s.Tok) : Prop where
  clean : Clean s ts
  stays (x) : s.sealed ts (b.place x) (b.place x)

lemma Pause.nil : Pause b [] := ⟨.nil, fun _ => Steps.nil _⟩

lemma Pause.append (h : Pause b ts) {us} (h' : Pause b us) :
    Pause b (ts ++ us) :=
  ⟨h.clean.append h'.clean, fun x => (h.stays x).append (h'.stays x)⟩

namespace Live

variable (H : Live b)
include H

lemma pause_for (k : ℕ) : ∃ ts, ts.length = k ∧ Pause b ts := by
  refine ⟨List.replicate k b.rest, List.length_replicate, ⟨fun t ht => ?_, fun x => ?_⟩⟩
  · rw [(List.mem_replicate.mp ht).2]
    exact H.rest
  · refine Steps.stays fun t ht => ?_
    rw [(List.mem_replicate.mp ht).2]
    exact H.pause x

lemma pad_to (h : ts.length ≤ k) :
    ∃ us, (ts ++ us).length = k ∧ Pause b us := by
  obtain ⟨us, hu, p⟩ := H.pause_for (k - ts.length)
  exact ⟨us, by rw [List.length_append, hu, Nat.add_sub_of_le h], p⟩

lemma can_exact {f g : X → s.Record} (h : Can b k f g) :
    ∃ ts, ts.length = k ∧ Clean s ts ∧
      ∀ x, s.sealed ts (b.place (f x)) (b.place (g x)) := by
  obtain ⟨ts, hk, hc, hs⟩ := h
  obtain ⟨us, hu, p⟩ := H.pad_to hk
  exact ⟨_, hu, Clean.append hc p.clean, fun x => (hs x).append (p.stays _)⟩

/-- Execute once at the start of a frame, then idle. -/
lemma once (c : Codec s) (h : ts.length ≤ cap s.n 2464) :
    ∃ F, ∀ D : Book c, ∃ us, D.block F = ts ++ us ∧ Pause b us := by
  obtain ⟨pad, hl, hp⟩ := H.pad_to h
  obtain ⟨idle, hi, hpi⟩ := H.pause_for (cap s.n 2464)
  let F : Frame s := {
    write := fun x => if x.isSome then idle else ts ++ pad
    length := fun x => by split <;> assumption
  }
  refine ⟨F, fun D => ?_⟩
  have aux (l : List (Row s.n)) (h : (row s.n).first ∉ l) :
      Pause b (l.flatMap fun z => F.write (D.read z)) := by
    induction l with
    | nil => exact Pause.nil
    | cons z l ih =>
      obtain ⟨hz, hl⟩ := not_or.mp (mt List.mem_cons.mpr h)
      rw [List.flatMap_cons]
      refine Pause.append ?_ (ih hl)
      cases hz' : D.read z with
      | none => exact (hz ((D.start z).mp hz').symm).elim
      | some => exact hpi
  obtain ⟨l, hl⟩ := (row s.n).head
  have hn := (row s.n).nodup
  rw [hl] at hn
  refine ⟨_, ?_, hp.append (aux l (List.nodup_cons.mp hn).1)⟩
  rw [Book.block, hl, List.flatMap_cons, (D.start _).mpr rfl, ← List.append_assoc]
  rfl

lemma idle_frames (c : Codec s) (k : ℕ) :
    ∃ Fs, Fs.length = k ∧ ∀ D : Book c, Pause b (D.emit Fs) := by
  obtain ⟨F, h⟩ := H.once c (ts := []) (Nat.zero_le _)
  induction k with
  | zero => exact ⟨[], rfl, fun _ => Pause.nil⟩
  | succ k ih =>
    obtain ⟨Fs, hk, hp⟩ := ih
    refine ⟨F :: Fs, by rw [List.length_cons, hk], fun D => ?_⟩
    obtain ⟨us, e, p⟩ := h D
    change Pause b (D.block F ++ D.emit Fs)
    rw [e]
    exact p.append (hp D)

/-- A sealed route executed in one block. -/
lemma can_block (c : Codec s) {f g : X → s.Record} (h : Can b k f g)
    (hk : k ≤ cap s.n 2464) :
    ∃ F, ∀ D : Book c, Clean s (D.block F) ∧
      ∀ x, s.sealed (D.block F) (b.place (f x)) (b.place (g x)) := by
  obtain ⟨ts, ht, hc, hs⟩ := h
  obtain ⟨F, h⟩ := H.once c (ht.trans hk)
  refine ⟨F, fun D => ?_⟩
  obtain ⟨us, e, p⟩ := h D
  rw [e]
  exact ⟨Clean.append hc p.clean, fun x => (hs x).append (p.stays _)⟩

end Live

/-- Operations can be compiled within the frame budget and without using
the external slots. -/
def Built (b : Bench s) (c : Codec s) (k : ℕ) (ops : List (Op s.cfg)) : Prop :=
  ∃ Fs, Fs.length ≤ k ∧ Correct b c Fs ops ∧ ∀ D : Book c, Clean s (D.emit Fs)

namespace Built

variable {Fs : List (Frame s)} {op : Op s.cfg} {ops cmds : List (Op s.cfg)}

lemma nil : Built b c 0 [] := ⟨[], le_rfl, Correct.nil, fun _ => Clean.nil⟩

lemma append (h : Built b c k ops) {j} (h' : Built b c j cmds) :
    Built b c (k+j) (ops ++ cmds) := by
  obtain ⟨Fs, hk, hc, hl⟩ := h
  obtain ⟨Gs, hj, hc', hl'⟩ := h'
  refine ⟨_, ?_, hc.append hc', fun D => ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hk hj
  · rw [D.emit_append]
    exact (hl D).append (hl' D)

lemma single (h : 0 < Fs.length) (hk : Fs.length ≤ k)
    (hr : ∀ D : Book c, Clean s (D.emit Fs) ∧
      ∀ p q, Aligned p → Steps D.beat (D.emit Fs) p q →
        (D.env b).Runs p q (D.emit Fs).length op) :
    Built b c k [op] :=
  ⟨Fs, hk, Correct.single h (fun D p q hp sync _ => (hr D).2 p q hp sync),
    fun D => (hr D).1⟩

lemma sealer {op : Sealer s.cfg} (h : 0 < Fs.length) (hk : Fs.length ≤ k)
    (hr : ∀ D : Book c, Clean s (D.emit Fs) ∧
      ∀ x y, (D.env b).Route op x y →
        s.sealed (D.emit Fs) (b.place (s.cell x)) (b.place (s.cell y))) :
    Built b c k [.seal op] :=
  single h hk fun D =>
    ⟨(hr D).1, fun _ _ _ sync x y r => sync.sealed b ((hr D).2 x y r)⟩

end Built

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
