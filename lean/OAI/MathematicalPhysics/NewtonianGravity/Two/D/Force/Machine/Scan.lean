module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine.Tape

/-!
# Band scanner; arithmetic

Here we implement band operations. The main building block, a *scan*,
is one traversal of a band in either direction. The head travels with
finite control. A scan rule is a partial bijection (control, data) to
(control, data) used at each cell. It can also specify gain increments.

Crucially the scan is compiled by a fixed board, independently of the
length of the band. The board for a given scan rule works on any of the
four bands and for any gain, including sign, within bounds along the
traversal. We can even execute the scan with respect to any frame
invariant, given a simple compatibility condition (`Zone`).

We derive simple operations like copying (traversing a band with no
change), adjusting gain during traversal, and waiting (to pad out the time).

We then derive binary adders and use them to implement loop counters and
timing adjustments (dithering).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Set Function

variable {L : Layout} {r : Run L}

/-! ## Bands -/

/-- A band, in left-to-right order. Its encoding includes the band
boundary marks. -/
structure Band (r : Run L) where
  data : List (Data L)
  len : data.length = r.s.b

/-- Cell digit with marks. -/
def digit (first last : Bool) (a : Data L) : Letter L :=
  .cell ⟨first, last, a⟩

namespace Band

/-- Pack some cells on the left stack. Thus it's the *last* cell
which ends up on top. -/
def packL (first : Bool) : List (Data L) → Stack → Stack
  | [], s => s
  | a :: as, s => packL false as ((digit first as.isEmpty a).push s)

def packR (first : Bool) : List (Data L) → Stack → Stack
  | [], t => t
  | a :: as, t => (digit first as.isEmpty a).push (packR false as t)

def left (A : Band r) := packL true A.data
def right (A : Band r) := packR true A.data

lemma data_nonempty (A : Band r) : A.data.isEmpty = false := by
  have h := A.len.symm ▸ r.b_pos
  generalize A.data = xs at *
  cases xs with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons => rfl

def filled (r : Run L) (d : Data L) : Band r :=
  ⟨List.replicate r.s.b d, List.length_replicate ..⟩

/-- One can hardly tell what's past a band (used for beacon closeness). -/
private lemma push_sub (c : Letter L) (s t : Stack) :
    (c.push s).val - (c.push t).val = pow2 (-L.β) * (s.val - t.val) := by
  change c.enc _ - c.enc _ = _
  rw [Letter.enc, Letter.enc, ← mul_sub, add_sub_add_left_eq_sub]

private lemma left_sub (first : Bool) (xs : List (Data L)) (s t : Stack) :
    (packL first xs s).val - (packL first xs t).val =
      pow2 (-L.β * xs.length) * (s.val - t.val) := by
  induction xs generalizing first s t with
  | nil =>
    rw [List.length_nil, Int.natCast_zero, mul_zero, pow2.zero, one_mul]
    rfl
  | cons x xs ih =>
    rw [packL, packL, ih, push_sub, ← mul_assoc, pow2.mul, List.length_cons,
      Int.natCast_add, Int.natCast_one, mul_add, mul_one]

private lemma right_sub (first : Bool) (xs : List (Data L)) (s t : Stack) :
    (packR first xs s).val - (packR first xs t).val =
      pow2 (-L.β * xs.length) * (s.val - t.val) := by
  induction xs generalizing first with
  | nil =>
    rw [List.length_nil, Int.natCast_zero, mul_zero, pow2.zero, one_mul]
    rfl
  | cons x xs ih =>
    rw [packR, packR, push_sub, ih, ← mul_assoc, pow2.mul, List.length_cons,
      Int.natCast_add, Int.natCast_one, mul_add, mul_one, add_comm]

private lemma tiny_bound (r : Run L) (s t : Stack) :
    |pow2 (-L.β * r.s.b) * (s.val - t.val)| ≤ r.s.tiny := by
  have h₁ : |s.val - t.val| ≤ 1 :=
    (abs_sub ..).trans ((add_le_add s.bound t.bound).trans (by norm_num))
  rw [abs_mul, abs_of_pos (pow2.pos _), r.tiny]
  refine (mul_le_of_le_one_right (pow2.pos _).le h₁).trans (pow2.mono ?_)
  rw [neg_mul, neg_le_neg_iff]
  exact le_mul_of_one_le_left (Int.natCast_nonneg _) L.one_le_β

lemma left_close (A : Band r) (s t : Stack) :
    |(A.left s).val - (A.left t).val| ≤ r.s.tiny := by
  rw [left, left_sub, A.len]
  exact tiny_bound r s t

lemma right_close (A : Band r) (s t : Stack) :
    |(A.right s).val - (A.right t).val| ≤ r.s.tiny := by
  rw [right, right_sub, A.len]
  exact tiny_bound r s t

end Band

/-- Environment for a band: which one, and the stacks outside it. -/
structure Cut where
  bay : Fin 4
  s : Stack
  t : Stack

namespace Cut

def left (c : Cut) (A : Band r) (k : Gain) (x : Plane) : Frame :=
  r.atSlot x k (r.depth c.bay) c.s (A.right c.t)

def right (c : Cut) (A : Band r) (k : Gain) (x : Plane) : Frame :=
  r.atSlot x k (r.depth (c.bay.val + 1)) (A.left c.s) c.t

lemma room (c : Cut) (r : Run L) : r.depth c.bay + r.s.b ≤ r.depth 4 :=
  r.depth_bound (j := c.bay.val + 1) c.bay.isLt

end Cut

/-- Further specify the gain and a frame invariant known to hold there
throughout the band. -/
structure Scene (r : Run L) where
  cut : Cut
  gain : Gain
  P : Frame → Prop
  zone : r.Zone P (r.depth cut.bay) gain

def Scene.left (s : Scene r) (A : Band r) (x : Plane) :=
  s.cut.left A s.gain x

def Scene.right (s : Scene r) (A : Band r) (x : Plane) :=
  s.cut.right A s.gain x

abbrev Scene.wire (s : Scene r) :=
  Wire r.env r.env.mask s.P

/-! ## Scan description -/

variable {C : Type}

/-- Scan rule by a family of transitions. -/
structure Scan (L : Layout) (C : Type) where
  T : Type
  [finite : Finite T]
  src : T → C
  old : T → Data L
  dst : T → C
  new : T → Data L
  bump : T → ℤ
  forward : ∀ {i j}, src i = src j → old i = old j → i = j
  backward : ∀ {i j}, dst i = dst j → new i = new j → i = j

attribute [instance] Scan.finite

namespace Scan

/-- Valid trajectory of the control over an input list in left-to-right
order, with corresponding output list. Gains updated along the way,
required to lie within `F`. -/
inductive Route (o : Scan L C) (F : Gain → Prop) :
    C → Gain → List (Data L) → List (Data L) → C → Gain → Prop
  | nil {c k} (ok : F k) : Route o F c k [] [] c k
  | cons {k xs ys c k'} (i : o.T)
      (ok : F k)
      (tail : Route o F (o.dst i) (k.bump (o.bump i)) xs ys c k') :
      Route o F (o.src i) k (o.old i :: xs) (o.new i :: ys) c k'

/-- Specification in either direction. `x` gives the left slots,
`y` the right slots. -/
def task (o : Scan L C) (dir : Dir) : Contract (Run L) C C :=
  fun r x y =>
    ∀ (u : Cut) (A B : Band r) {P c k c' k'},
    o.Route (r.Zone P (r.depth u.bay)) c k A.data B.data c' k' →
    Travel dir r.env r.env.mask P r.s.b
      (u.left A k (x c)) (u.right B k' (y c'))

namespace Route

variable {o : Scan L C} {F : Gain → Prop} {c c' : C} {k k' : Gain}
    {xs ys : List (Data L)}

lemma ok (h : o.Route F c k xs ys c' k') : F k := by cases h <;> assumption

lemma isEmpty (h : o.Route F c k xs ys c' k') : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

lemma flat (i : o.T) (he : o.bump i = 0) (ht : o.Route F (o.dst i) k xs ys c' k') :
    o.Route F (o.src i) k (o.old i :: xs) (o.new i :: ys) c' k' :=
  .cons i ht.ok (by rw [he, k.bump_zero]; exact ht)

end Route

/-! ## Compilation -/

-- Marked move: first and last flags, transition.
private abbrev Edge (o : Scan L C) := Bool × Bool × o.T

private def port (b : Bool) (c : C) : C ⊕ C :=
  bif b then .inl c else .inr c

private lemma inj_port (b : Bool) : Injective (port (C := C) b) := by
  cases b
  · exact Sum.inr_injective
  · exact Sum.inl_injective

section

variable (o : Scan L C)

private def left (e : o.Edge) := port e.1 (o.src e.2.2)
private def right (e : o.Edge) := port e.2.1 (o.dst e.2.2)

private def arc (e : o.Edge) : Arc :=
  Move.arc (digit e.1 e.2.1 (o.old e.2.2)) (digit e.1 e.2.1 (o.new e.2.2))
    (o.bump e.2.2)

/-- Input separation: the digit includes the boundary marks.
Thus even internally, the switch as to whether the move is last
(and hence exits) is unambiguous. -/
private lemma left_sep : Separate o.left (fun e => (o.arc e).g.dom) := by
  rintro ⟨f, l, i⟩ ⟨g, m, j⟩ he z hx hy
  have := Letter.of_mem (Move.read_mem hx) (Move.read_mem hy)
  obtain ⟨rfl, rfl, ha⟩ := Cell.mk.inj (Letter.cell.inj this)
  obtain rfl := o.forward (inj_port _ he) ha
  rfl

private lemma right_sep : Separate o.right (fun e => (o.arc e).g.target) := by
  rintro ⟨f, l, i⟩ ⟨g, m, j⟩ he z hx hy
  have := Letter.of_mem (Move.write_mem hx) (Move.write_mem hy)
  obtain ⟨rfl, rfl, ha⟩ := Cell.mk.inj (Letter.cell.inj this)
  obtain rfl := o.backward (inj_port _ he) ha
  rfl

end

section Run

variable {o : Scan L C} {dir : Dir} {P : Frame → Prop} (x y z : C → Plane)

/-- Slot for the scan of a suffix. Left port for the full scan,
right port for empty suffix, internal slot otherwise. (Scans are
nonempty to begin with.) -/
private def suffixSlot (empty first : Bool) (c : C) : Plane :=
  bif empty then y c else Sum.elim x z (port first c)

private lemma suffix_next (empty : Bool) (c : C) :
    suffixSlot x y z empty false c = Sum.elim y z (port empty c) := by
  cases empty <;> rfl

private lemma partial_scan
    (has : ∀ e, (o.arc e).Has dir r.gates
      (Sum.elim x z (o.left e)) (Sum.elim y z (o.right e)))
    {base c k xs ys c' k'}
    (route : o.Route (r.Zone P base) c k xs ys c' k')
    (first : Bool) (s t : Stack) (d : ℕ)
    (lo : base ≤ d) (room : d + xs.length ≤ r.depth 4) :
    Travel dir r.env r.env.mask P xs.length
      (r.atSlot (suffixSlot x y z xs.isEmpty first c)
        k d s (Band.packR first xs t))
      (r.atSlot (y c') k' (d + xs.length) (Band.packL first ys s) t) := by
  induction route generalizing first s d with
  | nil hk =>
    exact Travel.refl (hk.good.valid room) ((hk.mono lo).here room)
  | @cons k xs ys c k' i ok tail ih =>
    rw [List.length_cons] at room
    have lo' : base ≤ d + 1 := Nat.le_succ_of_le lo
    have hi : d + 1 ≤ r.depth 4 := by omega
    have room' : d + 1 + xs.length ≤ r.depth 4 := by omega
    let a := digit first xs.isEmpty (o.old i)
    let b := digit first xs.isEmpty (o.new i)
    have h := Move.travel (a := a) (b := b)
      (has ⟨first, xs.isEmpty, i⟩)
      hi (ok.mono lo) (tail.ok.mono lo') s (Band.packR false xs t)
    have ht := ih false (b.push s) (d + 1) lo' room'
    rw [suffix_next, show d + 1 + xs.length = d + (xs.length + 1) by omega] at ht
    rw [Band.packR, Band.packL, ← tail.isEmpty]
    exact (h.link ht).resize (Nat.add_comm ..)

end Run

/-- The scanner theorem. -/
theorem build [Finite C] (o : Scan L C) : BiBuild Run.gates o.task := by
  refine BiBuild.of_arcs o.left o.right o.arc o.left_sep o.right_sep ?_
  intro dir r x y z has u A B P c k c' k' route
  have h := partial_scan x y z has route true u.s u.t _ le_rfl
    (by rw [A.len]; exact u.room r)
  rw [A.len, A.data_nonempty] at h
  exact h

end Scan

/-! ## Traversals

Scan a band without changing its data. Gain increments can be specified
as a function on cell data. In particular, use zero for a copy.
-/

namespace Traverse

def scan (f : Data L → ℤ) : Scan L Unit where
  T := Data L
  src _ := ()
  dst _ := ()
  old := id
  new := id
  bump := f
  forward _ h := h
  backward _ h := h

/-- Traverse a band in a scene (no gain change). -/
def Copy (L : Layout) (dir : Dir) : Contract (Run L) Unit Unit :=
  fun r x y =>
    ∀ (s : Scene r) (A : Band r), Travel dir r.env r.env.mask s.P r.s.b
      (s.left A (x ())) (s.right A (y ()))

private lemma copy_route {F : Gain → Prop} {k : Gain} (xs : List (Data L)) (h : F k) :
    (scan (fun _ => 0)).Route F () k xs xs () k := by
  induction xs with
  | nil => exact .nil h
  | cons a xs ih => exact .flat a rfl ih

theorem copy (L : Layout) : BiBuild Run.gates (Copy L) := by
  refine (scan (fun _ => 0)).build.post ?_
  intro dir r x y h s A
  exact h s.cut A A (copy_route A.data s.zone)

/-- Traverse, with gain adjustment. -/
def Task (f : Data L → ℤ) (dir : Dir) : Contract (Run L) Unit Unit :=
  fun r x y =>
    ∀ (c : Cut) (A : Band r) {k k' : Gain},
    r.Good k → r.Good k' → k.bump (A.data.map f).sum = k' →
    Travel dir r.env r.env.mask (fun _ => True) r.s.b
      (c.left A k (x ())) (c.right A k' (y ()))

private lemma sign {f : Data L → ℤ}
    (hf : (∀ a, 0 ≤ f a) ∨ (∀ a, f a ≤ 0)) (a : Data L) (xs : List (Data L)) :
    (0 ≤ f a ∧ 0 ≤ (xs.map f).sum) ∨ (f a ≤ 0 ∧ (xs.map f).sum ≤ 0) := by
  rcases hf with h|h
  · refine .inl ⟨h a, ?_⟩
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_nonneg (h x) ih
  · refine .inr ⟨h a, ?_⟩
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_nonpos (h x) ih

private lemma step {f : Data L → ℤ} (hf : (∀ a, 0 ≤ f a) ∨ (∀ a, f a ≤ 0))
    (a : Data L) (xs : List (Data L)) {k : Gain}
    (h₀ : r.Good k) (h₁ : r.Good (k.bump (f a + (xs.map f).sum))) :
    r.Good (k.bump (f a)) := by
  simp only [Run.Good, Gain.bump, mem_Icc] at h₀ h₁ ⊢
  have := sign hf a xs
  omega

private lemma route {f : Data L → ℤ} (hf : (∀ a, 0 ≤ f a) ∨ (∀ a, f a ≤ 0))
    (d : ℕ) (xs : List (Data L)) {k k' : Gain}
    (hk : r.Good k) (hk' : r.Good k') (he : k.bump (xs.map f).sum = k') :
    (scan f).Route (r.Zone (fun _ => True) d) () k xs xs () k' := by
  induction xs generalizing k with
  | nil =>
    rw [List.map_nil, List.sum_nil, k.bump_zero] at he
    subst k'
    exact .nil (hk.zone d)
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons] at he
    have h := step hf a xs hk (he.symm ▸ hk')
    rw [← Gain.bump_bump] at he
    exact .cons (o := scan f) a (hk.zone d) (ih h he)

/-- A sufficient condition: monotone gain adjustment
(then we stay within bounds if the endpoints are in bounds). -/
theorem build (f : Data L → ℤ) (hf : (∀ a, 0 ≤ f a) ∨ (∀ a, f a ≤ 0)) :
    BiBuild Run.gates (Task f) := by
  refine (scan f).build.post ?_
  intro dir r x y h c A k k' hk hk' he
  exact h c A A (route hf _ A.data hk hk' he)

def Constant (L : Layout) (i : ℤ) (dir : Dir) : Contract (Run L) Unit Unit :=
  fun r x y =>
    ∀ (c : Cut) (A : Band r) {k k' : Gain},
    r.Good k → r.Good k' → k.bump (i * r.s.b) = k' →
    Travel dir r.env r.env.mask (fun _ => True) r.s.b
      (c.left A k (x ())) (c.right A k' (y ()))

theorem constant (L : Layout) (i : ℤ) : BiBuild Run.gates (Constant L i) := by
  have hs : (∀ _ : Data L, 0 ≤ i) ∨ (∀ _ : Data L, i ≤ 0) :=
    (le_total 0 i).imp (fun h _ => h) (fun h _ => h)
  refine (build (fun _ => i) hs).post ?_
  intro _ _ _ _ h c A k k' hk hk' he
  refine h c A hk hk' ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm _ i, A.len]
  exact he

end Traverse

/-! ## Pads -/

inductive Side
  | left
  | right

namespace Scene

/-- Frame on the chosen side of the band. -/
def side (s : Scene r) : Side → Band r → Plane → Frame
  | .left => s.left
  | .right => s.right

lemma room_left (s : Scene r) : r.depth s.cut.bay ≤ r.depth 4 :=
  r.depth_bound s.cut.bay.isLt.le

lemma room_right (s : Scene r) : r.depth (s.cut.bay.val + 1) ≤ r.depth 4 :=
  s.cut.room r

lemma zone_right (s : Scene r) : r.Zone s.P (r.depth (s.cut.bay.val + 1)) s.gain :=
  s.zone.mono (Nat.le_add_right _ r.s.b)

end Scene

namespace Pad

variable (L)

/-- Wait for the indicated number of periods at either side of a band. -/
def Task (side : Side) (n : Setting → ℕ) : Contract (Run L) Unit Unit :=
  fun r x y => ∀ (s : Scene r) (A : Band r),
    s.wire (n r.s) (s.side side A (x ())) (s.side side A (y ()))

private lemma round (side : Side) : Build Run.gates (Task L side (fun s => 2 * s.b)) := by
  have cp := Traverse.copy L
  cases side
  · refine (cp.1.link cp.2).post ?_
    rintro _ _ _ ⟨_, f, g⟩ s A
    exact ((f s A).fwd.trans (g s A).rev).length (two_mul _).symm
  · refine (cp.2.link cp.1).post ?_
    rintro _ _ _ ⟨_, g, f⟩ s A
    exact ((g s A).rev.trans (f s A).fwd).length (two_mul _).symm

private lemma one (side : Side) : Build Run.gates (Task L side (fun _ => 1)) := by
  refine (idle L).post ?_
  intro _ _ _ h s A
  cases side
  · exact h s.room_left s.zone _ _
  · exact h s.room_right s.zone_right _ _

private lemma add {side : Side} {n m k : Setting → ℕ}
    (hn : Build Run.gates (Task L side n))
    (hm : Build Run.gates (Task L side m))
    (he : ∀ s, n s + m s = k s) :
    Build Run.gates (Task L side k) := by
  refine (hn.link hm).post ?_
  rintro _ _ _ ⟨_, h, g⟩ s A
  exact ((h s A).trans (g s A)).length (he _)

/-- Timing by one round trip plus `a` additional round trips and `c` single waits. -/
theorem build (side : Side) (a c : ℕ) :
    Build Run.gates (Task L side (fun s => 2 * (a + 1) * s.b + c)) := by
  induction c with
  | succ c ih => exact add L ih (one L side) (fun _ => rfl)
  | zero =>
    induction a with
    | zero => exact round L side
    | succ a ih =>
      refine add L ih (round L side) (fun s => ?_)
      change 2 * (a + 1) * s.b + 2 * s.b = 2 * ((a + 1) + 1) * s.b
      rw [Nat.mul_succ _ (a + 1), Nat.add_mul]

end Pad

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

end

end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Function

variable {L : Layout} {r : Run L}

/-! ## Adder

### Memory -/

def write (rom : Src L → Bool) (ct ac s : Bool) : Data L where
  rom := rom
  bit | .count => ct | .acc => ac
  scratch := s

def low (x : ℕ) : Bool := x % 2 == 1

/-- Store each register little-endian. -/
def store : ℕ → (Src L → ℕ) → ℕ → ℕ → List (Data L)
  | 0, _, _, _ => []
  | n + 1, f, ct, ac =>
    write (low ∘ f) (low ct) (low ac) false ::
    store n (fun a => f a / 2) (ct / 2) (ac / 2)

lemma store_length (n : ℕ) (f : Src L → ℕ) (ct ac : ℕ) :
    (store n f ct ac).length = n := by
  induction n generalizing f ct ac with
  | zero => rfl
  | succ n ih => rw [store, List.length_cons, ih]

/-- Band storing the ROM registers `f`, counter `ct`, accumulator `ac`
(low `b` bits in each case). -/
public def bank (r : Run L) (f : Src L → ℕ) (ct ac : ℕ) : Band r :=
  ⟨store r.s.b f ct ac, store_length ..⟩

namespace Adder

/-! ### Target register convention

We want to reason uniformly for updates of counter and accumulator.
In the ordered forms below, `x` is target, `z` is the other.
-/

def order {α : Type} (t : Reg) (x z : α) :=
  match t with
  | .count => (x, z)
  | .acc => (z, x)

def cell (t : Reg) (g : Src L → Bool) (x z s : Bool) : Data L :=
  write g (order t x z).1 (order t x z).2 s

def cells (t : Reg) (n : ℕ) (f : Src L → ℕ) (x z : ℕ) :=
  store n f (order t x z).1 (order t x z).2

def band (r : Run L) (t : Reg) (f : Src L → ℕ) (x z : ℕ) :=
  bank r f (order t x z).1 (order t x z).2

lemma cells_succ (t : Reg) (n : ℕ) (f : Src L → ℕ) (x z : ℕ) :
    cells t (n + 1) f x z =
      cell t (low ∘ f) (low x) (low z) false ::
      cells t n (fun a => f a / 2) (x / 2) (z / 2) := by
  cases t <;> rfl

lemma cell_inj {t : Reg} {g g' : Src L → Bool} {x z s x' z' s' : Bool}
    (e : cell t g x z s = cell t g' x' z' s') :
    g = g' ∧ x = x' ∧ z = z' ∧ s = s' := by
  have eg := congrArg Data.rom e
  have ec := congrArg (fun d => Data.bit d .count) e
  have ea := congrArg (fun d => Data.bit d .acc) e
  have es := congrArg Data.scratch e
  cases t
  · exact ⟨eg, ec, ea, es⟩
  · exact ⟨eg, ea, ec, es⟩

/-! ### Bit adder -/

def digitSum (x d i : Bool) := x ^^ d ^^ i

def carry (x d i : Bool) := (x && d) || (i && (x || d))

lemma correct (x d i : Bool) :
    x.toNat + d.toNat + i.toNat = (digitSum x d i).toNat + 2 * (carry x d i).toNat := by
  cases x <;> cases d <;> cases i <;> rfl

lemma recover {x x' d i : Bool} : digitSum x d i = digitSum x' d i → x = x' := by
  revert x x' d i
  decide

/-! ### The two scans

Both over the same transition set (`Step`). Both will be given
as scans to the right; the second will be *used* in reverse.
-/

@[ext] structure Step (L : Layout) where
  g : Src L → Bool
  x : Bool
  z : Bool
  i : Bool
  deriving Fintype

def Step.sum (a : Src L) (p : Step L) :=
  digitSum p.x (p.g a) p.i

def Step.next (a : Src L) (p : Step L) :=
  carry p.x (p.g a) p.i

/-- Cell between sweeps: new bit, with old carry on scratch. -/
def temp (a : Src L) (t : Reg) (p : Step L) :=
  cell t p.g (p.sum a) p.z p.i

lemma Step.unique {a : Src L} {p p' : Step L}
    (eg : p.g = p'.g) (es : p.sum a = p'.sum a) (ez : p.z = p'.z) (ei : p.i = p'.i) :
    p = p' := by
  unfold sum at es
  rw [eg, ei] at es
  exact Step.ext eg (recover es) ez ei

lemma temp_injective (a : Src L) (t : Reg) : Injective (temp a t) := by
  intro p q e
  obtain ⟨eg, es, ez, ei⟩ := cell_inj e
  exact Step.unique eg es ez ei

/-- First scan, computing in place and writing scratch. -/
def compute (a : Src L) (t : Reg) : Scan L Bool where
  T := Step L
  src := Step.i
  old p := cell t p.g p.x p.z false
  dst := Step.next a
  new := temp a t
  bump _ := 0
  forward ei e := by
    obtain ⟨eg, ex, ez, _⟩ := cell_inj e
    exact Step.ext eg ex ez ei
  backward _ e := temp_injective a t e

/-- Second scan, for cleanup: in the direction of use,
erase scratch, back out carry, leave result intact. -/
def cleanup (a : Src L) (t : Reg) : Scan L Bool where
  T := Step L
  src := Step.i
  old p := cell t p.g (p.sum a) p.z false
  dst := Step.next a
  new := temp a t
  bump _ := 0
  forward ei e := by
    obtain ⟨eg, es, ez, _⟩ := cell_inj e
    exact Step.unique eg es ez ei
  backward _ e := temp_injective a t e

/-! ### Correctness of a sweep pair -/

/-- Addition x + d, carry-in i, result y, overflow j. -/
structure AddOK (M x d y : ℕ) (i j : Bool) : Prop where
  hx : x < M
  hd : d < M
  hy : y < M
  eqn : x + d + i.toNat = y + M * j.toNat

lemma low_nat (x : ℕ) : (low x).toNat = x % 2 := by
  unfold low
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> rfl

lemma nat_inj {i j : Bool} : i.toNat = j.toNat → i = j := by
  revert i j
  decide

section

variable {M x d y : ℕ} {i j : Bool}

lemma AddOK.zero (h : AddOK 1 x d y i j) : i = j := by
  obtain ⟨hx, hd, hy, e⟩ := h
  exact nat_inj (by omega)

lemma AddOK.peel (h : AddOK (2 * M) x d y i j) :
    low y = digitSum (low x) (low d) i ∧
    AddOK M (x / 2) (d / 2) (y / 2) (carry (low x) (low d) i) j := by
  have e := h.eqn
  rw [Nat.mul_assoc] at e
  have c := correct (low x) (low d) i
  rw [low_nat, low_nat] at c
  have := Bool.toNat_lt (digitSum (low x) (low d) i)
  have el : y % 2 = (digitSum (low x) (low d) i).toNat := by omega
  exact ⟨nat_inj ((low_nat y).trans el), Nat.div_lt_of_lt_mul h.hx,
    Nat.div_lt_of_lt_mul h.hd, Nat.div_lt_of_lt_mul h.hy, by omega⟩

/-- Realize the arithmetic with two compatible scans, recursively
constructing a temporary list of cells that works for both. -/
lemma routes (a : Src L) (t : Reg) {F : Gain → Prop} {k : Gain} (hk : F k)
    (n : ℕ) (f : Src L → ℕ) (z : ℕ)
    (h : AddOK (2 ^ n) x (f a) y i j) :
    ∃ mid : List (Data L), mid.length = n ∧
      (compute a t).Route F i k (cells t n f x z) mid j k ∧
      (cleanup a t).Route F i k (cells t n f y z) mid j k := by
  induction n generalizing x y i f z with
  | zero =>
    obtain rfl := h.zero
    exact ⟨[], rfl, .nil hk, .nil hk⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨e, h'⟩ := h.peel
    obtain ⟨mid, hm, hc, he⟩ := ih (fun a => f a / 2) (z / 2) h'
    let p : Step L := ⟨low ∘ f, low x, low z, i⟩
    rw [cells_succ, cells_succ, e]
    exact ⟨temp a t p :: mid, by rw [List.length_cons, hm],
      .flat (o := compute a t) p rfl hc, .flat (o := cleanup a t) p rfl he⟩

lemma wire_pair {a : Src L} {t : Reg} {u v u' v' : Bool → Plane}
    (h₁ : (compute a t).task .fwd r u v)
    (h₂ : (cleanup a t).task .rev r u' v')
    (s : Scene r) (f : Src L → ℕ) (z : ℕ) (h : AddOK r.s.M x (f a) y false j) :
    ∃ mid : Band r,
      s.wire r.s.b (s.left (band r t f x z) (u false)) (s.right mid (v j)) ∧
      s.wire r.s.b (s.right mid (v' j)) (s.left (band r t f y z) (u' false)) := by
  obtain ⟨ws, hw, hc, he⟩ := routes a t s.zone r.s.b f z h
  let mid : Band r := ⟨ws, hw⟩
  exact ⟨mid, (h₁ s.cut (band r t f x z) mid hc).fwd, (h₂ s.cut (band r t f y z) mid he).rev⟩

end

/-! ### Three ways to hook up an adder -/

variable (a : Src L) (t : Reg)

/-- Add; with specified timing as a function of carry-out. -/
def Task (duration : Bool → Setting → ℕ) : Contract (Run L) Unit Unit :=
  fun r u v =>
    ∀ (s : Scene r) (f : Src L → ℕ) (z : ℕ) {x y j},
      AddOK r.s.M x (f a) y false j →
      s.wire (duration j r.s)
        (s.left (band r t f x z) (u ())) (s.left (band r t f y z) (v ()))

theorem simple : Build Run.gates (Task a t (fun _ s => 2 * s.b)) := by
  refine ((compute a t).build.1.link (cleanup a t).build.2).select
    (fun _ => false) (fun _ _ _ => rfl) ?_
  rintro r u v ⟨_, hc, he⟩ s f z x y j h
  obtain ⟨_, p, q⟩ := wire_pair hc he s f z h
  exact (p.trans q).length (two_mul _).symm

theorem delayed (extra : Bool → Setting → ℕ)
    (h : ∀ j, Build Run.gates (Pad.Task L .right (extra j))) :
    Build Run.gates (Task a t (fun j s => 2 * s.b + extra j s)) := by
  refine ((compute a t).build.1.link
      ((Build.each h).link (cleanup a t).build.2)).select
    (fun _ => false) (fun _ _ _ => rfl) ?_
  rintro r u v ⟨_, hc, _, wait, he⟩ s f z x y j add
  obtain ⟨mid, p, q⟩ := wire_pair hc he s f z add
  exact ((p.trans (wait j s mid)).trans q).length (by dsimp only; omega)

/-- Add, while xoring carry-out onto a control tag. -/
def Switch : Contract (Run L) Bool Bool :=
  fun r u v =>
    ∀ (s : Scene r) (f : Src L → ℕ) (z : ℕ) (tag : Bool) {x y j},
      AddOK r.s.M x (f a) y false j →
      s.wire (2 * r.s.b)
        (s.left (band r t f x z) (u tag)) (s.left (band r t f y z) (v (tag ^^ j)))

theorem switch : Build Run.gates (Switch a t) := by
  -- Duplicate each scan, one copy per tag value. Permute at the join.
  have hp : Injective (fun tj : Bool × Bool => (tj.1 ^^ tj.2, tj.2)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    obtain ⟨e, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Bool.xor_left_inj.mp e) rfl
  have forward := (Build.par (fun _ : Bool => (compute a t).build.1)).route hp
  have back := Build.par (fun _ : Bool => (cleanup a t).build.2)
  refine (forward.link back).select
    (fun tag => (tag, false)) (fun _ _ h => (Prod.mk.inj h).1) ?_
  rintro r u v ⟨_, hc, he⟩ s f z tag x y j h
  obtain ⟨_, p, q⟩ := wire_pair (hc tag) (he (tag ^^ j)) s f z h
  exact (p.trans q).length (two_mul _).symm

end Adder

/-! ## Counter junction

Two inputs: false for beginning, true for returning from loop body.
Two outputs: false to body, true to exit.

On visit k, counter goes from -k to -(k+1), modulo M,
except that on the last visit we finish by restoring 0.

Add n-1 to the counter, xoring the carry-out onto the control bit:

  * k=0: no carry, false ↦ false;
  * `0<k<n`: carry, true ↦ false;
  * k=n: no carry, true ↦ true.

Finish by a second addition, depending on the resulting bit.
-/

@[expose] public section

namespace Counter

/-- Input tag for visit k. -/
def again (k : ℕ) := k != 0

/-- Output tag for visit k. -/
def leave (n k : ℕ) := k == n

/-- Value on entry. -/
def before (M k : ℕ) := if k = 0 then 0 else M - k

/-- Value on exit from the junction. -/
def after (M n k : ℕ) := if k = n then 0 else before M (k + 1)

lemma after_more (M : ℕ) {k n : ℕ} (h : k < n) : after M n k = before M (k + 1) :=
  ite_eq_right h.ne

lemma after_last (M n : ℕ) : after M n n = 0 := ite_eq_left rfl

lemma leave_more {k n : ℕ} (h : k < n) : leave n k = false :=
  beq_eq_false_iff_ne.mpr h.ne

lemma leave_last (n : ℕ) : leave n n = true := beq_self_eq_true _

variable (lane : Option L.Lane)

/-- ROM prerequisites. -/
structure Ready (M n : ℕ) (f : Src L → ℕ) : Prop where
  pos : 0 < n
  lt : n < M
  ahead : f (.ahead lane) = n - 1
  back : f (.back lane) = M - n
  one : f .one = 1

/-- Junction contract. -/
def Task : Contract (Run L) Bool Bool :=
  fun r u v =>
    ∀ (s : Scene r) (n : ℕ) (f : Src L → ℕ),
      Ready lane r.s.M n f →
      ∀ (ac k : ℕ), k ≤ n →
      s.wire (4 * r.s.b)
        (s.left (bank r f (before r.s.M k) ac) (u (again k)))
        (s.left (bank r f (after r.s.M n k) ac) (v (leave n k)))

open Adder

/-- Operand for second addition. -/
private def finish : Bool → Src L
  | false => .back lane
  | true => .one

private lemma small {M x d y : ℕ} (h : x + d = y) (hy : y < M) :
    AddOK M x d y false false :=
  ⟨by omega, by omega, hy, by rw [h]; rfl⟩

/-- The two additions appropriate to one visit; `mid` is the temporary
counter value between them. -/
private lemma steps {M n k : ℕ} {f : Src L → ℕ}
    (h : Ready lane M n f) (hk : k ≤ n) :
    ∃ mid c c',
      AddOK M (before M k) (f (.ahead lane)) mid false c ∧
      (again k ^^ c) = leave n k ∧
      AddOK M mid (f (finish lane (leave n k))) (after M n k) false c' := by
  obtain ⟨pos, lt, ahead, back, one⟩ := h
  rw [ahead]
  have nb : n - 1 < M := lt_of_le_of_lt (Nat.sub_le ..) lt
  rcases hk.lt_or_eq with hk' | rfl
  · rw [leave_more hk', after_more M hk', finish, back]
    refine ⟨n - (k + 1), again k, false, ?_, Bool.xor_self .., ?_⟩
    · cases k with
      | zero => exact small (Nat.zero_add _) nb
      | succ k =>
        refine ⟨show M - (k + 1) < M by omega, nb, lt_of_le_of_lt (Nat.sub_le ..) lt, ?_⟩
        change M - (k + 1) + (n - 1) = n - (k + 1 + 1) + M * 1
        omega
    · change AddOK _ _ _ (M - (k + 1)) _ _
      exact small (by omega) (by omega)
  · rw [leave_last, after_last, finish, one]
    have mb : M - 1 < M := by omega
    cases k with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ k =>
      refine ⟨M - 1, false, true, small ?_ mb, rfl, mb, by omega, by omega, ?_⟩
      · change M - (k + 1) + k = M - 1
        omega
      · change M - 1 + 1 = 0 + M * 1
        omega

theorem build : Build Run.gates (Task lane) := by
  refine (switch (.ahead lane) .count).seq ?_
  refine (Build.each (fun b => simple (finish lane b) .count)).post ?_
  intro r v w second u first s n f h ac k hk
  obtain ⟨mid, c, c', h₁, tag, h₂⟩ := steps lane h hk
  have p := first s f ac (again k) h₁
  rw [tag] at p
  exact (p.trans (second _ s f ac h₂)).length (by dsimp only; omega)

end Counter

/-! ## Dither -/

namespace Dither

open Adder

/-- Accumulator after k additions. -/
def val (s : Setting) (d k : ℕ) : ℕ := (k * d) % s.M

lemma val_zero (s : Setting) (d : ℕ) : val s d 0 = 0 := by
  rw [val, Nat.zero_mul, Nat.zero_mod]

private lemma val_lt (s : Setting) (d k : ℕ) : val s d k < s.M :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private lemma bit {n : ℕ} (h : n < 2) : ∃ b : Bool, n = b.toNat := by
  cases n with
  | zero => exact ⟨false, rfl⟩
  | succ n =>
    obtain rfl : n = 0 := by omega
    exact ⟨true, rfl⟩

/-- The prescribed delay flag is exactly the carry-out. -/
private lemma flag (s : Setting) {d : ℕ} (hd : d < s.M) (k : ℕ) :
    ∃ c, AddOK s.M (val s d k) d (val s d (k + 1)) false c ∧
      s.delay d k = c.toNat := by
  have hv := val_lt s d k
  obtain ⟨c, hc⟩ := bit (n := (val s d k + d) / s.M)
    (Nat.div_lt_of_lt_mul (by omega))
  refine ⟨c, ⟨hv, hd, val_lt .., ?_⟩, ?_⟩
  · have e : (val s d k + d) % s.M = val s d (k + 1) := by
      rw [val, val, Nat.mod_add_mod, Nat.succ_mul]
    rw [← e, ← hc, Nat.mod_add_div]
    rfl
  · have e : (k + 1) * d = val s d k + d + s.M * ((k * d) / s.M) := by
      rw [add_right_comm, val, Nat.mod_add_div, Nat.succ_mul]
    have hp : 0 < s.M := Nat.two_pow_pos _
    rw [Setting.delay, e, Nat.add_mul_div_left _ _ hp, Nat.add_sub_cancel, hc]

/-- Duration of an accumulator step: a base amount plus a possible
two-beat delay. With a counter junction this gives the desired timing
for the last part of an octet. -/
def duration (s : Setting) (d k : ℕ) : ℕ :=
  12 * s.b + 2 + (2 * s.delay d k) * s.beat

lemma fits (s : Setting) (d k : ℕ) :
    duration s d k + 4 * s.b = (2 + 2 * s.delay d k) * s.beat := by
  rw [Nat.add_mul, duration, Setting.beat]
  omega

/-- Accumulate and delay. -/
def Task (L : Layout) : Contract (Run L) Unit Unit :=
  fun r u v =>
    ∀ (s : Scene r) (f : Src L → ℕ) (ct d : ℕ),
      f .dither = d → d < r.s.M → ∀ k,
      s.wire (duration r.s d k)
        (s.left (bank r f ct (val r.s d k)) (u ()))
        (s.left (bank r f ct (val r.s d (k + 1))) (v ()))

private def extra : Bool → Setting → ℕ
  | false, s => 10 * s.b + 2
  | true, s => 26 * s.b + 4

theorem build (L : Layout) : Build Run.gates (Task L) := by
  have pads : ∀ j, Build Run.gates (Pad.Task L .right (extra j))
    | false => Pad.build L .right 4 2
    | true => Pad.build L .right 12 4
  refine (delayed .dither .acc extra pads).post ?_
  rintro r u v h s f ct d rfl hd k
  obtain ⟨c, ha, he⟩ := flag r.s hd k
  refine (h s f ct ha).length ?_
  rw [duration, he, Setting.beat]
  cases c <;> simp only [extra, Bool.toNat_false, Bool.toNat_true] <;> omega

private lemma add_neg {M x : ℕ} (hx : x < M) :
    ∃ c, AddOK M x (if x = 0 then 0 else M - x) 0 false c := by
  cases x with
  | zero => exact ⟨false, hx, hx, hx, rfl⟩
  | succ x =>
    change ∃ c, AddOK _ _ (M - (x + 1)) _ _ c
    refine ⟨true, hx, by omega, by omega, ?_⟩
    change (x + 1) + (M - (x + 1)) = 0 + M * 1
    omega

/-- Operand for resetting the accumulator. -/
def correction (s : Setting) (d n : ℕ) :=
  if val s d n = 0 then 0 else s.M - val s d n

/-- Reset step after the last junction; only the accumulator needs restoring. -/
def Reset (i : L.Lane) : Contract (Run L) Unit Unit :=
  fun r u v =>
    ∀ (s : Scene r) (f : Src L → ℕ) (d n : ℕ),
      f (.reset i) = correction r.s d n →
      s.wire (2 * r.s.b)
        (s.left (bank r f 0 (val r.s d n)) (u ()))
        (s.left (bank r f 0 0) (v ()))

theorem reset (i : L.Lane) : Build Run.gates (Reset i) := by
  refine (simple (.reset i) .acc).post ?_
  intro r u v h s f d n e
  have : ∃ c, AddOK r.s.M (val r.s d n) (f (.reset i)) 0 false c := by
    rw [e]
    exact add_neg (val_lt ..)
  obtain ⟨_, ha⟩ := this
  exact h s f 0 ha

end Dither

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine
