module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hardware

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Function

/-! ## Words of transitions -/

variable {X Y T U : Type}

/-- The word joins x to y by steps R. -/
def Steps (R : T → X → X → Prop) : List T → X → X → Prop
  | [], x, y => x = y
  | t :: ts, x, y => ∃ z, R t x z ∧ Steps R ts z y

namespace Steps

variable {R : T → X → X → Prop} {x y z : X} {l r : List T} {t : T}

theorem nil (x : X) : Steps R [] x x := rfl

theorem cons (h : R t x y) (h' : Steps R l y z) : Steps R (t :: l) x z :=
  ⟨y, h, h'⟩

theorem single (h : R t x y) : Steps R [t] x y := cons h (nil y)

theorem append (h : Steps R l x y) (h' : Steps R r y z) : Steps R (l ++ r) x z := by
  induction l generalizing x with
  | nil => exact (show x = y from h) ▸ h'
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := h
    exact cons a (ih b)

theorem split (h : Steps R (l ++ r) x z) : ∃ y, Steps R l x y ∧ Steps R r y z := by
  induction l generalizing x with
  | nil => exact ⟨_, nil x, h⟩
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := h
    obtain ⟨y, b₁, b₂⟩ := ih b
    exact ⟨y, cons a b₁, b₂⟩

theorem stays (h : ∀ a ∈ l, R a x x) : Steps R l x x := by
  induction l with
  | nil => exact nil _
  | cons _ _ ih =>
    obtain ⟨h, h'⟩ := List.forall_mem_cons.mp h
    exact cons h (ih h')

theorem iter (f : X → X) (step : ∀ {a p q}, R a p q → f p = q)
    (h : Steps R l x y) : (f^[l.length]) x = y := by
  induction l generalizing x with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := h
    rw [List.length_cons, iterate_succ_apply, step a]
    exact ih b

theorem flatMap {S : U → Y → Y → Prop} {f : X → Y} {g : T → List U}
    (step : ∀ {a p q}, R a p q → Steps S (g a) (f p) (f q))
    (h : Steps R l x y) : Steps S (l.flatMap g) (f x) (f y) := by
  induction l generalizing x with
  | nil => exact congrArg f h
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := h
    exact append (step a) (ih b)

theorem map {S : U → Y → Y → Prop} {f : X → Y} {g : T → U}
    (step : ∀ {a p q}, R a p q → S (g a) (f p) (f q))
    (h : Steps R l x y) : Steps S (l.map g) (f x) (f y) := by
  induction l generalizing x with
  | nil => exact congrArg f h
  | cons _ _ ih =>
    obtain ⟨_, a, b⟩ := h
    exact cons (step a) (ih b)

theorem ofFn {n : ℕ} (f : Fin (n+1) → T) (g : Fin (n+1) → X)
    (h : ∀ i : Fin n, R (f i.castSucc) (g i.castSucc) (g i.succ))
    (hy : R (f (.last _)) (g (.last _)) y) :
    Steps R (List.ofFn f) (g 0) y := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero]
    exact single hy
  | succ n ih =>
    rw [List.ofFn_succ]
    exact cons (h 0) (ih _ (fun i => g i.succ) (fun i => h i.succ) hy)

end Steps

lemma length_flat {f : X → List Y} {k} (h : ∀ x, (f x).length = k) (l : List X) :
    (l.flatMap f).length = l.length * k := by
  simp only [List.length_flatMap, h, List.map_const', List.sum_replicate]
  rfl

lemma length_flat_le {f : X → List Y} {k} (h : ∀ x, (f x).length ≤ k) (l : List X) :
    (l.flatMap f).length ≤ l.length * k := by
  rw [List.length_flatMap]
  refine (List.sum_le_sum (fun x _ => h x)).trans_eq ?_
  rw [List.map_const', List.sum_replicate]
  rfl

/-! ## Basic clocks -/

/-- A step in a traversal of the clock: read the current key and advance. -/
def turn (e : X → X) (key x y : X) : Prop := key = x ∧ e x = y

/-- A cyclic clock with distinguished first key and enumeration of the keys. -/
structure Drum (X : Type) where
  first : X
  next : Equiv.Perm X
  wheel : List X
  cycle : Steps (turn next) wheel first first
  full (x) : x ∈ wheel
  nodup : wheel.Nodup

namespace Drum

variable (a : Drum X)

theorem head : ∃ l, a.wheel = a.first :: l := by
  have h := a.cycle
  cases he : a.wheel with
  | nil =>
    have hm := a.full a.first
    rw [he] at hm
    exact (List.not_mem_nil hm).elim
  | cons x l =>
    rw [he] at h
    obtain ⟨_, ht, _⟩ := h
    exact ⟨l, congrArg (· :: l) ht.1⟩

include a in
theorem finite : Finite X :=
  Set.finite_univ_iff.mp (a.wheel.finite_toSet.subset fun x _ => a.full x)

theorem length : a.wheel.length = Nat.card X := by
  classical
  have := a.finite
  let := Fintype.ofFinite X
  have h : a.wheel.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (a.full x)
  rw [← List.toFinset_card_of_nodup a.nodup, h, Finset.card_univ, Nat.card_eq_fintype_card]

private theorem visit (x : X) :
    ∃ m n : ℕ, m+n = a.wheel.length ∧
      (a.next^[m]) a.first = x ∧ (a.next^[n]) x = a.first := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (a.full x)
  have hc := a.cycle
  rw [h] at *
  obtain ⟨z, hl, hr⟩ := hc.split
  obtain rfl : x = z := (Classical.choose_spec hr).1.1
  exact ⟨_, _, List.length_append.symm,
    hl.iter _ (fun h => h.2), hr.iter _ (fun h => h.2)⟩

theorem cyclic (x y : X) : ∃ n : ℕ, (a.next^[n]) x = y := by
  obtain ⟨_, k, _, _, h⟩ := a.visit x
  obtain ⟨m, _, _, h', _⟩ := a.visit y
  exact ⟨m+k, by rw [iterate_add_apply, h, h']⟩

theorem restores (x : X) : (a.next^[a.wheel.length]) x = x := by
  obtain ⟨m, n, l, h, k⟩ := a.visit x
  rw [← l, iterate_add_apply, k, h]

def fin (n : ℕ) [NeZero n] : Drum (Fin n) where
  first := 0
  next := finRotate n
  wheel := List.ofFn id
  cycle := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      exact Steps.ofFn _ id (fun i => ⟨rfl, finRotate_of_lt i.isLt⟩)
        ⟨rfl, finRotate_last⟩
  full i := List.mem_ofFn.mpr ⟨i, rfl⟩
  nodup := List.nodup_ofFn.mpr injective_id

def relabel (e : X ≃ Y) : Drum Y where
  first := e a.first
  next := (e.symm.trans a.next).trans e
  wheel := a.wheel.map e
  cycle := a.cycle.map fun {x p q} h => ⟨congrArg _ h.1,
    by change e (a.next (e.symm (e p))) = _; rw [e.symm_apply_apply, h.2]⟩
  full y := List.mem_map.mpr ⟨e.symm y, a.full _, e.apply_symm_apply y⟩
  nodup := a.nodup.map e.injective

variable (b : Drum Y)

open Classical in
def nextProd : Equiv.Perm (X × Y) where
  toFun p := (if b.next p.2 = b.first then a.next p.1 else p.1, b.next p.2)
  invFun p := (if p.2 = b.first then a.next.symm p.1 else p.1, b.next.symm p.2)
  left_inv
    | (x, y) => by
      simp only [Equiv.symm_apply_apply]
      split <;> simp only [Equiv.symm_apply_apply]
  right_inv
    | (x, y) => by
      simp only [Equiv.apply_symm_apply]
      split <;> simp only [Equiv.apply_symm_apply]

private theorem next_row (x : X) :
    Steps (turn (a.nextProd b)) (b.wheel.map (x, ·)) (x, b.first) (a.next x, b.first) := by
  have aux (l : List Y) (y : Y) (h : b.first ∉ l)
      (hr : Steps (turn b.next) (y :: l) y b.first) :
      Steps (turn (a.nextProd b)) ((y :: l).map (x, ·)) (x, y) (a.next x, b.first) := by
    induction l generalizing y with
    | nil =>
      obtain ⟨z, hz, hr⟩ := hr
      have e : b.next y = b.first := hz.2.trans hr
      refine Steps.single ⟨rfl, ?_⟩
      exact Prod.ext (ite_eq_left e) e
    | cons v l ih =>
      obtain ⟨z, hz, hr⟩ := hr
      obtain rfl : v = z := (Classical.choose_spec hr).1.1
      obtain ⟨h₁, h₂⟩ := not_or.mp (mt List.mem_cons.mpr h)
      refine Steps.cons ⟨rfl, ?_⟩ (ih _ h₂ hr)
      exact Prod.ext (ite_eq_right (fun e => h₁ (e.symm.trans hz.2))) hz.2
  obtain ⟨l, h⟩ := b.head
  have nd := b.nodup
  have hc := b.cycle
  rw [h] at *
  exact aux _ _ (List.nodup_cons.mp nd).1 hc

/-- Lexicographic wheel, with the usual carry. -/
def prod : Drum (X × Y) where
  first := (a.first, b.first)
  next := a.nextProd b
  wheel := a.wheel.flatMap fun x => b.wheel.map (x, ·)
  cycle := a.cycle.flatMap (f := (·, b.first)) (by
    rintro x p q ⟨rfl, rfl⟩
    exact a.next_row b x)
  full
    | (x, y) => List.mem_flatMap.mpr ⟨x, a.full x, List.mem_map.mpr ⟨y, b.full y, rfl⟩⟩
  nodup := List.pairwise_flatMap.mpr
    ⟨fun x _ => b.nodup.map (fun _ _ h => congrArg Prod.snd h),
     a.nodup.imp (by
       rintro x x' h z hz z' hz'
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz'
       exact fun e => h (congrArg Prod.fst e))⟩

end Drum

/-! ## Capacity budgets -/

/-- `N^k`. Written with small base to keep large exponents out of defeq. -/
def cap (n k : ℕ) : ℕ := resolution (k*n)

variable {n k j : ℕ}

namespace cap

lemma pow (n k : ℕ) : cap n k = resolution n ^ k := by
  unfold cap resolution
  rw [Nat.mul_comm k n, pow_mul]

lemma base (n : ℕ) : cap n 1 = resolution n := by rw [pow, pow_one]

lemma pos (n k : ℕ) : 0 < cap n k := pow_pos (by decide : 0 < (16:ℕ)) _

instance (n k : ℕ) : NeZero (cap n k) := ⟨(pos n k).ne'⟩

lemma mono (n : ℕ) (h : k ≤ j) : cap n k ≤ cap n j :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

lemma mul (n k j : ℕ) : cap n k * cap n j = cap n (k+j) := by
  rw [pow, pow, pow, pow_add]

end cap

/-- Very loose power budgets for sums and products. -/
structure Budget (n k x : ℕ) : Prop where
  two : 2 ≤ resolution n
  le : x ≤ cap n k

namespace Budget

variable {x y : ℕ}

theorem mono (h : Budget n k x) (hkj : k ≤ j) : Budget n j x :=
  ⟨h.two, h.le.trans (cap.mono n hkj)⟩

theorem mul (a : Budget n k x) (b : Budget n j y) : Budget n (k+j) (x*y) :=
  ⟨a.two, (cap.mul n k j) ▸ Nat.mul_le_mul a.le b.le⟩

theorem add (a : Budget n k x) (b : Budget n j y) : Budget n (max k j + 1) (x+y) := by
  constructor
  · exact a.two
  rw [← cap.mul, cap.base]
  apply le_trans _ (Nat.mul_le_mul_left _ a.two)
  rw [mul_two]
  exact Nat.add_le_add (a.mono (le_max_left ..)).le (b.mono (le_max_right ..)).le

end Budget

namespace Dial

/-- A chunk of a label or record, suitable for brute-force iteration on that
field alone (e.g., to build carries). -/
abbrev Chunk (n k : ℕ) := Fin (cap n k)

def small (n k : ℕ) : Drum (Chunk n k) := Drum.fin _

abbrev Outer (n : ℕ) := Chunk n 1
abbrev Block (n : ℕ) := Chunk n 1200
abbrev Tail (n : ℕ) := Chunk n 64

abbrev Page (n : ℕ) := Block n × Block n
abbrev Col (n : ℕ) := Page n × Tail n
abbrev Tag (n : ℕ) := Outer n
abbrev Row (n : ℕ) := Tag n × Outer n × Col n

abbrev High (n : ℕ) := Row n × Page n
abbrev Low (n : ℕ) := Outer n × Tail n
abbrev Reg (n : ℕ) := Chunk n 600

abbrev Label (n : ℕ) := High n × Low n

def outer (n : ℕ) : Drum (Outer n) := small n 1

def tail (n : ℕ) : Drum (Tail n) := small n 64

def page (n : ℕ) : Drum (Page n) :=
  (small n 1200).prod (small n 1200)

def col (n : ℕ) : Drum (Col n) :=
  (page n).prod (tail n)

def row (n : ℕ) : Drum (Row n) :=
  (outer n).prod ((outer n).prod (col n))

def clock (n : ℕ) : Drum (Outer n × Row n × Col n) :=
  (outer n).prod ((row n).prod (col n))

def label (n : ℕ) : (Outer n × Row n × Col n) ≃ Label n where
  toFun
    | (o, z, p, t) => ((z, p), o, t)
  invFun
    | ((z, p), o, t) => (o, z, p, t)

def dial (n : ℕ) : Drum (Label n) := (clock n).relabel (label n)

/-- Length of one outer block of labels. -/
def blockSize (n : ℕ) : ℕ := cap n 2466 * cap n 2464

/-- Gate scheduled (for n large) in outer number `3*n` (zero-based),
first row and first page. -/
def airTime (n : ℕ) : ℕ := (3*n) * blockSize n + cap n 10

abbrev ports (n : ℕ) : Exec.Ports where
  High := High n
  Low := Low n
  Reg := Reg n
  gate := ((dial n).next^[airTime n]) (dial n).first

section
variable (n : ℕ)

theorem card_chunk (k : ℕ) : Nat.card (Chunk n k) = cap n k :=
  Nat.card_fin _

theorem card_page : Nat.card (Page n) = cap n 2400 := by
  rw [Nat.card_prod, card_chunk, cap.mul]

theorem card_col : Nat.card (Col n) = cap n 2464 := by
  rw [Nat.card_prod, card_page, card_chunk, cap.mul]

theorem card_row : Nat.card (Row n) = cap n 2466 := by
  rw [Nat.card_prod, Nat.card_prod, card_col, card_chunk, cap.mul, cap.mul]

theorem card_low : Nat.card (Low n) = cap n 65 := by
  rw [Nat.card_prod, card_chunk, card_chunk, cap.mul]

theorem card_label : Nat.card (Label n) = cap n 4931 := by
  rw [Nat.card_prod, Nat.card_prod, card_row, card_page, card_low, cap.mul, cap.mul]

theorem length_col : (col n).wheel.length = cap n 2464 :=
  (col n).length.trans (card_col n)

theorem length_row : (row n).wheel.length = cap n 2466 :=
  (row n).length.trans (card_row n)

theorem length_outer : (outer n).wheel.length = resolution n :=
  (outer n).length.trans ((card_chunk n 1).trans (cap.base _))

theorem length_tail : (tail n).wheel.length = cap n 64 :=
  (tail n).length.trans (card_chunk n 64)

end
end Dial

/-! ## Record layout independence -/

/-- Which bits an encoding can use. `free`: unrestricted; tensor product:
either factor (so each bit depends on just one field, at any nesting). -/
def Wires (X : Type) := (X → Bool) → Prop

def free : Wires X := fun _ => True

def Wires.pair (a : Wires X) (b : Wires Y) : Wires (X × Y) := fun f =>
  (∃ g, a g ∧ f = g ∘ Prod.fst) ∨ (∃ h, b h ∧ f = h ∘ Prod.snd)

scoped infixr:35 " ×ᵥ " => Wires.pair

/-- The map respects separation: each output signal must be a valid
input signal. -/
def Sends (a : Wires X) (b : Wires Y) (f : X → Y) : Prop :=
  ∀ g, b g → a (g ∘ f)

namespace Sends

variable {Z : Type} {a : Wires X} {b : Wires Y} {c : Wires Z}

theorem id : Sends a a id := fun _ h => h

theorem any {f : X → Y} : Sends free b f := fun _ _ => trivial

theorem comp {g : Y → Z} {f : X → Y} (hg : Sends b c g) (hf : Sends a b f) :
    Sends a c (g ∘ f) :=
  fun _ h => hf _ (hg _ h)

theorem pair {f : X → Y} {g : X → Z} (hf : Sends a b f) (hg : Sends a c g) :
    Sends a (b ×ᵥ c) (fun x => (f x, g x)) := by
  rintro h (⟨_, ha, rfl⟩ | ⟨_, hb, rfl⟩)
  · exact hf _ ha
  · exact hg _ hb

theorem fst {f : X → Y × Z} (hf : Sends a (b ×ᵥ c) f) :
    Sends a b (fun x => (f x).1) :=
  fun g h => hf _ (.inl ⟨g, h, rfl⟩)

theorem snd {f : X → Y × Z} (hf : Sends a (b ×ᵥ c) f) :
    Sends a c (fun x => (f x).2) :=
  fun g h => hf _ (.inr ⟨g, h, rfl⟩)

end Sends

/-! ## Interface to programming -/

namespace Dial

def pageW : Wires (Page n) := free ×ᵥ free
def colW : Wires (Col n) := pageW ×ᵥ free
def rowW : Wires (Row n) := free ×ᵥ free ×ᵥ colW
def highW : Wires (High n) := rowW ×ᵥ pageW
def lowW : Wires (Low n) := free ×ᵥ free

end Dial

open Dial Exec Set Metric

variable {d : ℕ}

/-- Parameters and slot alphabet for one resolution, used with our
fixed port layout. -/
structure Stock (d : ℕ) where
  n : ℕ
  C : ℕ
  req : Problem d
  lanes : Lanes d
  Tok : Type
  radius : ℝ
  slot : Tok → Slot d
  air : Tok

/-- Logical location: work (none), white (some none),
or target of a particular port. -/
abbrev Zone (p : Problem d) := Option (Option ↥p.doors)

namespace Stock

variable (s : Stock d)

abbrev cfg : Config d where
  toPorts := ports s.n
  n := s.n
  C := s.C
  req := s.req
  radius := s.radius
  lanes := s.lanes
  Tok := s.Tok
  slot := s.slot
  air := s.air

abbrev Aux := Tag s.n × (Color s.n × Zone s.req)
abbrev Bank := Low s.n × (Reg s.n × s.cfg.Bin) × (Option s.Tok × s.Aux)

/-- Record layout: high and low label fields, register and lane,
cache, scratch, color, zone. -/
abbrev Record := High s.n × s.Bank

/-- Allow record encoding in bits, each depending on just one
chunk (treat even the color as one chunk for this purpose). -/
def wires : Wires s.Record :=
  highW ×ᵥ lowW ×ᵥ (free ×ᵥ free) ×ᵥ free ×ᵥ free ×ᵥ free ×ᵥ free

def work (x : s.Record) : Prop := x.2.2.2.2.2.2 = none

/-- Record for a dock (lane in a chamber). -/
def bay (c : s.cfg.Chamber) (b : s.cfg.Bin) : s.Record :=
  (c.1, 0, (0, b), none, 0, c.2, some none)

/-- A token can be used anywhere within our own part of the
program, including wraparound the external request. -/
def internal (t : s.Tok) : Prop := t ≠ s.air ∧ s.req.q.wrap ∈ s.slot t

/-- One-slot passage from placement f to g. -/
def fits (D : Set (PC d)) (t : s.Tok) (f g : Aut d) : Prop :=
  ∃ v ∈ s.slot t, Convex ℝ v.K ∧ MapsTo f D (interior v.K) ∧ f.trans v.G = g

/-- One-slot passage with known distortion bound on entering placement. -/
def motion (D : Set (PC d)) (A : ℝ) (t : s.Tok) (f g : Aut d) : Prop :=
  IsAffineBound A f ∧ s.fits D t f g

abbrev tight := s.motion s.cfg.room (s.cfg.N ^ 7)⁻¹

abbrev sealed := Steps s.tight

/-- Motion from the sending side's data, on the (smaller)
sending band rather than the whole room but with higher cost
allowance. Used both directions of the link. -/
abbrev send (i : s.cfg.Port) :=
  Steps (s.motion (i.val.band s.cfg.M false) (s.cfg.M ^ 2))

def gathers (ts : List s.Tok) (l : List (Slot d)) : Prop :=
  ts.Forall₂ (fun t S => t ≠ s.air ∧ S ⊆ s.slot t) l

end Stock

structure Gap (s : Stock d) where
  /-- Before interruption: prologue then left external slots. -/
  pre : List s.Tok
  left : List s.Tok
  /-- After interruption: right external slots then epilogue. -/
  right : List s.Tok
  post : List s.Tok

variable {s : Stock d}

abbrev Gap.send (g : Gap s) : List s.Tok := g.pre ++ g.left
abbrev Gap.recv (g : Gap s) : List s.Tok := g.right ++ g.post

structure Gap.Valid (g : Gap s) (target : s.cfg.Port → Aut d) : Prop where
  air : s.req.q.air ⊆ s.slot s.air
  left : s.gathers g.left s.req.q.left
  right : s.gathers g.right s.req.q.right
  pre : ∀ t ∈ g.pre, s.internal t
  post : ∀ t ∈ g.post, s.internal t
  short : g.send.length + g.recv.length ≤ resolution s.n
  send (i) : s.send i g.send (target i) (i.val.model s.cfg.M false)
  recv (i) : s.send i g.recv (i.val.ghost.G.trans (i.val.model s.cfg.M true)) (target i)

/-- Digital memory, with slots for exposures and excursion. -/
structure Bench (s : Stock d) extends Gap s where
  place : s.Record → Aut d
  plan : TickPlan s.cfg
  rest : s.Tok
  /-- Bridgeheads for links. -/
  target : s.cfg.Port ↪ s.Record

def Bench.idles (b : Bench s) (t : s.Tok) : Prop :=
  ∀ x, s.work x → s.tight t (b.place x) (b.place x)

/-- Our two halves meet at this interface. A valid bench gives
* arbitrary masked-pattern swaps in memory (via the `Wires` API),
* ticks based at `bay` records,
* link paths from target records,
with room, waiting and slot allowances as needed for assembly.
-/
structure Live (b : Bench s) : Prop extends b.toGap.Valid (fun i => b.place (b.target i)) where
  config : s.cfg.Valid
  resolution_lb : 16+8*s.n ≤ resolution s.n
  alphabet : Nat.card s.Tok + 2 ≤ resolution s.n
  lanes : s.lanes.w + 1 ≤ resolution s.n

  size (x) : Tight s.cfg.N (b.place x)
  placement (x) : IsPlacement s.cfg.M (b.place x)
  offset (x z) : b.place x z = b.place x 0 + s.cfg.M⁻¹ • z
  room (x) : MapsTo (b.place x) s.cfg.room (ball 0 s.radius)
  separate : Pairwise (fun x y => Disjoint
    (b.place x '' s.cfg.room) (b.place y '' s.cfg.room))

  swap : ∀ {X Y : Type} [DecidableEq X] {f : X × Y → s.Record},
    Sends (free ×ᵥ free) s.wires f → Injective f →
    ∀ a a' : X, ∃ ts : List s.Tok, ts.length ≤ resolution s.n ∧
      (∀ t ∈ ts, s.internal t) ∧ ∀ x y, s.sealed ts
        (b.place (f (x, y))) (b.place (f (Equiv.swap a a' x, y)))

  rest : s.internal b.rest
  pause (x) : s.tight b.rest (b.place x) (b.place x)

  plan : b.plan.Valid
  shots : ∀ t, ∀ shot ∈ b.plan.shots t, s.internal shot.token ∧ b.idles shot.token
  dock (c i) : b.plan.dock c i = b.place (s.bay c i)

  ports : Finite s.cfg.Port
  port_count : Nat.card s.cfg.Port ≤ resolution s.n
  band (i : s.cfg.Port) : i.val.band s.cfg.M false ⊆ s.cfg.room
  target (i) : ¬ s.work (b.target i)
  idles : ∀ t ∈ b.send ++ [s.air] ++ b.recv, b.idles t

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
