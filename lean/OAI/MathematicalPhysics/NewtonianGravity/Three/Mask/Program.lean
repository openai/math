module

public import Mathlib.Algebra.Notation.Indicator
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Recurrent
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Digital programs with emission

Block CG. We emulate a logical program by compiling it into a cyclic
program of *local gates* (pulses), each of which reads/writes a bounded
number of bits and emits one symbol (possibly blank!) for the analogue
dynamics. We do this by layers. All intermediate programs, including
the actual bottom program, consist of pulses.

* `Recurrent` (`CL.Recurrent`): the logical program. One reversible step, arbitrary
  (uniform NC) complexity.
* `Pulse`, `Program`: the pulse primitive and machine.
* `Mealy`: interface common to both. The memory is arranged in K equal
  segments so we can talk about support of the Hamiltonian errors.

There is one state *before* each step; it determines both the emission
and the successor state.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC

variable {K m d : ℕ} {A ι : Type}

/-! ## Segmenting the memory -/

/-- Segment number of a valid bit. -/
def seg {j : ℕ} (h : j < K * m) : Fin K :=
  ⟨j / m, Nat.div_lt_of_lt_mul ((mul_comm K m) ▸ h)⟩

/-- Agreement on selected segments. -/
def Agrees (m : ℕ) (s : Finset (Fin K)) (x y : ℕ) : Prop :=
  ∀ ⦃j : ℕ⦄ (h : j < K * m), seg h ∈ s → x.testBit j = y.testBit j

namespace Agrees
variable {s t : Finset (Fin K)} {x y z : ℕ}

theorem refl (m) (s : Finset (Fin K)) (x) : Agrees m s x x :=
  fun _ _ _ => rfl

theorem symm (h : Agrees m s x y) : Agrees m s y x :=
  fun _ hj hs => (h hj hs).symm

theorem trans (h₁ : Agrees m s x y) (h₂ : Agrees m s y z) : Agrees m s x z :=
  fun _ hj hs => (h₁ hj hs).trans (h₂ hj hs)

theorem mono (h : Agrees m s x y) (ht : t ⊆ s) : Agrees m t x y :=
  fun _ hj hs => h hj (ht hs)

theorem left (h : Agrees m (s ∪ t) x y) : Agrees m s x y :=
  h.mono Finset.subset_union_left

theorem right (h : Agrees m (s ∪ t) x y) : Agrees m t x y :=
  h.mono Finset.subset_union_right

theorem union (h : Agrees m s x y) (h' : Agrees m t x y) : Agrees m (s ∪ t) x y :=
  fun _ hj hs => (Finset.mem_union.mp hs).elim (h hj) (h' hj)

theorem eq (h : Agrees m (Finset.univ : Finset (Fin K)) x y)
    (hx : x.size ≤ K * m) (hy : y.size ≤ K * m) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rcases lt_or_ge j (K * m) with hj | hj
  · exact h hj (Finset.mem_univ _)
  · exact (testBit_of_size_le (hx.trans hj)).trans (testBit_of_size_le (hy.trans hj)).symm

end Agrees

/-- On valid memories, depends only on selected segments. -/
def Depends {E : Sort*} (m : ℕ) (s : Finset (Fin K)) (f : ℕ → E) : Prop :=
  ∀ ⦃x y : ℕ⦄, x.size ≤ K * m → y.size ≤ K * m → Agrees m s x y → f x = f y

/-! ## Machines -/

/-- Public pointer, private memory. -/
abbrev State := ℕ × ℕ

/-- A cyclic machine. The pointer increments mod length. -/
structure Mealy (K : ℕ) (A : Type) where
  width : ℕ
  len : ℕ
  fwd : State → ℕ
  /-- Inverse of fwd at the *same pointer*. -/
  bwd : State → ℕ
  emit : State → A
  /-- Dependency segments, in addition to the segment being queried. -/
  dep : ℕ → Finset (Fin K)

namespace Mealy
variable (M : Mealy K A)

abbrev cap : ℕ := K * M.width

def Valid (s : State) : Prop := s.1 < M.len ∧ s.2.size ≤ M.cap

def inc (p : ℕ) : ℕ := if p + 1 < M.len then p + 1 else 0

def dec (p : ℕ) : ℕ := if p = 0 then M.len - 1 else p - 1

def step (s : State) : State := (M.inc s.1, M.fwd s)

def back (s : State) : State := (M.dec s.1, M.bwd (M.dec s.1, s.2))

/-- Well-formed; locality parameter D. -/
structure OK (D : ℕ) : Prop where
  pos : 0 < M.len
  size_fwd : ∀ ⦃s⦄, M.Valid s → (M.fwd s).size ≤ M.cap
  size_bwd : ∀ ⦃s⦄, M.Valid s → (M.bwd s).size ≤ M.cap
  bwd_fwd : ∀ ⦃s⦄, M.Valid s → M.bwd (s.1, M.fwd s) = s.2
  fwd_bwd : ∀ ⦃s⦄, M.Valid s → M.fwd (s.1, M.bwd s) = s.2
  card_dep : ∀ ⦃p⦄, p < M.len → (M.dep p).card ≤ D
  emit_dep : ∀ ⦃p⦄, p < M.len → Depends M.width (M.dep p) (fun x => M.emit (p, x))
  fwd_dep : ∀ ⦃p⦄, p < M.len → ∀ ⦃x y : ℕ⦄, x.size ≤ M.cap → y.size ≤ M.cap →
    ∀ ⦃s⦄, Agrees M.width (M.dep p ∪ s) x y → Agrees M.width s (M.fwd (p, x)) (M.fwd (p, y))
  bwd_dep : ∀ ⦃p⦄, p < M.len → ∀ ⦃x y : ℕ⦄, x.size ≤ M.cap → y.size ≤ M.cap →
    ∀ ⦃s⦄, Agrees M.width (M.dep p ∪ s) x y → Agrees M.width s (M.bwd (p, x)) (M.bwd (p, y))

variable {M} {p : ℕ}

theorem inc_lt (hp : p < M.len) : M.inc p < M.len := by
  rw [inc]; split
  · assumption
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp

theorem dec_lt (hp : p < M.len) : M.dec p < M.len := by
  rw [dec]; split <;> omega

theorem inc_dec (hp : p < M.len) : M.inc (M.dec p) = p := by
  unfold inc dec; split <;> split <;> omega

theorem dec_inc (hp : p < M.len) : M.dec (M.inc p) = p := by
  unfold dec inc; split <;> split <;> omega

namespace OK
variable {D : ℕ} {s : State} (h : M.OK D)
include h

theorem step (hs : M.Valid s) : M.Valid (M.step s) :=
  ⟨inc_lt hs.1, h.size_fwd hs⟩

theorem back (hs : M.Valid s) : M.Valid (M.back s) :=
  ⟨dec_lt hs.1, h.size_bwd ⟨dec_lt hs.1, hs.2⟩⟩

theorem back_step (hs : M.Valid s) : M.back (M.step s) = s := by
  dsimp only [Mealy.back, Mealy.step]
  rw [dec_inc hs.1, h.bwd_fwd hs]

theorem step_back (hs : M.Valid s) : M.step (M.back s) = s := by
  have hs' : M.Valid (M.dec s.1, s.2) := ⟨dec_lt hs.1, hs.2⟩
  dsimp only [Mealy.back, Mealy.step]
  rw [inc_dec hs.1, h.fwd_bwd hs']

end OK
end Mealy

/-- Quasipolynomial pointer cycle; NC operations (on and off the valid states). -/
structure Mealy.Easy [Encode A] (C : Ctx ι) (M : ι → Mealy K A) : Prop where
  width : Runs .nc C (fun i => (M i).width)
  small : C.Poly (fun i => (M i).width)
  len : Runs .nc C (fun i => (M i).len)
  short : Polylog C.l C.n (fun i => (M i).len.size)
  fwd : Access C (fun i => (M i).fwd)
  bwd : Access C (fun i => (M i).bwd)
  emit : Access C (fun i => (M i).emit)
  dep : ∀ j, Access C (fun i p => j ∈ (M i).dep p)

/-! ## Top layer -/

namespace Recurrent
variable (R : Recurrent A)

def toMealy (K m : ℕ) : Mealy K A where
  width := m
  len := 1
  fwd s := R.fwd s.2
  bwd s := R.bwd s.2
  emit s := R.emit s.2
  dep _ := Finset.univ

variable {R} in
theorem OK.toMealy (h : R.OK (K * m)) : (R.toMealy K m).OK K where
  pos := Nat.zero_lt_one
  size_fwd _ hs := h.size_fwd hs.2
  size_bwd _ hs := h.size_bwd hs.2
  bwd_fwd _ hs := h.bwd_fwd hs.2
  fwd_bwd _ hs := h.fwd_bwd hs.2
  card_dep _ _ := le_of_eq (Finset.card_univ.trans (Fintype.card_fin _))
  emit_dep _ _ _ _ hx hy he := congrArg R.emit (he.eq hx hy)
  fwd_dep _ _ _ _ hx hy _ he := by rw [he.left.eq hx hy]; exact Agrees.refl ..
  bwd_dep _ _ _ _ hx hy _ he := by rw [he.left.eq hx hy]; exact Agrees.refl ..

end Recurrent

/-! ## Local gates -/

abbrev Bits (d : ℕ) := Fin d → Bool

/-- One local permutation gate with emission on input bits. -/
structure Pulse (d : ℕ) (A : Type) where
  addr : Fin d → ℕ
  gate : Equiv.Perm (Bits d)
  emit : Bits d → A

namespace Pulse
variable (g : Pulse d A) {cap : ℕ}

structure OK (cap : ℕ) : Prop where
  inj : Function.Injective g.addr
  lt : ∀ i, g.addr i < cap

def skip (d : ℕ) (a : A) : Pulse d A where
  addr := Fin.val
  gate := Equiv.refl _
  emit _ := a

theorem ok_skip (h : d ≤ cap) (a : A) : (skip d a).OK cap where
  inj _ _ := Fin.ext
  lt i := lt_of_lt_of_le i.isLt h

def read (x : ℕ) : Bits d := fun i => x.testBit (g.addr i)

def cmd (x : ℕ) : A := g.emit (g.read x)

def bound : ℕ := Finset.univ.sup fun i => (g.addr i).succ

def writeBits (x : ℕ) (b : Bits d) (j : ℕ) : Bool :=
  if ∃ i, g.addr i = j then decide (∃ i, g.addr i = j ∧ b i = true) else x.testBit j

def write (x : ℕ) (b : Bits d) : ℕ := bits (max g.bound x.size) (g.writeBits x b)

def fwd (x : ℕ) := g.write x (g.gate (g.read x))

def bwd (x : ℕ) := g.write x (g.gate.symm (g.read x))

/-- Segments touched by the gate. -/
def dep (K m : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun j => ∃ i, g.addr i / m = j.val

theorem mem_dep (i : Fin d) (hi : g.addr i < K * m) : seg hi ∈ g.dep K m :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩

theorem lt_bound (i : Fin d) : g.addr i < g.bound :=
  Finset.le_sup (f := fun j => (g.addr j).succ) (Finset.mem_univ i)

theorem size_write (x : ℕ) (b : Bits d) :
    (g.write x b).size ≤ max g.bound x.size := size_bits ..

theorem testBit_write (x : ℕ) (b : Bits d) (j : ℕ) :
    (g.write x b).testBit j = g.writeBits x b j := by
  rw [write, testBit_bits]
  split
  · rfl
  · rename_i hj
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp (le_of_not_gt hj)
    have hbad : ¬ ∃ i, g.addr i = j := by
      rintro ⟨i, rfl⟩
      exact (g.lt_bound i).not_ge h₁
    rw [writeBits, ite_eq_right hbad, testBit_of_size_le h₂]

theorem write_other (x : ℕ) (b : Bits d) {j : ℕ} (hj : ∀ i, g.addr i ≠ j) :
    (g.write x b).testBit j = x.testBit j := by
  rw [testBit_write, writeBits, ite_eq_right (not_exists.mpr hj)]

theorem write_write (x : ℕ) (b c : Bits d) : g.write (g.write x b) c = g.write x c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_write, testBit_write, writeBits, writeBits]
  split
  · rfl
  · rename_i hj
    exact g.write_other _ _ (not_exists.mp hj)

theorem write_read (x : ℕ) : g.write x (g.read x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_write, writeBits]
  split
  · rename_i hj
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨i, rfl, h⟩; exact h
    · obtain ⟨i, rfl⟩ := hj
      exact fun h => ⟨i, rfl, h⟩
  · rfl

theorem agrees_write (b : Bits d) {s : Finset (Fin K)} {x y : ℕ}
    (he : Agrees m s x y) : Agrees m s (g.write x b) (g.write y b) := by
  intro j hj hs
  rw [testBit_write, testBit_write, writeBits, writeBits, he hj hs]

theorem fwd_skip (d : ℕ) (a : A) (x : ℕ) : (skip d a).fwd x = x :=
  (skip d a).write_read x

namespace OK
variable {g}

theorem bound (h : g.OK cap) : g.bound ≤ cap :=
  Finset.sup_le (fun i _ => h.lt i)

theorem size_write (h : g.OK cap) {x : ℕ} (hx : x.size ≤ cap) (b : Bits d) :
    (g.write x b).size ≤ cap :=
  (g.size_write x b).trans (max_le h.bound hx)

theorem size_fwd (h : g.OK cap) {x : ℕ} (hx : x.size ≤ cap) : (g.fwd x).size ≤ cap :=
  h.size_write hx _

theorem size_bwd (h : g.OK cap) {x : ℕ} (hx : x.size ≤ cap) : (g.bwd x).size ≤ cap :=
  h.size_write hx _

theorem write_addr (h : g.OK cap) (x : ℕ) (b : Bits d) (i : Fin d) :
    (g.write x b).testBit (g.addr i) = b i := by
  rw [testBit_write, writeBits, ite_eq_left ⟨i, rfl⟩, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨fun ⟨_, he, ht⟩ => h.inj he ▸ ht, fun ht => ⟨i, rfl, ht⟩⟩

theorem read_write (h : g.OK cap) (x : ℕ) (b : Bits d) : g.read (g.write x b) = b :=
  funext (h.write_addr x b)

theorem bwd_fwd (h : g.OK cap) (x : ℕ) : g.bwd (g.fwd x) = x := by
  rw [bwd, fwd, h.read_write, Equiv.symm_apply_apply, write_write, write_read]

theorem fwd_bwd (h : g.OK cap) (x : ℕ) : g.fwd (g.bwd x) = x := by
  rw [fwd, bwd, h.read_write, Equiv.apply_symm_apply, write_write, write_read]

theorem card_dep (h : g.OK (K * m)) : (g.dep K m).card ≤ d := by
  let f := fun i => seg (h.lt i)
  have hs : g.dep K m ⊆ Finset.univ.image f := by
    intro j hj
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext hi⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans
    (le_of_eq (Finset.card_univ.trans (Fintype.card_fin _))))

theorem read_eq (h : g.OK (K * m)) {x y : ℕ} (he : Agrees m (g.dep K m) x y) :
    g.read x = g.read y :=
  funext (fun i => he (h.lt i) (g.mem_dep i _))

theorem agrees_fwd (h : g.OK (K * m)) {s} {x y : ℕ} (he : Agrees m (g.dep K m ∪ s) x y) :
    Agrees m s (g.fwd x) (g.fwd y) := by
  rw [fwd, fwd, h.read_eq he.left]
  exact g.agrees_write _ he.right

theorem agrees_bwd (h : g.OK (K * m)) {s} {x y : ℕ} (he : Agrees m (g.dep K m ∪ s) x y) :
    Agrees m s (g.bwd x) (g.bwd y) := by
  rw [bwd, bwd, h.read_eq he.left]
  exact g.agrees_write _ he.right

end OK

/-- Finite truth-table part of a pulse. -/
abbrev Table (d : ℕ) (A : Type) := (Bits d → Bits d) × (Bits d → A)

def key [Finite A] (g : Pulse d A) : Fin (Nat.card (Table d A)) :=
  Finite.equivFin (Table d A) (g.gate, g.emit)

def tuple [Finite A] (g : Pulse d A) := (List.ofFn g.addr, g.key)

theorem tuple_injective [Finite A] : Function.Injective (tuple (d := d) (A := A)) := by
  rintro ⟨a, p, f⟩ ⟨b, q, h⟩ e
  obtain ⟨ea, et⟩ := Prod.mk.inj e
  obtain rfl : a = b := List.ofFn_injective ea
  obtain ⟨ep, ef⟩ := Prod.mk.inj ((Finite.equivFin _).injective et)
  obtain rfl : p = q := Equiv.ext (congrFun ep)
  obtain rfl : f = h := ef
  rfl

instance [Finite A] : Encode (Pulse d A) := .via tuple tuple_injective

end Pulse

/-! ## Pulse programs -/

structure Program (d : ℕ) (A : Type) where
  code : List (Pulse d A)

namespace Program
variable (P : Program d A)

def len := P.code.length

def pulse (blank : A) (p : ℕ) : Pulse d A :=
  P.code[p]?.getD (.skip d blank)

structure OK (cap : ℕ) : Prop where
  pos : 0 < P.len
  all : ∀ g ∈ P.code, g.OK cap

structure Easy [Finite A] (C : Ctx ι) (P : ι → Program d A) : Prop where
  index : Index .nc C (fun i => (P i).code)
  short : Polylog C.l C.n (fun i => (P i).len.size)

def toMealy (K m : ℕ) (blank : A) : Mealy K A where
  width := m
  len := P.len
  fwd s := (P.pulse blank s.1).fwd s.2
  bwd s := (P.pulse blank s.1).bwd s.2
  emit s := (P.pulse blank s.1).cmd s.2
  dep p := (P.pulse blank p).dep K m

variable {P} {p cap : ℕ}

theorem pulse_eq (blank : A) (hp : p < P.len) : P.pulse blank p = P.code[p]'hp := by
  rw [pulse, List.getElem?_eq_getElem hp]
  rfl

theorem OK.pulse (h : P.OK cap) (blank : A) (hp : p < P.len) :
    (P.pulse blank p).OK cap := by
  rw [pulse_eq blank hp]
  exact h.all _ (List.getElem_mem _)

theorem OK.toMealy (h : P.OK (K * m)) (blank : A) : (P.toMealy K m blank).OK d where
  pos := h.pos
  size_fwd _ hs := (h.pulse blank hs.1).size_fwd hs.2
  size_bwd _ hs := (h.pulse blank hs.1).size_bwd hs.2
  bwd_fwd _ hs := (h.pulse blank hs.1).bwd_fwd _
  fwd_bwd _ hs := (h.pulse blank hs.1).fwd_bwd _
  card_dep _ hp := (h.pulse blank hp).card_dep
  emit_dep p hp _ _ _ _ he :=
    congrArg (P.pulse blank p).emit ((h.pulse blank hp).read_eq he)
  fwd_dep _ hp _ _ _ _ _ he := (h.pulse blank hp).agrees_fwd he
  bwd_dep _ hp _ _ _ _ _ he := (h.pulse blank hp).agrees_bwd he

end Program

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

/-!
## Segment-sparse functions

Additive dependence on small sets of segments, for the localization step
in Block CF and its propagation through iterated masking in Block CG.
Basic closure under linear/bilinear operations; projection by Möbius
inversion (mixed differences).

Everything here is finite algebra. No bounds on individual summands are
needed for the cancellation. In the analysis of errors outside this class,
even exponential constants in the segment count are harmless, as this count
is fixed in the large-size asymptotics.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

variable {K m w : ℕ} {s t : Finset (Fin K)}

section
variable {E F : Sort*} {f : ℕ → E}

theorem Depends.const (m) (s : Finset (Fin K)) (a : E) :
    Depends m s (fun _ => a) :=
  fun _ _ _ _ _ => rfl

theorem Depends.mono (h : Depends m s f) (hst : s ⊆ t) : Depends m t f :=
  fun _ _ hx hy he => h hx hy (he.mono hst)

theorem Depends.post (h : Depends m s f) (p : E → F) :
    Depends m s (fun x => p (f x)) :=
  fun _ _ hx hy he => congrArg p (h hx hy he)

theorem Depends.bi {G : Sort*} {g : ℕ → F} (hf : Depends m s f)
    (hg : Depends m t g) (p : E → F → G) :
    Depends m (s ∪ t) (fun x => p (f x) (g x)) :=
  fun _ _ hx hy he => congr (congrArg p (hf hx hy he.left)) (hg hx hy he.right)

end

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable {f g : ℕ → E}

/-- Function of memory which is a sum of functions of ≤ w segments
(on valid inputs). -/
inductive Sparse (K m w : ℕ) {E : Type*} [AddCommGroup E] : (ℕ → E) → Prop where
  | atom {f : ℕ → E} (s : Finset (Fin K)) (hs : s.card ≤ w) (h : Depends m s f) :
    Sparse K m w f
  | add {f g : ℕ → E} : Sparse K m w f → Sparse K m w g →
    Sparse K m w (fun x => f x + g x)

namespace Sparse

theorem mono {v : ℕ} (h : Sparse K m w f) (hw : w ≤ v) : Sparse K m v f := by
  induction h with
  | atom s hs h => exact .atom s (hs.trans hw) h
  | add _ _ hf hg => exact .add hf hg

theorem const (K m w) (a : E) : Sparse K m w (fun _ => a) :=
  .atom ∅ (Nat.zero_le w) (.const ..)

theorem trivial (K m) (f : ℕ → E) : Sparse K m K f :=
  .atom Finset.univ (Finset.card_univ.trans (Fintype.card_fin _)).le
    (fun _ _ hx hy he => congrArg f (he.eq hx hy))

theorem congr (hf : Sparse K m w f)
    (heq : ∀ ⦃x : ℕ⦄, x.size ≤ K * m → f x = g x) : Sparse K m w g := by
  have hz : Sparse K m w (fun x => g x - f x) :=
    .atom ∅ (Nat.zero_le w) (fun _ _ hx hy _ => by
      rw [heq hx, heq hy, sub_self, sub_self])
  simpa only [sub_add_cancel] using hz.add hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → E}
    (h : ∀ i ∈ s, Sparse K m w (f i)) : Sparse K m w (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const ..
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem map (hf : Sparse K m w f) (p : E → F) (hp : ∀ a b, p (a + b) = p a + p b) :
    Sparse K m w (fun x => p (f x)) := by
  induction hf with
  | atom s hs h => exact .atom s hs (h.post p)
  | add _ _ hf hg =>
    simp only [hp]
    exact hf.add hg

theorem neg (hf : Sparse K m w f) : Sparse K m w (fun x => - f x) :=
  hf.map _ neg_add

theorem sub (hf : Sparse K m w f) (hg : Sparse K m w g) :
    Sparse K m w (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Allow the additive operation itself to depend on memory locally.
Useful e.g. when the transport varies with a command on a bounded set
of segments (avoids decomposing into a sum over commands). -/
theorem apply {p : ℕ → E → F} (hf : Sparse K m w f) (hp : Depends m s p)
    (ha : ∀ x a b, p x (a + b) = p x a + p x b) :
    Sparse K m (s.card + w) (fun x => p x (f x)) := by
  induction hf with
  | atom t ht h =>
    exact .atom _ ((Finset.card_union_le ..).trans (Nat.add_le_add_left ht _))
      (hp.bi h (fun r a => r a))
  | add _ _ hf hg =>
    simp only [ha]
    exact hf.add hg

theorem bi {v} {g : ℕ → F} (hf : Sparse K m w f) (hg : Sparse K m v g)
    (p : E → F → G) (hl : ∀ a a' b, p (a + a') b = p a b + p a' b)
    (hr : ∀ a b b', p a (b + b') = p a b + p a b') :
    Sparse K m (w + v) (fun x => p (f x) (g x)) := by
  induction hf with
  | atom s hs h =>
    exact (hg.apply (h.post p) (fun _ => hr _)).mono (Nat.add_le_add_right hs _)
  | add _ _ hf hg =>
    simp only [hl]
    exact hf.add hg

/-- Substitute memory readings. -/
theorem comp {K' m' w' : ℕ} (hf : Sparse K m w f) (r : ℕ → ℕ)
    (hvalid : ∀ ⦃x : ℕ⦄, x.size ≤ K' * m' → (r x).size ≤ K * m)
    (hr : ∀ s : Finset (Fin K), s.card ≤ w → ∃ t : Finset (Fin K'), t.card ≤ w' ∧
      ∀ ⦃x y : ℕ⦄, x.size ≤ K' * m' → y.size ≤ K' * m' →
        Agrees m' t x y → Agrees m s (r x) (r y)) :
    Sparse K' m' w' (fun x => f (r x)) := by
  induction hf with
  | atom s hs h =>
    obtain ⟨t, ht, hst⟩ := hr s hs
    exact .atom t ht (fun _ _ hx hy he => h (hvalid hx) (hvalid hy) (hst hx hy he))
  | add _ _ hf hg => exact hf.add hg

end Sparse

/-! ### Mixed differences -/

section
variable {α : Type*} {s : Finset α}

/-- Boolean-lattice Möbius inversion. -/
def mob (s : Finset α) (p : Finset α → E) : E :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) • p t

theorem mob_congr {p q : Finset α → E} (he : ∀ t ⊆ s, p t = q t) :
    mob s p = mob s q :=
  Finset.sum_congr rfl fun t ht =>
    congrArg _ (he t (Finset.mem_powerset.mp ht))

theorem mob_add (s : Finset α) (p q : Finset α → E) :
    mob s (fun t => p t + q t) = mob s p + mob s q := by
  simp only [mob, zsmul_add, Finset.sum_add_distrib]

theorem mob_sub (s : Finset α) (p q : Finset α → E) :
    mob s (fun t => p t - q t) = mob s p - mob s q := by
  simp only [mob, zsmul_sub, Finset.sum_sub_distrib]

theorem mob_empty (p : Finset α → E) : mob ∅ p = p ∅ := by
  rw [mob, Finset.powerset_empty, Finset.sum_singleton, Nat.sub_self, pow_zero, one_zsmul]

theorem mob_insert [DecidableEq α] {a : α} (ha : a ∉ s) (p : Finset α → E) :
    mob (insert a s) p = mob s (fun t => p (insert a t)) - mob s p := by
  simp only [mob, Finset.card_insert_of_notMem ha]
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hle := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [show s.card + 1 - t.card = s.card - t.card + 1 from Nat.succ_sub hle, pow_succ,
      mul_neg_one, neg_zsmul]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have h : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.card_insert_of_notMem h, Nat.add_sub_add_right]

theorem sum_mob (s : Finset α) (p : Finset α → E) :
    ∑ t ∈ s.powerset, mob t p = p s := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => rw [Finset.powerset_empty, Finset.sum_singleton, mob_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (ih (fun t => p (insert a t)))
    refine Finset.sum_congr rfl fun t ht => ?_
    have h : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [mob_insert h, add_sub_cancel]

theorem mob_eq_zero_of_ignores [DecidableEq α] {a : α} (ha : a ∈ s) {p : Finset α → E}
    (he : ∀ t ⊆ s.erase a, p (insert a t) = p t) :
    mob s p = 0 := by
  rw [← Finset.insert_erase ha, mob_insert (Finset.notMem_erase _ _)]
  exact sub_eq_zero.mpr (mob_congr he)

/-- Mixed differences on a disjoint union: difference first in t, then in s. -/
theorem mob_union [DecidableEq α] {t : Finset α} (hd : Disjoint s t) (p : Finset α → E) :
    mob (s ∪ t) p = mob s (fun u => mob t (fun v => p (u ∪ v))) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp only [Finset.empty_union, mob_empty]
  | @insert a s ha ih =>
    obtain ⟨hat, hst⟩ := Finset.disjoint_insert_left.mp hd
    have hau : a ∉ s ∪ t := fun h => (Finset.mem_union.mp h).elim ha hat
    simp only [Finset.insert_union, mob_insert hau, mob_insert ha, ih hst]

end

/-! ### Projection -/

open NC

/-- Retain the selected segments of memory; set the others to zero. -/
def retain (m : ℕ) (s : Finset (Fin K)) (x : ℕ) : ℕ :=
  bits (K * m) fun j =>
    if h : j < K * m then (if seg h ∈ s then x.testBit j else false) else false

theorem testBit_retain {j : ℕ} (hj : j < K * m) (s : Finset (Fin K)) (x : ℕ) :
    (retain m s x).testBit j = if seg hj ∈ s then x.testBit j else false := by
  rw [retain, testBit_bits, ite_eq_left hj, dite_eq_left hj]

theorem size_retain (m : ℕ) (s : Finset (Fin K)) (x : ℕ) :
    (retain m s x).size ≤ K * m :=
  size_bits ..

theorem agrees_retain (m : ℕ) (s : Finset (Fin K)) (x : ℕ) :
    Agrees m s (retain m s x) x := by
  intro j hj hs
  rw [testBit_retain hj, ite_eq_left hs]

theorem retain_univ {x : ℕ} (hx : x.size ≤ K * m) :
    retain m (Finset.univ : Finset (Fin K)) x = x :=
  (agrees_retain ..).eq (size_retain ..) hx

theorem retain_eq {x y : ℕ} (he : Agrees m s x y) :
    retain m s x = retain m s y := by
  refine Agrees.eq ?_ (size_retain ..) (size_retain ..)
  intro j hj _
  rw [testBit_retain hj, testBit_retain hj]
  split
  · rename_i hs
    exact he hj hs
  · rfl

theorem agrees_retain_insert (m : ℕ) (s : Finset (Fin K)) (x : ℕ)
    {a : Fin K} (ha : a ∉ t) :
    Agrees m t (retain m (insert a s) x) (retain m s x) := by
  intro j hj ht
  rw [testBit_retain hj, testBit_retain hj]
  have hne : seg hj ≠ a := fun he => ha (he ▸ ht)
  simp only [Finset.mem_insert, hne, false_or]

/-- Interaction on s, using the zero reference. -/
def delta (m : ℕ) (f : ℕ → E) (s : Finset (Fin K)) (x : ℕ) : E :=
  mob s fun t => f (retain m t x)

/-- Project onto the span of functions of ≤ w segments. -/
def project (K m w : ℕ) (f : ℕ → E) (x : ℕ) : E :=
  ∑ s : Finset (Fin K) with s.card ≤ w, delta m f s x

theorem depends_delta (m : ℕ) (f : ℕ → E) (s : Finset (Fin K)) :
    Depends m s (delta m f s) :=
  fun _ _ _ _ he => mob_congr (fun _ ht => congrArg f (retain_eq (he.mono ht)))

theorem sparse_project (K m w : ℕ) (f : ℕ → E) :
    Sparse K m w (project K m w f) :=
  Sparse.sum fun s hs => .atom s (Finset.mem_filter.mp hs).2 (depends_delta ..)

theorem delta_add (m : ℕ) (f g : ℕ → E) (s : Finset (Fin K)) (x : ℕ) :
    delta m (fun y => f y + g y) s x = delta m f s x + delta m g s x :=
  mob_add ..

theorem project_add (K m w : ℕ) (f g : ℕ → E) (x : ℕ) :
    project K m w (fun y => f y + g y) x = project K m w f x + project K m w g x := by
  simp only [project, delta_add, Finset.sum_add_distrib]

theorem sum_delta (f : ℕ → E) {x : ℕ} (hx : x.size ≤ K * m) :
    ∑ s : Finset (Fin K), delta m f s x = f x := by
  unfold delta
  rw [← Finset.powerset_univ, sum_mob, retain_univ hx]

/-- Error as high-order interactions. -/
theorem sub_project (w : ℕ) (f : ℕ → E) {x : ℕ} (hx : x.size ≤ K * m) :
    f x - project K m w f x = ∑ s : Finset (Fin K) with w < s.card, delta m f s x := by
  rw [← sum_delta f hx, sub_eq_iff_eq_add]
  simp only [project, ← not_le]
  exact (Finset.sum_filter_not_add_sum_filter ..).symm

theorem Depends.delta_eq_zero (h : Depends m t f) (hst : ¬s ⊆ t) (x : ℕ) :
    delta m f s x = 0 := by
  obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp hst
  exact mob_eq_zero_of_ignores ha fun u _ =>
    h (size_retain ..) (size_retain ..) (agrees_retain_insert _ _ _ hat)

theorem Sparse.delta_eq_zero (h : Sparse K m w f) (hs : w < s.card) (x : ℕ) :
    delta m f s x = 0 := by
  induction h with
  | atom t ht h =>
    exact h.delta_eq_zero (fun hst => hs.not_ge ((Finset.card_le_card hst).trans ht)) x
  | add _ _ h₁ h₂ => rw [delta_add, h₁, h₂, add_zero]

theorem Sparse.project_eq (h : Sparse K m w f) {x : ℕ} (hx : x.size ≤ K * m) :
    project K m w f x = f x := by
  symm
  rw [← sub_eq_zero, sub_project w f hx]
  exact Finset.sum_eq_zero fun s hs => h.delta_eq_zero (Finset.mem_filter.mp hs).2 x

/-! ### On/off toggles for interpolation -/

variable {I : Type}

/-- Given a segment subset `s`, put `δ` at its coordinates. -/
def mute (δ : ℝ) (s : Finset I) : I → ℝ :=
  Set.indicator (s : Set I) (fun _ => δ)

theorem mute_empty (δ : ℝ) : mute δ (∅ : Finset I) = 0 := by
  funext i
  simp [mute]

theorem mute_square (δ : ℝ) (s : Finset I) :
    mute (δ ^ 2) s = δ • mute δ s := by
  funext i
  by_cases h : i ∈ s <;> simp [mute, h, sq]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
