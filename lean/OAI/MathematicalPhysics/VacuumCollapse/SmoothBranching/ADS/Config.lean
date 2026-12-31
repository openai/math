module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scales for the reflecting-boundary proof

* `Request`: desired finite precision.
* `Design`: coarse slots `c` for widely separated constants.
* `Moment`: parameters at one ultrafilter index; for internal objects.
* `Scene`: our infinitesimal environment (including finer slots `S`).
* `Block`: when even the finer slots are standard. Write `s` in this case.
* `Sparse`: the other case, finer slots infinite.
* `d h M m`: main scales in a scene.
* `Track`, `Blocks`, `Diag`: index, sequence and selection, for
  diagonalizing from blocks to sparse.

Stages typically used (in addition to `[Request] [Design]` etc.):

* `[Block]` : before diagonalization
* `[Scene]` : neutral
* `[Scene] [Sparse]` : after
* `[Blocks] [Diag]` : diagonalizing (see below)

This file has the common interface for use in proofs.
Existence, parameter choice and diagonalization are proven separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra
open Filter

/-- Desired finite precision. -/
class Request where
  k : ℕ
  pos : 0 < k

/-! ## Slots

We need a great many exponents separated by a great deal. Use a
finite list, with a terminating rational way to refer to them.
We don't place upper bounds on these exponents in terms of earlier ones.

First choose the "coarse" slots (through 200).
Later choose the remaining slots.
-/

namespace Slot

/-- Valid slot number. -/
abbrev Valid (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1000 ∧ q.den.log2 ≤ 65536

abbrev Coarse (q : ℚ) : Prop := Valid q ∧ q ≤ 200

/-- A very generous minimum step between slots. We specify lower bounds,
not its definition. -/
structure Step (x y : ℕ) : Prop where
  lt : x < y
  base : 2^4096 < y
  pow : x^(x + 2^4096) < y
  tower (j : ℕ) (hj : j ≤ 1000000) : (fun t : ℕ => 2^t)^[j] x < y

private theorem step_aux (x k r : ℕ) :
    ∃ y, x < y ∧ k < y ∧ x^(x + k) < y ∧
      ∀ j : ℕ, j ≤ r → (fun t : ℕ => 2^t)^[j] x < y := by
  let t := fun j => (fun t : ℕ => 2^t)^[j] x
  let z := (Finset.range (r+1)).sup t
  exact ⟨max (max x k) (max (x^(x+k)) z) + 1,
    Nat.lt_succ_of_le <| le_max_of_le_left (le_max_left ..),
    Nat.lt_succ_of_le <| le_max_of_le_left (le_max_right ..),
    Nat.lt_succ_of_le <| le_max_of_le_right (le_max_left ..),
    fun _ hj => Nat.lt_succ_of_le <| le_max_of_le_right <| le_max_of_le_right <|
      Finset.le_sup (f := t) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩

private theorem step_exists (x : ℕ) : ∃ y, Step x y := by
  obtain ⟨y, h, g, p, t⟩ := step_aux x (2^4096) 1000000
  exact ⟨y, h, g, p, t⟩

def step (x : ℕ) := (step_exists x).choose

theorem step_spec (x : ℕ) : Step x (step x) := (step_exists x).choose_spec

theorem lt_step (x : ℕ) : x < step x := (step_spec x).lt

theorem base_step (x : ℕ) : 2^4096 < step x := (step_spec x).base

theorem pow_step (x : ℕ) : x^(x + 2^4096) < step x := (step_spec x).pow

end Slot

variable [Request]

structure Slot.Spaced (scope : ℚ → Prop) (v : ℚ → ℕ) : Prop where
  start {q : ℚ} : scope q → Slot.step Request.k ≤ v q
  gap {p q : ℚ} : scope p → scope q → p < q → Slot.step (v p) ≤ v q

/-- Coarse slots. -/
class Design where
  c : ℚ → ℕ
  spaced : Slot.Spaced Slot.Coarse c

variable [Design]

export Design (c)

structure Slot.Full (v : ℚ → ℕ) : Prop extends Slot.Spaced Slot.Valid v where
  agree {q : ℚ} : Slot.Coarse q → v q = c q

/-- Smallness through the current index (to ensure all-orders smallness). -/
structure Slot.Tiny (v : ℚ → ℕ) (i : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  log {n : ℕ} : n ≤ i → ((n:ℝ) + v 1000)^n ≤ -Real.log δ

/-- Pointwise scale record, useful especially for diagonal transfer. -/
class Moment where
  S : ℚ → ℕ
  d : ℝ
  full : Slot.Full S
  pos : 0 < d
  lt_one : d < 1

export Moment (S d)

/-- Scales in the ultrapower. `d` is infinitesimal. The largest
slot value is sub-power in `-log d`. -/
class Scene where
  moment [UIdx] : Moment
  tiny [UIdx] : Slot.Tiny (@S _ _ moment) UIdx.index (@d _ _ moment)
  regimes : (Nat.cast (@S _ _ moment 1000) ≲ 1) ∨
    (∀ q : ℚ, Slot.Valid q → 200 < q → ∀ n : ℕ, Ev (n ≤ @S _ _ moment q))

attribute [instance_reducible, instance] Scene.moment

/-- Finite-exponent block: even the fine slots are fixed-rate. -/
class Block where
  s : ℚ → ℕ
  full : Slot.Full s
  scale : Hy ℝ
  tiny [UIdx] : Slot.Tiny s UIdx.index scale

export Block (s)

instance Block.scene [Block] : Scene where
  moment := ⟨s, Block.scale, Block.full, Block.tiny.pos, Block.tiny.lt_one⟩
  tiny := Block.tiny
  regimes := .inl (.const (s 1000))

/-- Super-polynomial regime: all finer slots are infinite. -/
class Sparse [Scene] : Prop where
  infinite {q : ℚ} : Slot.Valid q → 200 < q → ∀ n : ℕ, Ev (n ≤ S q)

theorem scene_cases [Scene] : (Nat.cast (S 1000) ≲ 1) ∨ Sparse :=
  Scene.regimes.imp_right (fun h => ⟨fun {q} => h q⟩)

section
variable [Moment]

@[expose] def h : ℝ := d ^ (S 400 : ℝ)
@[expose] def M : ℝ := d ^ (S 600 : ℝ)
@[expose] def m : ℝ := d ^ (S 800 : ℝ)

end

/-! Convenience lemmas. -/

section
variable {p q : ℚ}

theorem c_start (hq : Slot.Coarse q) : Slot.step Request.k ≤ c q :=
  Design.spaced.start hq

theorem c_step (hp : Slot.Coarse p) (hq : Slot.Coarse q) (hlt : p < q) :
    Slot.step (c p) ≤ c q := Design.spaced.gap hp hq hlt

theorem c_pos (hq : Slot.Coarse q) : 0 < c q :=
  (Nat.zero_le _).trans_lt ((Slot.lt_step _).trans_le (c_start hq))

section
variable [Block]

theorem s_start (hq : Slot.Valid q) : Slot.step Request.k ≤ s q :=
  Block.full.start hq

theorem s_step (hp : Slot.Valid p) (hq : Slot.Valid q) (hlt : p < q) :
    Slot.step (s p) ≤ s q := Block.full.gap hp hq hlt

theorem s_pos (hq : Slot.Valid q) : 0 < s q :=
  (Nat.zero_le _).trans_lt ((Slot.lt_step _).trans_le (s_start hq))

theorem s_eq_c (hq : Slot.Coarse q) : s q = c q := Block.full.agree hq

theorem S_eq_s [UIdx] : S q = s q := rfl

end

section
variable [Moment]

theorem S_start (hq : Slot.Valid q) : Slot.step Request.k ≤ S q :=
  Moment.full.start hq

theorem S_step (hp : Slot.Valid p) (hq : Slot.Valid q) (hlt : p < q) :
    Slot.step (S p) ≤ S q := Moment.full.gap hp hq hlt

theorem S_pos (hq : Slot.Valid q) : 0 < S q :=
  (Nat.zero_le _).trans_lt ((Slot.lt_step _).trans_le (S_start hq))

theorem S_eq_c (hq : Slot.Coarse q) : S q = c q := Moment.full.agree hq

theorem d_pos : 0 < d := Moment.pos
theorem d_lt_one : d < 1 := Moment.lt_one

theorem h_pos : 0 < h := Real.rpow_pos_of_pos d_pos _
theorem M_pos : 0 < M := Real.rpow_pos_of_pos d_pos _
theorem m_pos : 0 < m := Real.rpow_pos_of_pos d_pos _

theorem scale_lt (hp : Slot.Valid p) (hq : Slot.Valid q) (hlt : p < q) :
    d ^ (S q : ℝ) < d ^ (S p : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one <|
    Nat.cast_lt.mpr ((Slot.lt_step _).trans_le (S_step hp hq hlt))

theorem h_lt_d : h < d := by
  have h₁ : 1 < S 400 :=
    lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos) <|
      (Slot.lt_step _).trans_le (S_start (by decide))
  exact (Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one (Nat.one_lt_cast.mpr h₁)).trans_eq
    (Real.rpow_one d)

theorem M_lt_h : M < h := scale_lt (by decide) (by decide) (by decide)

theorem m_lt_M : m < M := scale_lt (by decide) (by decide) (by decide)

end

variable [Scene]

theorem log_large (n : ℕ) : Ev (((n:ℝ) + S 1000)^n ≤ -Real.log d) :=
  (ev_index n).mono fun h => Scene.tiny.log h

theorem log_infinite (C : ℝ) : Ev (C ≤ -Real.log d) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 C)
  refine (log_large n).mono ?_
  intro i hi
  apply le_trans _ hi
  have hn0 : 0 < n := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn)
  have hn1 : (1:ℝ) ≤ ↑n := Nat.one_le_cast.mpr hn0
  have hle : (n:ℝ) ≤ ↑n + ↑(S 1000) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (((le_max_right _ _).trans hn.le).trans hle).trans <|
    le_self_pow₀ (hn1.trans hle) hn0.ne'

theorem d_small : d ≺ 1 := by
  rw [← little_one_iff]
  intro C hC
  refine (log_infinite (-Real.log C)).mono ?_
  intro i hi
  rwa [abs_of_pos d_pos, abs_one, mul_one, ← Real.log_le_log_iff d_pos hC, ← neg_le_neg_iff]

end

/-! ## The diagonalization interface

A block handles the regime of fixed exponents, i.e. `h,M,m` are
powers of `d`. To suppress every fixed power at a preceding scale,
repeat with a sequence of blocks, still the same coarse design.
Diagonalize in this sequence, reindexing within blocks to retain
finitely or even countably many properties.

We use the following discipline:

* The sequence index is the class `Track`, selecting a block from
  a sequence (`Blocks`).
* `Diag` is the choice of diagonal; this also gives a scene.
* When both `Diag` and `Track` are in scope, the block scene wins.
  Hence one can still naturally refer to the sequence with `[Diag]`.
* After diagonalization only use `[Scene] [Sparse]` and any
  desired transferred statements or data.
* For results neutral between before/after, use `[Scene]`. In
  particular, to state estimates transferred across the diagonal,
  consider writing them with this so the definitions needn't be
  duplicated.
* Never have `Scene` **itself** in context during diagonalization.
* Watch for statements not invariant under reindexing `UIdx`:
  in particular, a transferred formula should not access
  `UIdx.index` itself.
* Transfer uses definitional equality after reindexing. We
  recommend putting the core of the transferred formula in
  definitions using `[Moment]` rather than `[Scene] [UIdx]`.
  A moment already contains `d` and `S`, and the moment ITSELF
  is preserved (definitionally). This way defeq is cheap,
  structures work (the type itself can depend on the moment),
  and there's no need to expose implementation.
-/

class Track where
  index : ℕ

/-- A sequence of blocks. -/
class Blocks where
  block [Track] : Block
  growth [Track] {q : ℚ} : Slot.Valid q → 200 < q →
    Track.index ≤ @s _ _ block q

attribute [instance_reducible, instance] Blocks.block

variable [Blocks]

/-- Choose how to diagonalize. Use the n-th track at the n-th
ultrafilter index, but select a suitable ultrafilter index to
use within that track. -/
class Diag where
  pick : UIdx → UIdx
  pick_ge (i : UIdx) : i.index ≤ (pick i).index

variable [Diag]

abbrev diagTrack [UIdx] : Track := ⟨UIdx.index⟩

/-- Diagonalize a sequence. -/
@[expose] def takeDiag {α : Sort*} (x : [Track] → Hy α) : Hy α := fun [i : UIdx] =>
  @x diagTrack (Diag.pick i)

/-- Dependent version of `takeDiag`. -/
@[expose] def takeDiagDep {A : [Track] → [UIdx] → Sort*} (x : [Track] → [UIdx] → A)
    [i : UIdx] : @A diagTrack (Diag.pick i) :=
  @x diagTrack (Diag.pick i)

theorem diag_infinite {q : ℚ} (hq : Slot.Valid q) (hq' : 200 < q) (n : ℕ) :
    Ev (n ≤ takeDiag (S q)) :=
  (ev_index n).mono fun [UIdx] hi =>
    hi.trans (@Blocks.growth _ _ _ diagTrack q hq hq')

instance (priority := low) Diag.scene : Scene where
  moment := takeDiag Scene.moment
  tiny := by
    intro i
    have h := @Block.tiny _ _ (@Blocks.block _ _ _ diagTrack) (Diag.pick i)
    exact ⟨h.pos, h.lt_one, fun hn => h.log (hn.trans (Diag.pick_ge i))⟩
  regimes := Or.inr fun _ => diag_infinite

instance Diag.sparse : Sparse where
  infinite := diag_infinite

theorem diag_d [UIdx] : takeDiag d = d := rfl

theorem diag_S [UIdx] (q : ℚ) : takeDiag (S q) = S q := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
