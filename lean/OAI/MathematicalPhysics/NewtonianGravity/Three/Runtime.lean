module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.Three.VGate
public import OAI.MathematicalPhysics.NewtonianGravity.Complex

/-!
# The measured permutation compiler (§CJ): specification

`Sound`. From a reversible circuit the compiler emits a list of requests (virtual
gates). In processor coordinates the effect should be the permutation of cells prescribed by
the circuit, with reads from the bus at the **cell base**, keeping that base and the offset.
This is required up to small analytic error on successful inputs (margins). The specification
allows an error at every step, and controls **all** intermediate points.

Here `E` models a normalized base (it can include parameters), e.g. with spin and mass
offsets as in §CF.1. We don't need the normalization or any geometry in the compiler, just
the laws of two kinds of ideal shift supplied by the runtime model.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

open Filter Set

/-! ## Runtime model -/

abbrev State (d : ℕ) (E : Type) := E × Pairs d ℝ

structure Model (d : ℕ) (E : Type) where
  /-- Central shift: flow for the action unit. -/
  C : ℝ → E → E
  /-- Sensor shift, either sign (`true` = positive). -/
  M : ℕ → Bool → State d E → State d E
  /-- Observations. -/
  obs : ℕ → E → ℝ

variable {d : ℕ} {E : Type}

/-- The pad allows shifts of the normalized base and a large range of virtual coordinates. -/
def pad [NormedAddCommGroup E] (H : ℝ) (b₀ : E) : Set (State d E) :=
  {x | dist x.1 b₀ ≤ H⁻¹ ∧ ‖x.2‖ ≤ H}

namespace Model

variable (m : Model d E)

def eval (g : VGate d) : State d E → State d E :=
  g.eval m.C m.M

/-- Translation lift, including its action shift. -/
def lift (v : Pairs d ℝ) (x : State d E) : State d E :=
  (m.C (Pairs.bracket v x.2 / 2) x.1, v + x.2)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Requirements of ideal shifts on the pad.

Central shifts obey the flow identity. For a positive sensor shift, `q` increases by
`p * obs`; then all pair coordinates rescale, with the factor, like the new base,
depending only on the old base and `p`. Also the negative shift undoes the positive shift.
The required shifts (central and positive sensor) are small on complex neighborhoods.
-/
structure Regular [NeZero d] (H : ℝ) (count : ℕ) (b₀ : E) : Prop where
  size : ‖b₀‖ ≤ H
  C_zero {b} : dist b b₀ ≤ H⁻¹ → m.C 0 b = b
  C_add {b s t} : dist b b₀ ≤ H⁻¹ → |s| ≤ H → |t| ≤ H → |s + t| ≤ H →
    m.C s (m.C t b) = m.C (s + t) b
  sensor {i b} : i < count → dist b b₀ ≤ H⁻¹ →
    ∀ p : ℝ, ∃ (b' : E) (r : ℝ), ∀ z : Pairs d ℝ, ‖z‖ ≤ H → z (.inr 0) = p →
      m.M i true (b, z) = (b', r • (z + Pi.single (.inl 0) (m.obs i b * p)))
  sensor_inverse {i x} : i < count → x ∈ pad H b₀ → m.M i false (m.M i true x) = x
  C_est {b t} : dist b b₀ ≤ H⁻¹ → |t| ≤ H →
    ABound H⁻¹ (fun y => m.C y.1 y.2 - y.2) (t, b) (H ^ 10)⁻¹
  sensor_est {i x} : i < count → x ∈ pad H b₀ →
    ABound H⁻¹ (m.M i true - id) x (H ^ 10)⁻¹
  obs_est {i} : i < count → ABound H⁻¹ (m.obs i) b₀ 1

/-- Actual gates approximate the requested gates on the pad. -/
def Accurate (H ε : ℝ) (b₀ : E) (w : List (VGate d))
    (A : ℕ → State d E → State d E) : Prop :=
  ∀ (i) (hi : i < w.length), ∀ x ∈ pad H b₀, ABound H⁻¹ (A i - m.eval w[i]) x ε

end Model

/-! ## Geometry and scales -/

structure Board (d : ℕ) where
  grid : Grid d
  /-- Log₂ side length for the padded grid. -/
  side : ℕ
  count : ℕ
  /-- Observation bus bit depth. -/
  binDepth : ℕ

namespace Board
variable (B : Board d)

def width : ℕ := B.grid.depth + B.side

def padded : Grid d :=
  Grid.uniform d B.grid.depth B.width

def bus (m : Model d E) (b : E) : ℕ :=
  Bus.encode B.binDepth (fun i : Fin B.count => m.obs i b)

end Board

/-- Away from multiples of 2^(-depth). -/
def Away (depth : ℕ) (margin x : ℝ) : Prop :=
  ∀ i : ℤ, margin < |x - (i : ℝ) * (1 / 2 ^ depth)|

/-- Success criterion, independent of the starting cell.

* Observations have margin in their bins.
* The offset has margin.
* At each position of the *padded* grid with that cell base and offset, the digit reads
  after a sensor shift have margin.
-/
structure Margins [NeZero d] (B : Board d) (m : Model d E)
    (bin digit : ℝ) (b : E) (ξ : Pairs d ℝ) : Prop where
  obs (i) (hi : i < B.count) : Away B.binDepth bin (m.obs i b)
  offset : ‖ξ‖ < B.grid.mesh / 2 - digit
  post (i) (hi : i < B.count) (j) (a : Axis d) (ha : a.pair = 0) :
    Away B.grid.depth digit ((m.M i true (m.lift (B.padded.center j) (b, ξ))).2 a)

structure Bounds where
  H : ℝ
  binMargin : ℝ
  digitMargin : ℝ
  eps : ℝ
  radius : ℝ
  err : ℝ

def padSide (s : Axis d → ℤ) : ℕ :=
  Finset.univ.sup (fun a => (s a).toNat) + 10

/-- Board used in the encounter theorem. -/
def board (s : Axis d → ℤ) (k : Knobs) (n count : ℕ) : Board d where
  grid := k.board s n
  side := padSide s
  count := count
  binDepth := k.binDepth n

/-- Bounds used in the encounter theorem, powers of L. -/
def bounds (k : Knobs) (n : ℕ) : Bounds where
  H := (2 ^ n : ℝ) ^ k.sch
  binMargin := (2 ^ n : ℝ) ^ (-k.hi 6500)
  digitMargin := (2 ^ n : ℝ) ^ (-k.hi 7500)
  eps := (2 ^ n : ℝ) ^ (-k.gate)
  radius := (2 ^ n : ℝ) ^ (-k.hi 9000)
  err := (2 ^ n : ℝ) ^ (-k.hi 9500)

/-! ## Correctness -/

def run {α : Type} (A : ℕ → α → α) : ℕ → α → α
  | 0 => id
  | i + 1 => A i ∘ run A i

/-- Implementation of circuit `c` by request list `w`. For each successful input,
control of the whole actual trajectory and analytic approximation at the
endpoint (both in processor coordinates and in the target cell chart). -/
def Implements (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero d]
    (B : Board d) (r : Bounds) (c : Rev.Circuit) (w : List (VGate d)) : Prop :=
  ∀ (m : Model d E) (b : E) (ξ : Pairs d ℝ) (A : ℕ → State d E → State d E),
  m.Regular r.H B.count b →
  m.Accurate r.H r.eps b w A →
  Margins B m r.binMargin r.digitMargin b ξ →
  ∀ i : B.grid.Idx,
    let u := B.grid.center i
    let v := B.grid.center (B.grid.perm c (B.bus m b) i)
    let F := run A w.length ∘ m.lift u
    (∀ j ≤ w.length, run A j (m.lift u (b, ξ)) ∈ pad r.H b) ∧
    ABound r.radius (F - m.lift v) (b, ξ) r.err ∧
    ABound r.radius ((m.lift (-v) ∘ F) - id) (b, ξ) r.err

/-- Correctness of a request schedule (with a further input `extra` controlling padding). -/
def Sound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero d]
    (s : Axis d → ℤ) (k : Knobs) (count : ℕ)
    (full : ℕ → Rev.Circuit → ℕ → List (VGate d)) : Prop :=
  ∀ᶠ n in atTop, ∀ c : Rev.Circuit, c.length ≤ 2 ^ n → ∀ extra, extra ≤ 2 ^ n →
    Implements E (board s k n count) (bounds k n) c (full n c extra)

/-- Implementation of the circuit and all its prefixes. Gate index
to pulse index: `z`. -/
structure Cuts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero d]
    (B : Board d) (r : Bounds) (c : Rev.Circuit) (w : List (VGate d)) (z : ℕ → ℕ) : Prop where
  length : 0 < c.length
  start : z 0 = 0
  stop : z c.length = w.length
  strict : StrictMono z
  implements (i) (le : i ≤ c.length) : Implements E B r (c.take i) (w.take (z i))

lemma Cuts.full [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero d]
    {B : Board d} {r c w z} (h : Cuts E B r c w z) : Implements E B r c w := by
  simpa only [h.stop, List.take_length] using h.implements _ le_rfl

/-! ## Auxiliary facts on margins -/

namespace Away
variable {n : ℕ} {δ x : ℝ} {i : ℤ}

theorem interval (h : Away n δ x) :
    let j := (⌊x * 2 ^ n⌋ : ℤ)
    (j : ℝ) * (1 / 2 ^ n) + δ < x ∧ x < ((j : ℝ) + 1) * (1 / 2 ^ n) - δ := by
  intro j
  have p : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  constructor
  · have hh := h j
    have hi : (j : ℝ) * (1 / 2 ^ n) ≤ x := by
      rw [mul_one_div, div_le_iff₀ p]
      exact Int.floor_le _
    rwa [abs_of_nonneg (sub_nonneg.mpr hi), lt_sub_iff_add_lt'] at hh
  · have hh := h (j + 1)
    have hi : x < ((j : ℝ) + 1) * (1 / 2 ^ n) := by
      rw [mul_one_div, lt_div_iff₀ p]
      exact Int.lt_floor_add_one _
    rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr hi), neg_sub, lt_sub_iff_add_lt'] at hh
    exact lt_sub_iff_add_lt.mpr hh

theorem of_interval (h₁ : (i : ℝ) * (1 / 2 ^ n) + δ < x)
    (h₂ : x < ((i : ℝ) + 1) * (1 / 2 ^ n) - δ) : Away n δ x := by
  intro j
  have p : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  rcases le_or_gt j i with h | h
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    exact lt_sub_iff_add_lt'.mpr <| (add_le_add_left
      (mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) p) _).trans_lt h₁
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    rw [neg_sub, lt_sub_iff_add_lt']
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr h
    exact (lt_sub_iff_add_lt.mp h₂).trans_le (mul_le_mul_of_nonneg_right h' p)

theorem isOpen (n : ℕ) (δ : ℝ) : IsOpen {x | Away n δ x} := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  rcases interval hx with ⟨h, h'⟩
  exact mem_of_superset (Ioo_mem_nhds h h') (fun y hy => of_interval hy.1 hy.2)

theorem floor_eq (h : Away n δ x) {y : ℝ} (hy : |y - x| ≤ δ) :
    ⌊y * 2 ^ n⌋ = ⌊x * 2 ^ n⌋ := by
  have p : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  rcases abs_le.mp hy with ⟨h₁, h₂⟩
  rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add] at h₁
  rw [sub_le_iff_le_add'] at h₂
  rcases h.interval with ⟨l, r⟩
  rw [mul_one_div, ← lt_sub_iff_add_lt] at l
  rw [mul_one_div, lt_sub_iff_add_lt] at r
  exact Int.floor_eq_iff.mpr
    ⟨(div_le_iff₀ p).mp (l.le.trans h₁), (lt_div_iff₀ p).mp (h₂.trans_lt r)⟩

theorem bin_eq (h : Away n δ x) {y : ℝ} (hy : |y - x| ≤ δ) :
    Bus.bin n y = Bus.bin n x := by
  rw [Bus.bin, h.floor_eq hy]
  rfl

end Away

namespace Board
variable (B : Board d)

theorem padded_valid (h : 0 < B.side) : B.padded.Valid :=
  fun _ => h.trans_le (Nat.le_add_left _ _)

theorem padded_side (a) : B.padded.side a = 2 ^ B.side := by
  change (2 : ℝ) ^ (B.grid.depth + B.side) * (1 / 2 ^ B.grid.depth) = _
  rw [pow_add, mul_one_div, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

theorem padded_mesh : B.padded.mesh = B.grid.mesh := rfl

theorem padded_bits : B.padded.bits = (d + d) * B.width :=
  Grid.bits_uniform ..

theorem norm_le_padded {z} (h : z ∈ B.padded.box) : ‖z‖ ≤ 2 ^ B.side / 2 :=
  B.padded.norm_le_of_mem_box h (by positivity) (fun a => by rw [padded_side])

theorem norm_padded_center (h : 0 < B.side) (j) : ‖B.padded.center j‖ ≤ 2 ^ B.side / 2 :=
  B.norm_le_padded (B.padded.center_mem_box (B.padded_valid h) j)

end Board

theorem padSide_pos (s : Axis d → ℤ) : 0 < padSide s := Nat.succ_pos _

lemma side_le {k : Knobs} {s : Axis d → ℤ} {n : ℕ}
    (h : (k.board s n).Valid) (a : Axis d) :
    (k.board s n).side a ≤ 2 ^ CJ.padSide s := by
  rw [Knobs.board, Grid.side_ofSides h, ← zpow_natCast]
  refine zpow_right_mono₀ one_le_two ?_
  apply (Int.self_le_toNat _).trans
  exact_mod_cast (Finset.le_sup (f := fun i => (s i).toNat)
    (Finset.mem_univ a)).trans (Nat.le_add_right _ 10)

/-!
## Specification: the measured permutation compiler (§CJ)

The computational layout (`PacketLayout`) and its semantics (`Sound`)
were defined separately; here is the specification putting them together.
-/

/-- Sound compiler for measured permutations in the normalized runtime.

Side lengths and number of sensors (`count`) can depend on all
the hierarchy choices.
-/
def RuntimeTheorem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ᶠ k in hierarchy, ∀ (s : Axis d → ℤ) (count : ℕ),
      ∃ P : CL.PacketLayout d, P.Good ∧ Sound E s k count P.plan

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL.PacketLayout

open CJ

variable {d : ℕ} {P : PacketLayout d}

/-- Pulse index after the first `i` gates, consuming the extra padding
with the final gate. -/
def cut (P : PacketLayout d) (n : ℕ) (c : Rev.Circuit) (extra i : ℕ) :=
  i * P.width n + if i < c.length then 0 else extra

theorem Good.cuts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero d]
    {B : Board d} {r : Bounds} {n}
    (hp : P.Good)
    (h : ∀ c : Rev.Circuit, c.length ≤ 2 ^ n →
      ∀ x, x ≤ 2 ^ n → Implements E B r c (P.plan n c x))
    {c : Rev.Circuit} (pos : 0 < c.length) (hc : c.length ≤ 2 ^ n)
    {extra} (he : extra ≤ 2 ^ n) :
    Cuts E B r c (P.plan n c extra) (P.cut n c extra) := by
  have stop : P.cut n c extra c.length = (P.plan n c extra).length := by
    rw [cut, ite_eq_right (lt_irrefl _), hp.length]
  refine ⟨pos, by rw [cut, ite_eq_left pos, Nat.zero_mul], stop, ?_, ?_⟩
  · intro i j hij
    unfold cut
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hij (Nat.two_pow_pos _))
      (by split_ifs <;> omega)
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [List.take_length, stop, List.take_length]
      exact h c hc extra he
    have len := List.length_take_of_le hi
    have cut_eq : P.cut n c extra i = (P.plan n (c.take i) 0).length := by
      rw [cut, ite_eq_left lt, hp.length, len]
    have e : P.plan n c extra = P.plan n (c.take i) 0 ++ P.plan n (c.drop i) extra := by
      unfold plan
      rw [List.replicate_zero, List.append_nil, ← List.append_assoc, ← List.flatMap_append,
        List.take_append_drop]
    rw [cut_eq, e, List.take_left]
    exact h _ (len.le.trans (hi.trans hc)) 0 (Nat.zero_le _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL.PacketLayout
