module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block and flight indexing for the two-ended construction

Paper I §§ZA.2, M.1. Use a finite common palette on both ends. In particular,
to get a slowly varying effective slope, we round cumulatively to palette
letters rather than tuning a parameter continuously (see `One.Rates`).
This file sets up:

* edge and encounter indexing;
* scale changes with physical and outward steps;
* palette bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-! ## Encounter and flight numbering -/

/-- Index `i` steps outward from the central encounter. -/
def Side.enc : Side → ℕ → ℤ
  | .future => fun i => i
  | .past => fun i => -(i : ℤ)

@[simp] theorem Side.enc_future (i : ℕ) : Side.future.enc i = i := rfl
@[simp] theorem Side.enc_past (i : ℕ) : Side.past.enc i = -(i : ℤ) := rfl
@[simp] theorem Side.natAbs_enc (s : Side) (i : ℕ) : (s.enc i).natAbs = i := by
  cases s <;> simp [Side.enc]
@[simp] theorem Side.enc_zero (s : Side) : s.enc 0 = 0 := by cases s <;> rfl

namespace One

/-- We index encounters by `ℤ`, in physical time. For indexing flights it is
also convenient to work outward along either end; hence `Edge`. -/
@[ext]
structure Edge where
  side : Side
  /-- Number of previous flights, counting outwards. -/
  i : ℕ
  deriving DecidableEq, Inhabited

def Edge.near (e : Edge) : ℤ := e.side.enc e.i
def Edge.far (e : Edge) : ℤ := e.side.enc (e.i + 1)

/-- Encounter index at physical departure. -/
def Edge.src (e : Edge) : ℤ :=
  match e.side with
  | .future => e.near
  | .past => e.far

/-- Encounter index at physical arrival. -/
def Edge.dst (e : Edge) : ℤ :=
  match e.side with
  | .future => e.far
  | .past => e.near

/-- Flight departing (in increasing physical time) from encounter `k`. -/
def edge (k : ℤ) : Edge :=
  match k with
  | .ofNat i => ⟨.future, i⟩
  | .negSucc i => ⟨.past, i⟩

namespace Edge

@[simp] theorem src_future (i : ℕ) : src ⟨.future, i⟩ = i := rfl
@[simp] theorem dst_future (i : ℕ) : dst ⟨.future, i⟩ = ((i + 1 : ℕ) : ℤ) := rfl
@[simp] theorem src_past (i : ℕ) : src ⟨.past, i⟩ = -((i + 1 : ℕ) : ℤ) := rfl
@[simp] theorem dst_past (i : ℕ) : dst ⟨.past, i⟩ = -(i : ℤ) := rfl

theorem dst_eq : ∀ e : Edge, e.dst = e.src + 1
  | ⟨.future, _⟩ => by simp
  | ⟨.past, _⟩ => by simp

@[simp] theorem edge_src : ∀ e : Edge, edge e.src = e
  | ⟨.future, _⟩ => rfl
  | ⟨.past, _⟩ => rfl

@[simp] theorem natAbs_near (e : Edge) : e.near.natAbs = e.i := Side.natAbs_enc ..
@[simp] theorem natAbs_far (e : Edge) : e.far.natAbs = e.i + 1 := Side.natAbs_enc ..

end Edge

@[simp] theorem src_edge (k : ℤ) : (edge k).src = k := by cases k <;> rfl
@[simp] theorem dst_edge (k : ℤ) : (edge k).dst = k + 1 := by rw [Edge.dst_eq, src_edge]

/-- Every encounter lies on one of the two halves (both if central). -/
@[elab_as_elim]
theorem halves {motive : ℤ → Prop} (k : ℤ) (h : ∀ s : Side, ∀ n, motive (s.enc n)) :
    motive k := by
  cases k with
  | ofNat n => exact h .future n
  | negSucc n => exact h .past (n + 1)

/-- Induction along both halves in outward order. -/
theorem outward {M : ℤ → Prop} (h0 : M 0) (step : ∀ e : Edge, M e.near → M e.far)
    (k : ℤ) : M k := by
  refine halves k ?_
  intro s n
  induction n with
  | zero => rw [Side.enc_zero]; exact h0
  | succ n ih => exact step ⟨s, n⟩ ih

/-! ### Incidence indexing

Each pair (edge, side) specifies one terminal: `future` = outgoing terminal
of the encounter at its source, `past` = incoming terminal at destination.
Conversely given an encounter and terminal (`side`), there is a unique
corresponding edge.
-/

/-- Encounter of a given terminal of a flight. -/
def Edge.enc (e : Edge) : Side → ℤ
  | .future => e.src
  | .past => e.dst

/-- Flight using a given terminal. -/
def edgeAt (k : ℤ) : Side → Edge
  | .future => edge k
  | .past => edge (k - 1)

namespace Edge

variable (e : Edge)

@[simp] theorem enc_future : e.enc .future = e.src := rfl
@[simp] theorem enc_past : e.enc .past = e.dst := rfl

@[simp] theorem enc_side : e.enc e.side = e.near := by
  cases e with | mk s => cases s <;> rfl
@[simp] theorem enc_flip : e.enc e.side.flip = e.far := by
  cases e with | mk s => cases s <;> rfl

@[simp] theorem edgeAt_enc : ∀ s : Side, edgeAt (e.enc s) s = e
  | .future => e.edge_src
  | .past => by simp only [enc_past, edgeAt, dst_eq, add_sub_cancel_right, edge_src]

theorem enc_or (s : Side) : e.enc s = e.near ∨ e.enc s = e.far := by
  cases e with | mk b => cases b <;> cases s <;> first | exact .inl rfl | exact .inr rfl

theorem le_natAbs_enc (s : Side) : e.i ≤ (e.enc s).natAbs := by
  rcases e.enc_or s with h | h <;> simp [h]

theorem natAbs_enc_le (s : Side) : (e.enc s).natAbs ≤ e.i + 1 := by
  rcases e.enc_or s with h | h <;> simp [h]

end Edge

@[simp] theorem edgeAt_future (k : ℤ) : edgeAt k .future = edge k := rfl
@[simp] theorem edgeAt_past (k : ℤ) : edgeAt k .past = edge (k - 1) := rfl
@[simp] theorem enc_edgeAt (k : ℤ) : ∀ s : Side, (edgeAt k s).enc s = k
  | .future => src_edge k
  | .past => by simp

theorem edgeAt_i_le (k : ℤ) (s : Side) : (edgeAt k s).i ≤ k.natAbs := by
  simpa only [enc_edgeAt] using (edgeAt k s).le_natAbs_enc s

theorem le_edgeAt_i (k : ℤ) (s : Side) : k.natAbs ≤ (edgeAt k s).i + 1 := by
  simpa only [enc_edgeAt] using (edgeAt k s).natAbs_enc_le s

/-! ## Scale choices -/

/-- Flux exponent $f$. Intended for $N ≥ 5$, $d=2$ or $3$. -/
def fluxPower (N d : ℕ) : ℕ := d * (N - 1) - 1 - bivDim d

/-- With $θ=1/p$. -/
def surplus (N d : ℕ) (θ : ℝ) : ℝ :=
  d * ((N : ℝ) - 4) - bivDim d + 1 - fluxPower N d * θ

/-- Finite palette of reciprocal exponents. -/
structure Palette (r : ℕ) where
  θ : Fin (r + 1) → ℚ
  /-- What to play in the initial blocks on each side. -/
  start : Side → Fin (r + 1)
  /-- Used for setting the scale `V` at the central encounter. -/
  central : Fin (r + 1)
  deriving Inhabited

variable {r : ℕ}

def Palette.Good (p : Palette r) (N d : ℕ) : Prop :=
  ∀ a, 0 < (p.θ a : ℝ) ∧ (p.θ a : ℝ) < 1 / 2 ∧ 0 < surplus N d (p.θ a)

/-- Block schedule on both sides. -/
abbrev Tape (r : ℕ) := Side → ℕ → Fin (r + 1)

def Tape.Prefix (t : Tape r) (p : Palette r) (J : ℕ) : Prop :=
  ∀ s j, j < J → t s j = p.start s

theorem Tape.Prefix.mono {t : Tape r} {p : Palette r} {j i : ℕ}
    (h : t.Prefix p j) (hij : i ≤ j) : t.Prefix p i :=
  fun _ _ hk => h _ _ (hk.trans_le hij)

/-- Shared tempo parameters. -/
structure Theme (r : ℕ) where
  pal : Palette r
  /-- Step in bits. -/
  l : ℕ
  /-- Flights per period (single copy), common to both sides. -/
  P : ℕ
  deriving Inhabited

namespace Theme

variable (t : Theme r)

/-- Flights per block. -/
def K : ℕ := 2 * t.P

/-- Block step in bits. -/
def b : ℕ := t.l * t.K

def R : ℝ := 2 ^ t.l

/-- Outward velocity gain. -/
def g (a : Fin (r + 1)) : ℝ := t.R ^ (t.pal.θ a : ℝ)

/-- Outward gains (length, velocity); in flight units. -/
def gain (a : Fin (r + 1)) : ℝ × ℝ := (t.R / (t.g a) ^ 2, t.g a)

end Theme

/-- Scale choices for all flights of one construction (central index fixed). -/
structure Song (r : ℕ) extends Theme r where
  c : ℕ
  tape : Tape r
  /-- Auxiliary messages to include in processor tags; see `msg`. These allow
  a dither-selected schedule to get started before reading the dither itself
  (the reference layout is needed for that measurement). -/
  label : ℕ → List Bool
  deriving Inhabited

/-- Budget for a ghost prefix in the header at encounter depth `j`. -/
def ghostBits (j : ℕ) : ℕ := 6 * (j + 1).size

namespace Song

variable (s : Song r)

def Prefix (J : ℕ) : Prop := s.tape.Prefix s.pal J

theorem Prefix.mono {s : Song r} {j i : ℕ}
    (h : s.Prefix j) (hij : i ≤ j) : s.Prefix i :=
  Tape.Prefix.mono h hij

/-- Effective tag payload. Truncate here to keep size bounds automatic. -/
def msg (j : ℕ) : List Bool := (s.label j).take (ghostBits j)

/-- Same score through the given depth: for schedules, the depth counts blocks;
for messages, it counts encounters. -/
structure Same (w : Song r) (b : ℕ) : Prop where
  theme : s.toTheme = w.toTheme
  c : s.c = w.c
  tape : ∀ d i, i ≤ b → s.tape d i = w.tape d i
  msg : ∀ i, i ≤ b → s.msg i = w.msg i

theorem Same.mono {s w : Song r} {j b : ℕ} (h : s.Same w b) (le : j ≤ b) :
    s.Same w j :=
  ⟨h.theme, h.c, fun _ _ hi => h.tape _ _ (hi.trans le), fun _ hi => h.msg _ (hi.trans le)⟩

def entry (e : Edge) : Fin (r + 1) :=
  s.tape e.side (e.i / s.K)

/-- Reference key (finite range at fixed theme of positive period and cutoff):
side, slot in block, palette entry, and flight depth (the latter saturated
at the end of the first `J` blocks). -/
def key (J : ℕ) (e : Edge) : Side × ℕ × Fin (r + 1) × ℕ :=
  (e.side, e.i % s.K, s.entry e, min e.i (J * s.K))

/-- Outward step gains (length, velocity); in flight units. -/
def out (e : Edge) : ℝ × ℝ :=
  s.gain (s.entry e)

/-- Gains in increasing physical time. -/
def step (e : Edge) : ℝ × ℝ :=
  match e.side with
  | .future => s.out e
  | .past => (s.out e)⁻¹

def h (k : ℤ) : ℕ := s.c + k.natAbs

/-- Size index in bits; `L = 2^n`. -/
def n (k : ℤ) : ℕ := s.l * s.h k

def L (k : ℤ) : ℝ := 2 ^ (s.n k)

/-- Velocity unit. The flight duration unit `T` is `L/V³`; the encounter duration
unit is `1/V³`. -/
def V (k : ℤ) : ℝ :=
  s.g s.pal.central ^ s.c *
  ∏ i ∈ Finset.range k.natAbs, s.g (s.entry ⟨(edge k).side, i⟩)

def T (k : ℤ) : ℝ := s.L k / (s.V k) ^ 3
def D (k : ℤ) : ℝ := s.L k / (s.V k) ^ 2

end Song

/-! ## Scale change lemmas -/

namespace Theme

variable (t : Theme r) (a : Fin (r + 1))

theorem one_le_R : 1 ≤ t.R := one_le_pow₀ one_le_two

theorem R_pos : 0 < t.R := zero_lt_one.trans_le t.one_le_R

theorem one_lt_R (h : 0 < t.l) : 1 < t.R := one_lt_pow₀ one_lt_two h.ne'

theorem g_pos : 0 < t.g a := Real.rpow_pos_of_pos t.R_pos _

theorem gain_pos : 0 < (t.gain a).1 ∧ 0 < (t.gain a).2 :=
  ⟨div_pos t.R_pos (pow_pos (t.g_pos a) _), t.g_pos a⟩

theorem gain_fst : (t.gain a).1 = t.R ^ (1 - 2 * (t.pal.θ a : ℝ)) := by
  rw [Real.rpow_sub t.R_pos, Real.rpow_one, mul_comm,
    show (2 : ℝ) = (↑(2 : ℕ) : ℝ) from rfl, Real.rpow_mul_natCast t.R_pos.le]
  rfl

theorem gain_eq : (t.gain a).1 * (t.gain a).2 ^ 2 = t.R :=
  div_mul_cancel₀ _ (pow_ne_zero _ (t.g_pos a).ne')

theorem one_le_g (ha : 0 ≤ (t.pal.θ a : ℝ)) : 1 ≤ t.g a := Real.one_le_rpow t.one_le_R ha

theorem one_lt_gain {N d} (hl : 0 < t.l) (hp : t.pal.Good N d) :
    1 < (t.gain a).1 ∧ 1 < (t.gain a).2 := by
  rw [t.gain_fst]
  have : 2 * (t.pal.θ a : ℝ) < 1 := (lt_div_iff₀' zero_lt_two).mp (hp a).2.1
  exact ⟨Real.one_lt_rpow (t.one_lt_R hl) (sub_pos.mpr this),
    Real.one_lt_rpow (t.one_lt_R hl) (hp a).1⟩

end Theme

namespace Song

variable (s : Song r) (e : Edge) (k : ℤ)

theorem h_near : s.h e.near = s.c + e.i := by rw [h, Edge.natAbs_near]
theorem h_far : s.h e.far = s.h e.near + 1 := by
  rw [h_near, h, Edge.natAbs_far, Nat.add_assoc]

theorem n_far : s.n e.far = s.n e.near + s.l := by
  rw [n, h_far, Nat.mul_succ, n]

theorem c_le_h : s.c ≤ s.h k := Nat.le_add_right _ _

theorem natAbs_le_h : k.natAbs ≤ s.h k := Nat.le_add_left _ _

theorem h_le_n (hl : 0 < s.l) : s.h k ≤ s.n k := Nat.le_mul_of_pos_left _ hl

theorem n_shift (j : ℤ) : ((s.n k : ℤ) - s.n (k + j)).natAbs ≤ s.l * j.natAbs := by
  rw [n, n, Nat.cast_mul, Nat.cast_mul, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]
  refine Nat.mul_le_mul_left _ ?_
  unfold h
  omega

theorem one_le_L : 1 ≤ s.L k := one_le_pow₀ one_le_two

theorem L_pos : 0 < s.L k := zero_lt_one.trans_le (s.one_le_L k)

/-- Entry at an edge within a block. -/
theorem entry_block (d : Side) (b i : ℕ) (hi : i < s.K) :
    s.entry ⟨d, s.K * b + i⟩ = s.tape d b := by
  change s.tape d ((_ + _) / s.K) = _
  rw [Nat.add_comm _ i, Nat.add_mul_div_left _ _ ((Nat.zero_le i).trans_lt hi),
    Nat.div_eq_of_lt hi, zero_add]

theorem out_pos : 0 < (s.out e).1 ∧ 0 < (s.out e).2 := s.gain_pos _

theorem out_eq : (s.out e).1 * (s.out e).2 ^ 2 = s.R := s.gain_eq _

theorem step_pos : 0 < (s.step e).1 ∧ 0 < (s.step e).2 := by
  unfold step
  obtain ⟨a, b⟩ := s.out_pos e
  split
  · exact ⟨a, b⟩
  · exact ⟨inv_pos.mpr a, inv_pos.mpr b⟩

theorem L_eq : s.L k = s.R ^ s.h k := pow_mul ..

theorem L_zero : s.L 0 = s.R ^ s.c := s.L_eq 0

theorem L_far : s.L e.far = s.R * s.L e.near := by
  rw [L_eq, L_eq, h_far, pow_succ']

theorem V_side (d : Side) (i : ℕ) :
    s.V (d.enc i) = s.g s.pal.central ^ s.c *
      ∏ j ∈ Finset.range i, (s.out ⟨d, j⟩).2 := by
  rw [V, Side.natAbs_enc]
  cases i with
  | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero]
  | succ => cases d <;> rfl

theorem V_zero : s.V 0 = s.g s.pal.central ^ s.c := by
  rw [V, Int.natAbs_zero, Finset.prod_range_zero, mul_one]

theorem V_far : s.V e.far = (s.out e).2 * s.V e.near := by
  rw [Edge.far, V_side, Finset.prod_range_succ, ← mul_assoc, ← V_side]
  exact mul_comm ..

theorem V_pos : 0 < s.V k :=
  mul_pos (pow_pos (s.g_pos _) _) (Finset.prod_pos (fun _ _ => s.g_pos _))

theorem D_pos : 0 < s.D k := div_pos (s.L_pos k) (pow_pos (s.V_pos k) _)
theorem T_pos : 0 < s.T k := div_pos (s.L_pos k) (pow_pos (s.V_pos k) _)

theorem D_far : s.D e.far = (s.out e).1 * s.D e.near := by
  rw [D, L_far, V_far, mul_pow, mul_div_mul_comm]; rfl

theorem T_eq : s.T k = s.D k / s.V k := by rw [T, D, pow_succ, div_div]

theorem T_far : s.T e.far = ((s.out e).1 / (s.out e).2) * s.T e.near := by
  rw [T_eq, D_far, V_far, mul_div_mul_comm, T_eq]

/-! Steps in increasing physical time. -/

theorem V_step : s.V e.dst = (s.step e).2 * s.V e.src := by
  unfold Edge.dst Edge.src step
  split
  · exact s.V_far e
  · rw [V_far]
    exact (inv_mul_cancel_left₀ (s.out_pos e).2.ne' _).symm

theorem D_step : s.D e.dst = (s.step e).1 * s.D e.src := by
  unfold Edge.dst Edge.src step
  split
  · exact s.D_far e
  · rw [D_far]
    exact (inv_mul_cancel_left₀ (s.out_pos e).1.ne' _).symm

theorem T_step : s.T e.dst = ((s.step e).1 / (s.step e).2) * s.T e.src := by
  rw [T_eq, T_eq, D_step, V_step, mul_div_mul_comm]

theorem D_mul : s.D k * (s.V k) ^ 2 = s.L k :=
  div_mul_cancel₀ _ (pow_ne_zero _ (s.V_pos k).ne')

theorem L_step : s.L e.dst = (s.step e).1 * (s.step e).2 ^ 2 * s.L e.src := by
  rw [← D_mul, D_step, V_step, mul_pow, mul_mul_mul_comm, D_mul]

theorem V_zero_eq : s.V 0 = s.L 0 ^ (s.pal.θ s.pal.central : ℝ) := by
  rw [V_zero, L_zero, ← Real.rpow_natCast_mul s.R_pos.le, mul_comm,
    Real.rpow_mul_natCast s.R_pos.le]
  rfl

/-! Bounds from palette exponents -/

theorem L_rpow_le_V {θ : ℝ} (h : ∀ a, θ ≤ (s.pal.θ a : ℝ)) :
    s.L k ^ θ ≤ s.V k := by
  refine outward (M := fun i => s.L i ^ θ ≤ s.V i) ?_ ?_ k
  · rw [V_zero_eq]
    exact Real.rpow_le_rpow_of_exponent_le (s.one_le_L _) (h _)
  intro e ih
  rw [L_far, Real.mul_rpow s.R_pos.le (s.L_pos _).le, V_far]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le s.one_le_R (h _)) ih
    (Real.rpow_nonneg (s.L_pos _).le _) (s.out_pos _).2.le

theorem V_le_L_rpow {θ : ℝ} (h : ∀ a, (s.pal.θ a : ℝ) ≤ θ) :
    s.V k ≤ s.L k ^ θ := by
  refine outward (M := fun i => s.V i ≤ s.L i ^ θ) ?_ ?_ k
  · rw [V_zero_eq]
    exact Real.rpow_le_rpow_of_exponent_le (s.one_le_L _) (h _)
  intro e ih
  rw [L_far, Real.mul_rpow s.R_pos.le (s.L_pos _).le, V_far]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le s.one_le_R (h _)) ih
    (s.V_pos _).le (Real.rpow_nonneg s.R_pos.le _)

end Song

end One
end OAI.MathematicalPhysics.NewtonianGravity
