module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Building
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Function Set

/-! ## Layout and alphabet -/

/-- Fixed throughout the compiler. -/
structure Layout where
  script : Script
  valid : script.Valid
  R : ℝ
  large : 300 ≤ R

namespace Layout

variable (L : Layout)

/-- One lane per script entry. -/
abbrev Lane := Fin L.script.length

/-- Burst caller labels for mixed commands. -/
abbrev Caller := L.Lane × Fin 8

/-- Timing and burst signs can be set for all lanes; only used for mixed ones. -/
def axis (i : L.Lane) : Axis :=
  match (L.script.get i).1 with
  | .mixed a => a
  | _ => .re

def time (i : L.Lane) := (L.script.get i).2

def negative (c : L.Caller) := burstSign (L.axis c.1) (L.time c.1) c.2

end Layout

variable (L : Layout)

/-- ROM register addresses (read-only operands for additions).
`none` labels the inner pulse counter; `some i` the octet counter for lane `i`. -/
inductive Src
  | one
  | dither
  | ahead (lane : Option L.Lane)
  | back (lane : Option L.Lane)
  | reset (lane : L.Lane)
  deriving DecidableEq, Fintype

inductive Reg
  | count
  | acc
  deriving DecidableEq

instance : Fintype Reg where
  elems := ⟨[Reg.count, .acc], by simp⟩
  complete a := by cases a <;> simp

/-- Data part of a cell. -/
structure Data where
  slow : Bool := false
  rom : Src L → Bool := fun _ => false
  bit : Reg → Bool := fun _ => false
  scratch : Bool := false
  deriving Fintype

structure Cell where
  first : Bool
  last : Bool
  data : Data L
  deriving Fintype

/-- Stack alphabet. Includes caller labels, to be parked off to the left
of the tape. -/
inductive Letter
  | cell (c : Cell L)
  | park (c : L.Caller)
  deriving Fintype

variable {L}

/-! ## Powers and scale parameters -/

def pow2 (i : ℤ) : ℝ := 2 ^ i

namespace pow2

lemma pos (i : ℤ) : 0 < pow2 i := zpow_pos two_pos _
lemma mono : Monotone pow2 := zpow_right_mono₀ one_le_two

lemma zero : pow2 0 = 1 := zpow_zero _
lemma nat (i : ℕ) : pow2 i = 2 ^ i := zpow_natCast ..
lemma neg (i : ℤ) : pow2 (-i) = (pow2 i)⁻¹ := zpow_neg ..

lemma mul (i j : ℤ) : pow2 i * pow2 j = pow2 (i + j) :=
  (zpow_add₀ two_ne_zero i j).symm

lemma cancel (i : ℤ) : pow2 i * pow2 (-i) = 1 := by rw [mul, add_neg_cancel, zero]

lemma sq (i : ℤ) : pow2 i ^ 2 = pow2 (i + i) := by rw [pow_two, mul]

lemma le_one {i : ℤ} (hi : i ≤ 0) : pow2 i ≤ 1 := (mono hi).trans_eq zero

lemma dyad (i : ℤ) : IsDyad (pow2 i) := IsDyad.two_zpow _

lemma large (C : ℝ) : ∃ n : ℕ, C ≤ pow2 n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C one_lt_two
  exact ⟨n, (nat n).symm ▸ hn.le⟩

end pow2

namespace Layout

variable (L)

lemma R_pos : 0 < L.R := by est [L.large]

/-- Radix exponent: we use separated digits in radix `2^β`. -/
def β : ℤ := (pow2.large ((Fintype.card (Letter L) + 1 : ℝ) * 32)).choose + (1 : ℤ)

lemma one_le_β : 1 ≤ L.β := by unfold β; omega

lemma radix_large : (Fintype.card (Letter L) + 1 : ℝ) * 32 ≤ pow2 L.β :=
  (pow2.large _).choose_spec.trans (pow2.mono (le_add_of_nonneg_right (by decide)))

/-- Positive base, for divisibility convenience. -/
def h : ℤ := L.β + 16

lemma h_large : 17 ≤ L.h := by unfold h; have := L.one_le_β; omega

/-- Scale exponent per band cell. -/
def H : ℤ := 48 * L.h

lemma H_room : 4 * L.β + 1 ≤ L.H := by
  unfold H h
  have := L.one_le_β
  omega

lemma H_pos : 0 < L.H := by unfold H; have := L.h_large; omega

end Layout

/-- World of execution. Assumptions here are all we need on the setting.
In particular we aren't encoding Model/Engine hypotheses to decide
where wires must work. -/
structure Run (L : Layout) where
  gates : Set Gate
  s : Setting
  w_pos : 0 < s.w
  wide : 1000 * s.w ≤ s.b
  big : L.R ≤ pow2 s.w

namespace Run

variable (r : Run L)

/-- Exponent at the current band length: (σ = 2^{-T}). -/
def T : ℤ := L.H * r.s.b

def env : Env := ⟨r.s, r.gates, L.R, pow2 (-r.T)⟩

/-- Tape depth of a band boundary. `depth 0` through `depth 4`. -/
def depth (j : ℕ) := r.s.b * j

lemma b_pos : 0 < r.s.b := by have := r.w_pos; have := r.wide; omega

lemma T_pos : 0 < r.T :=
  mul_pos L.H_pos (Int.natCast_pos.mpr r.b_pos)

lemma depth_bound {j : ℕ} (h : j ≤ 4) : r.depth j ≤ r.depth 4 :=
  Nat.mul_le_mul_left _ h

lemma m_pos : 0 < r.s.m := Nat.two_pow_pos _

lemma m_lt : r.s.m < r.s.M :=
  pow_lt_pow_right₀ (by decide) (by have := r.w_pos; have := r.wide; omega)

lemma tiny : r.s.tiny = pow2 (-(r.s.b : ℤ)) := by rw [Setting.tiny, pow2.neg, pow2.nat]

lemma tiny_pos : 0 < r.s.tiny := by rw [r.tiny]; exact pow2.pos _

lemma tiny_le : r.s.tiny ≤ 1 := by rw [r.tiny]; exact pow2.le_one (by omega)

lemma tiny_mul : r.s.tiny * L.R ≤ 1 / 32 := by
  refine (mul_le_mul_of_nonneg_left r.big r.tiny_pos.le).trans ?_
  rw [r.tiny, pow2.mul]
  have e : pow2 (-5) = 1 / 32 := by norm_num [pow2]
  rw [← e]
  exact pow2.mono (by have := r.wide; have := r.w_pos; omega)

/-- Units have room to grow all across the tape. -/
lemma room : L.β * r.depth 4 + r.s.b ≤ r.T := by
  have e : L.β * r.depth 4 + r.s.b = (4 * L.β + 1) * r.s.b := by
    rw [depth, Int.natCast_mul]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right L.H_room (Int.natCast_nonneg _)

/-- At most tiny even after a shift for each cell up to depth `d`. -/
lemma upper {d : ℕ} (hd : d ≤ r.depth 4) : pow2 (-r.T + L.β * d) ≤ r.s.tiny := by
  rw [r.tiny]
  apply pow2.mono
  have hm : L.β * d ≤ L.β * r.depth 4 :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hd) (by have := L.one_le_β; omega)
  have := r.room
  omega

lemma sigma_le : pow2 (-r.T) ≤ r.s.tiny := by
  have h := r.upper (Nat.zero_le _)
  rwa [Int.natCast_zero, mul_zero, add_zero] at h

end Run

/-! ## Digits and stacks -/

/-- We only need the represented value. -/
structure Stack where
  val : ℝ
  bound : |val| ≤ 1 / 32

instance : Zero Stack := ⟨⟨0, by est⟩⟩

namespace Letter

def index (d : Letter L) : Fin (Fintype.card (Letter L)) :=
  Fintype.equivFin _ d

/-- Digit value (before width scaling). -/
def ord (d : Letter L) : ℝ := d.index.val

lemma ord_dyad (d : Letter L) : IsDyad d.ord := IsDyad.natCast _

private lemma ord_lt (d : Letter L) : d.ord < Fintype.card (Letter L) :=
  Nat.cast_lt.mpr d.index.isLt

private lemma ord_lt_step {a b : Letter L} (h : a.index < b.index) :
    a.ord + 1 ≤ b.ord := by
  rw [ord, ← Nat.cast_add_one]
  exact Nat.cast_le.mpr h

/-- Encode a value beneath a letter. -/
def enc (d : Letter L) (x : ℝ) := pow2 (-L.β) * (d.ord + x)

lemma enc_mono (d : Letter L) : Monotone d.enc :=
  fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add_right h _) (pow2.pos _).le

lemma enc_diff (d : Letter L) (x y : ℝ) :
    d.enc (x + y) = d.enc x + pow2 (-L.β) * y := by
  unfold enc
  rw [← add_assoc, mul_add]

lemma enc_zero_dyad (d : Letter L) : IsDyad (d.enc 0) := by
  rw [enc, add_zero]
  exact (pow2.dyad _).mul d.ord_dyad

lemma enc_bound (d : Letter L) {x : ℝ} (hx : |x| ≤ 1) : |d.enc x| ≤ 1 / 32 := by
  have hn : 0 ≤ d.ord := Nat.cast_nonneg _
  have h : |d.ord + x| ≤ pow2 L.β / 32 := by
    est [hn, hx, d.ord_lt, L.radix_large]
  rw [enc, abs_mul, abs_of_pos (pow2.pos _)]
  refine (mul_le_mul_of_nonneg_left h (pow2.pos _).le).trans ?_
  rw [← mul_div_assoc, mul_comm _ (pow2 L.β), pow2.cancel]

/-- Push. -/
def push (d : Letter L) (s : Stack) : Stack :=
  ⟨d.enc s.val, d.enc_bound (s.bound.trans (by est))⟩

/-- Reading/writing strip. -/
def strip (d : Letter L) : Set ℝ :=
  Icc (d.enc (-(1 / 8))) (d.enc (1 / 8))

lemma enc_mem (d : Letter L) {x : ℝ} (h : |x| ≤ 1 / 8) : d.enc x ∈ d.strip := by
  rw [abs_le] at h
  exact ⟨d.enc_mono h.1, d.enc_mono h.2⟩

private lemma sep {a b : Letter L} (h : a.index < b.index) :
    a.enc (1 / 8) < b.enc (-(1 / 8)) :=
  mul_lt_mul_of_pos_left (by est [ord_lt_step h]) (pow2.pos _)

lemma of_mem {a b : Letter L} {x : ℝ} (ha : x ∈ a.strip) (hb : x ∈ b.strip) : a = b := by
  rcases lt_trichotomy a.index b.index with h|h|h
  · exact (sep h).not_ge (hb.1.trans ha.2) |>.elim
  · exact (Fintype.equivFin _).injective h
  · exact (sep h).not_ge (ha.1.trans hb.2) |>.elim

end Letter

/-! ## Gain -/

/-- Horizontal gain. A positive exponent means magnification of x (at
the expense of p), relative to default scale σ. -/
structure Gain where
  sign : Bool
  exp : ℤ

instance : Zero Gain := ⟨⟨false, 0⟩⟩

namespace Gain

def bump (k : Gain) (i : ℤ) : Gain := ⟨k.sign, k.exp + i⟩

lemma bump_zero (k : Gain) : k.bump 0 = k := by rw [bump, add_zero]

lemma bump_bump (k : Gain) (i j : ℤ) : (k.bump i).bump j = k.bump (i + j) := by
  unfold bump
  dsimp only
  rw [add_assoc]

end Gain

lemma polarity_abs (b : Bool) : |polarity b| = 1 := by
  cases b
  · exact abs_one
  · exact (abs_neg 1).trans abs_one

lemma polarity_self (b : Bool) : polarity b * polarity b = 1 := by
  cases b
  · exact one_mul _
  · exact (neg_mul_neg 1 1).trans (one_mul _)

/-! ## Coordinates -/

/-- Make a plane vector in displayed order. -/
def vec (x y p q : ℝ) : Plane := (![x, y], ![p, q])

lemma vec_ext {z w : Plane}
    (hx : z.1 0 = w.1 0) (hy : z.1 1 = w.1 1)
    (hp : z.2 0 = w.2 0) (hq : z.2 1 = w.2 1) :
    z = w :=
  Prod.ext (funext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) (funext (Fin.forall_fin_two.mpr ⟨hp, hq⟩))

lemma vec_x (x y p q : ℝ) : (vec x y p q).1 0 = x := rfl
lemma vec_y (x y p q : ℝ) : (vec x y p q).1 1 = y := rfl
lemma vec_p (x y p q : ℝ) : (vec x y p q).2 0 = p := rfl
lemma vec_q (x y p q : ℝ) : (vec x y p q).2 1 = q := rfl

lemma vec_dyad {x y p q : ℝ} (hx : IsDyad x) (hy : IsDyad y) (hp : IsDyad p) (hq : IsDyad q) :
    DyadPoint (vec x y p q) :=
  ⟨Fin.forall_fin_two.mpr ⟨hx, hy⟩, Fin.forall_fin_two.mpr ⟨hp, hq⟩⟩

lemma plane_norm_le {z : Plane} {c : ℝ}
    (hx : |z.1 0| ≤ c) (hy : |z.1 1| ≤ c) (hp : |z.2 0| ≤ c) (hq : |z.2 1| ≤ c) :
    ‖z‖ ≤ c :=
  plane_norm_le_iff.mpr ⟨Fin.forall_fin_two.mpr ⟨hx, hy⟩, Fin.forall_fin_two.mpr ⟨hp, hq⟩⟩

/-! ## Tape frame -/

namespace Run

variable (r : Run L)

/-- Unit formulas. y units contract, q units expand with tape depth. -/
def ux (k : Gain) : ℝ := polarity k.sign * pow2 (-r.T + k.exp)

def up (k : Gain) : ℝ := polarity k.sign * pow2 (-r.T - k.exp)

def uy (d : ℕ) : ℝ := pow2 (-r.T - L.β * d)

def uq (d : ℕ) : ℝ := pow2 (-r.T + L.β * d)

/-- Local frame at the tape head. First stack on the left, second on the right. -/
def tape (k : Gain) (d : ℕ) (s t : Stack) : Frame :=
  ⟨vec 0 s.val 0 t.val, vec (r.ux k) (r.uy d) (r.up k) (r.uq d)⟩

/-- Frame at a slot. -/
def atSlot (slot : Plane) (k : Gain) (d : ℕ) (s t : Stack) : Frame :=
  (r.tape k d s t).shift slot

/-- Gain within bounds. -/
def Good (k : Gain) := k.exp ∈ Icc (-r.T) r.T

lemma goodZero (b : Bool) : r.Good ⟨b, 0⟩ :=
  ⟨neg_nonpos.mpr r.T_pos.le, r.T_pos.le⟩

lemma abs_ux (k : Gain) : |r.ux k| = pow2 (-r.T + k.exp) := by
  rw [ux, abs_mul, polarity_abs, one_mul, abs_of_pos (pow2.pos _)]

lemma abs_up (k : Gain) : |r.up k| = pow2 (-r.T - k.exp) := by
  rw [up, abs_mul, polarity_abs, one_mul, abs_of_pos (pow2.pos _)]

lemma ux_bump (k : Gain) (i : ℤ) : r.ux (k.bump i) = pow2 i * r.ux k := by
  unfold ux
  rw [mul_left_comm, pow2.mul]
  have e : i + (-r.T + k.exp) = -r.T + (k.bump i).exp := by
    change _ = -r.T + (k.exp + i)
    omega
  rw [e]
  rfl

lemma up_bump (k : Gain) (i : ℤ) : r.up (k.bump i) = pow2 (-i) * r.up k := by
  unfold up
  rw [mul_left_comm, pow2.mul]
  have e : -i + (-r.T - k.exp) = -r.T - (k.bump i).exp := by
    change _ = -r.T - (k.exp + i)
    omega
  rw [e]
  rfl

lemma ux_zero : r.ux 0 = pow2 (-r.T) := by
  change 1 * pow2 (-r.T + 0) = _
  rw [one_mul, add_zero]

lemma up_zero : r.up 0 = pow2 (-r.T) := by
  change 1 * pow2 (-r.T - 0) = _
  rw [one_mul, sub_zero]

lemma uy_zero : r.uy 0 = pow2 (-r.T) := by rw [uy, Int.natCast_zero, mul_zero, sub_zero]
lemma uq_zero : r.uq 0 = pow2 (-r.T) := by rw [uq, Int.natCast_zero, mul_zero, add_zero]

lemma uy_succ (d : ℕ) : r.uy (d + 1) = pow2 (-L.β) * r.uy d := by
  rw [uy, uy, pow2.mul, Int.natCast_add, Int.natCast_one, mul_add, mul_one]
  exact congrArg pow2 (by omega)

lemma uq_succ (d : ℕ) : r.uq d = pow2 (-L.β) * r.uq (d + 1) := by
  rw [uq, uq, pow2.mul, Int.natCast_add, Int.natCast_one, mul_add, mul_one]
  exact congrArg pow2 (by omega)

lemma uy_anti : Antitone r.uy := by
  intro i j h
  apply pow2.mono
  have h' : L.β * i ≤ L.β * j :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (zero_le_one.trans L.one_le_β)
  omega

lemma uy_tiny (d : ℕ) : |r.uy d| ≤ r.s.tiny := by
  rw [abs_of_pos (show 0 < r.uy d from pow2.pos _)]
  exact (r.uy_anti (Nat.zero_le _)).trans (r.uy_zero.le.trans r.sigma_le)

variable {k : Gain} {d : ℕ}

lemma uq_tiny (hd : d ≤ r.depth 4) : |r.uq d| ≤ r.s.tiny := by
  rw [uq, abs_of_pos (pow2.pos _)]
  exact r.upper hd

variable {r}

namespace Good

lemma ux_le (hk : r.Good k) : |r.ux k| ≤ 1 := by
  rw [r.abs_ux]
  exact pow2.le_one (by have := hk.2; omega)

lemma up_le (hk : r.Good k) : |r.up k| ≤ 1 := by
  rw [r.abs_up]
  exact pow2.le_one (sub_nonpos.mpr hk.1)

lemma tape_valid (hk : r.Good k) (hd : d ≤ r.depth 4) (s t : Stack) :
    (r.tape k d s t).Valid r.env.σ := by
  constructor
  · exact plane_norm_le hk.ux_le ((r.uy_tiny d).trans r.tiny_le)
      hk.up_le ((r.uq_tiny hd).trans r.tiny_le)
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change r.ux k * r.up k = pow2 (-r.T) ^ 2
    rw [ux, up, mul_mul_mul_comm, polarity_self, one_mul, pow2.mul, pow2.sq]
    exact congrArg pow2 (by omega)
  · change r.uy d * r.uq d = pow2 (-r.T) ^ 2
    rw [uy, uq, pow2.mul, pow2.sq]
    exact congrArg pow2 (by omega)

lemma valid (hk : r.Good k) (hd : d ≤ r.depth 4) {x : Plane} {s t : Stack} :
    (r.atSlot x k d s t).Valid r.env.σ :=
  (hk.tape_valid hd _ _).shift _

end Good

/-! ### Coordinate formulas and bounds -/

variable (r)

/-- Value of y (local), displaying a test y-coordinate `v`. -/
def Y (d : ℕ) (s : Stack) (v : ℝ) := s.val + r.uy d * v

/-- Value of q (local). -/
def Qval (d : ℕ) (t : Stack) (v : ℝ) := t.val + r.uq d * v

lemma put (k : Gain) (d : ℕ) (s t : Stack) (z : Plane) :
    (r.tape k d s t).put z =
      vec (r.ux k * z.1 0) (r.Y d s (z.1 1)) (r.up k * z.2 0) (r.Qval d t (z.2 1)) :=
  vec_ext (zero_add _) rfl (zero_add _) rfl

lemma Y_push (d : ℕ) (c : Letter L) (s : Stack) (v : ℝ) :
    r.Y (d + 1) (c.push s) v = c.enc (r.Y d s v) := by
  rw [Y, Y, c.enc_diff, uy_succ, mul_assoc]
  rfl

lemma Q_push (d : ℕ) (c : Letter L) (t : Stack) (v : ℝ) :
    r.Qval d (c.push t) v = c.enc (r.Qval (d + 1) t v) := by
  rw [Qval, Qval, c.enc_diff, uq_succ, mul_assoc]
  rfl

private lemma pocket {u v : ℝ} (s : Stack) (hu : |u| ≤ r.s.tiny) (hv : |v| ≤ L.R) :
    |s.val + u * v| ≤ 1 / 8 := by
  calc
    _ ≤ |s.val| + |u| * |v| := by rw [← abs_mul]; exact abs_add_le ..
    _ ≤ 1 / 32 + r.s.tiny * L.R :=
      add_le_add s.bound (mul_le_mul hu hv (abs_nonneg _) r.tiny_pos.le)
    _ ≤ _ := by est [r.tiny_mul]

variable {r} {z : Plane}

lemma Y_le (hz : z ∈ r.env.mask) (d : ℕ) (s : Stack) : |r.Y d s (z.1 1)| ≤ 1 / 8 :=
  r.pocket s (r.uy_tiny d) ((abs_pos_le z 1).trans hz)

lemma Q_le (hz : z ∈ r.env.mask) (hd : d ≤ r.depth 4) (t : Stack) :
    |r.Qval d t (z.2 1)| ≤ 1 / 8 :=
  r.pocket t (r.uq_tiny hd) ((abs_mom_le z 1).trans hz)

private lemma display {u x : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ L.R) : |u * x| ≤ L.R := by
  rw [abs_mul]
  exact (mul_le_mul hu hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma Good.x_le (hk : r.Good k) (hz : z ∈ r.env.mask) : |r.ux k * z.1 0| ≤ L.R :=
  display hk.ux_le ((abs_pos_le z 0).trans hz)

lemma Good.p_le (hk : r.Good k) (hz : z ∈ r.env.mask) : |r.up k * z.2 0| ≤ L.R :=
  display hk.up_le ((abs_mom_le z 0).trans hz)

/-! ### Invariant zones -/

/-- A zone for an invariant. At gain `k`, all tape frames at least
as deep as `d` (up to the end) satisfy it. -/
structure Zone (r : Run L) (P : Frame → Prop) (d : ℕ) (k : Gain) : Prop where
  good : r.Good k
  at_depth : ∀ i, d ≤ i → i ≤ r.depth 4 → ∀ x s t, P (r.atSlot x k i s t)

variable {P : Frame → Prop}

lemma Good.zone (hk : r.Good k) (d : ℕ) : r.Zone (fun _ => True) d k :=
  ⟨hk, fun _ _ _ _ _ _ => trivial⟩

lemma Zone.mono (h : r.Zone P d k) {e : ℕ} (he : d ≤ e) : r.Zone P e k :=
  ⟨h.good, fun i hi => h.at_depth i (he.trans hi)⟩

lemma Zone.here (h : r.Zone P d k) (hd : d ≤ r.depth 4) {x : Plane} {s t : Stack} :
    P (r.atSlot x k d s t) :=
  h.at_depth d le_rfl hd ..

variable (r)

/-- Gain throughout the pulse train of a signed burst. -/
def high (b : Bool) : Gain := ⟨b, r.T - 100 * r.s.w⟩

lemma high_nonneg (b : Bool) : 0 ≤ (r.high b).exp := by
  have hw : (1000 * r.s.w : ℤ) ≤ r.s.b := by exact_mod_cast r.wide
  have hb : (r.s.b : ℤ) ≤ r.T := by
    have he : 1 ≤ L.H := by have := L.H_pos; omega
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) he
  change 0 ≤ r.T - 100 * r.s.w
  omega

lemma high_good (b : Bool) : r.Good (r.high b) :=
  ⟨(neg_nonpos.mpr r.T_pos.le).trans (r.high_nonneg b), sub_le_self _ (by omega)⟩

lemma high_x (b : Bool) : r.ux (r.high b) = polarity b * r.s.h := by
  rw [Setting.h, Setting.N, ← zpow_natCast, ← zpow_mul]
  have e : (r.s.w : ℤ) * (-100) = -r.T + (r.high b).exp := by
    change _ = -r.T + (r.T - 100 * r.s.w)
    omega
  rw [e]
  rfl

lemma high_p (b : Bool) : |r.up (r.high b)| ≤ r.s.tiny := by
  rw [r.abs_up]
  exact (pow2.mono (sub_le_self _ (r.high_nonneg b))).trans r.sigma_le

lemma high_zone (b : Bool) (d : ℕ) :
    r.Zone (Exposed r.env.s b |r.uy d|) d (r.high b) := by
  refine ⟨r.high_good b, fun i hlo hhi x s t => ?_⟩
  refine ⟨r.high_x b, r.uy_tiny i, r.high_p b, r.uq_tiny hhi, ?_⟩
  change |r.uy i| ≤ _
  rw [abs_of_pos (show 0 < r.uy i from pow2.pos _)]
  exact (r.uy_anti hlo).trans (le_abs_self _)

end Run

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

/-!
# Local gates for the forcing tape

Now we develop the one-period moves.

First, helpers for gates which can also be used backwards, including a
general construction with affine maps. Having the inverse gate (on the
image of the forward domain) makes it easy to run a computation backwards.
This does **not** require the gates for the two directions to share any
slots! We're establishing buildability for each direction.

Then:

* idle period;
* tape move: pop on the right, push (possibly new letter) on the left,
  with gain change; or go left using the inverse gate;
* park a caller label off to the left of the tape.

All this is still in the world of `Build`: give us slots and the gates
placed on them, and we guarantee execution.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Set Function

/-! ## Building in either direction -/

inductive Dir
  | fwd
  | rev

/-- Buildability for both directions. For convenience `C` always takes
the placements *in the forward order*. -/
def BiBuild {W I O : Type} (gates : W → Set Gate) (C : Dir → Contract W I O) : Prop :=
  Build gates (C .fwd) ∧ Build gates (fun w y x => C .rev w x y)

/-- A wire, in a specified direction. -/
def Travel (dir : Dir) (E : Env) (K : Set Plane) (P : Frame → Prop)
    (n : ℕ) (u v : Frame) : Prop :=
  match dir with
  | .fwd => Wire E K P n u v
  | .rev => Wire E K P n v u

namespace Travel

variable {dir : Dir} {E : Env} {K : Set Plane} {P : Frame → Prop}
    {n m : ℕ} {u v w : Frame}

lemma fwd (h : Travel .fwd E K P n u v) : Wire E K P n u v := h
lemma rev (h : Travel .rev E K P n u v) : Wire E K P n v u := h

lemma refl (hu : u.Valid E.σ) (hp : P u) : Travel dir E K P 0 u u := by
  cases dir <;> exact Wire.refl hu hp

lemma link (h : Travel dir E K P n u v) (k : Travel dir E K P m v w) :
    Travel dir E K P (n + m) u w := by
  cases dir
  · exact h.fwd.trans k.fwd
  · exact (k.rev.trans h.rev).length (Nat.add_comm ..)

lemma resize (h : Travel dir E K P n u v) (he : n = m) :
    Travel dir E K P m u v := he ▸ h

end Travel

/-- A gate and its inverse data. -/
structure Arc where
  g : Gate
  legal : Legal g
  back : Plane → Plane
  allowed : Allowable back
  undo : LeftInverse back g.go
  convex : Convex ℝ g.target

namespace Arc

def rev (a : Arc) : Gate := ⟨a.g.target, a.back⟩

lemma rev_legal (a : Arc) : Legal a.rev :=
  ⟨a.legal.nonempty.image _, a.legal.target_compact, a.convex, a.allowed⟩

lemma of_target (a : Arc) {z : Plane} (h : z ∈ a.rev.target) : z ∈ a.g.dom := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
  change a.back (a.g.go x) ∈ _
  rwa [a.undo x]

/-- Presence among installed gates (in one direction). -/
def Has (a : Arc) (dir : Dir) (gates : Set Gate) (x y : Plane) : Prop :=
  match dir with
  | .fwd => place a.g x y ∈ gates
  | .rev => place a.rev y x ∈ gates

/-- One way or the other, execute using local checks in the forward direction. -/
lemma Has.travel {E : Env} {K : Set Plane} {P : Frame → Prop}
    {a : Arc} {dir : Dir} {x y : Plane} (h : a.Has dir E.gates x y)
    {u v : Frame} (hd : MapsTo u.put K a.g.dom)
    (he : ∀ z, a.g.go (u.put z) = v.put z)
    (hu : u.Valid E.σ) (hv : v.Valid E.σ)
    (hpu : P (u.shift x)) (hpv : P (v.shift y)) :
    Travel dir E K P 1 (u.shift x) (v.shift y) := by
  cases dir with
  | fwd =>
    exact (place_hop (f := id) h hd he).wire (hu.shift _) (hv.shift _) hpu hpv
  | rev =>
    refine (place_hop h ?_ ?_).wire (hv.shift _) (hu.shift _) hpv hpu
    · exact fun z hz => ⟨u.put z, hd hz, he z⟩
    · intro z
      rw [← he]
      exact a.undo _

end Arc

namespace BiBuild

variable {W I O : Type} {gates : W → Set Gate} {C D : Dir → Contract W I O}

lemma post (hc : BiBuild gates C)
    (h : ∀ dir w x y, C dir w x y → D dir w x y) : BiBuild gates D :=
  ⟨hc.1.post (h .fwd), hc.2.post (fun w y x => h .rev w x y)⟩

lemma link {J : Type} [Finite J]
    {A : Dir → Contract W I J} {B : Dir → Contract W J O}
    (ha : BiBuild gates A) (hb : BiBuild gates B) :
    BiBuild gates (fun dir w x z => ∃ y, A dir w x y ∧ B dir w y z) :=
  ⟨ha.1.link hb.1, (hb.2.link ha.2).post (by
    rintro _ _ _ ⟨_, h, g⟩
    exact ⟨_, g, h⟩)⟩

/-- Prove buildability for both directions from a board of arcs. -/
theorem of_arcs {A H : Type} [Finite A] [Finite H]
    (src : A → I ⊕ H) (dst : A → O ⊕ H)
    (a : A → Arc)
    (hi : Separate src (fun i => (a i).g.dom))
    (ho : Separate dst (fun i => (a i).g.target))
    (h : ∀ dir w x y z, (∀ i, (a i).Has dir (gates w)
        (Sum.elim x z (src i)) (Sum.elim y z (dst i))) → C dir w x y) :
    BiBuild gates C := by
  constructor
  · let b : Board I O := {
      H := H
      A := A
      src := src
      dst := dst
      g := fun i => (a i).g
      legal := fun i => (a i).legal
      inputs := hi
      outputs := ho }
    exact ⟨b, h .fwd⟩
  · let b : Board O I := {
      H := H
      A := A
      src := dst
      dst := src
      g := fun i => (a i).rev
      legal := fun i => (a i).rev_legal
      inputs := ho
      outputs := fun i j e x p q =>
        hi i j e x ((a i).of_target p) ((a j).of_target q) }
    exact ⟨b, fun w y x => h .rev w x y⟩

end BiBuild

/-! ## Boxes -/

structure Range where
  dom : Set ℝ
  nonempty : dom.Nonempty
  compact : IsCompact dom
  convex : Convex ℝ dom

def Range.interval (lo hi : ℝ) (h : lo ≤ hi) : Range :=
  ⟨Icc lo hi, ⟨_, left_mem_Icc.mpr h⟩, isCompact_Icc, convex_Icc _ _⟩

def Range.radius (r : ℝ) (hr : 0 ≤ r) : Range :=
  let e : {x | |x| ≤ r} = Icc (-r) r := Set.ext fun _ => by rw [mem_ofPred, mem_Icc, abs_le]
  ⟨{x | |x| ≤ r}, ⟨0, by simpa only [mem_ofPred_eq, abs_zero] using hr⟩,
    by rw [e]; exact isCompact_Icc, by rw [e]; exact convex_Icc _ _⟩

structure Box where
  x : Range
  y : Range
  p : Range
  q : Range

namespace Box

def dom (b : Box) : Set Plane :=
  {z | z.1 0 ∈ b.x.dom ∧ z.1 1 ∈ b.y.dom ∧
       z.2 0 ∈ b.p.dom ∧ z.2 1 ∈ b.q.dom}

lemma dom_prod (b : Box) :
    b.dom = univ.pi (fun i => (![b.x, b.y] i).dom) ×ˢ
      univ.pi (fun i => (![b.p, b.q] i).dom) := by
  ext z
  rw [mem_prod, mem_univ_pi, mem_univ_pi, Fin.forall_fin_two, Fin.forall_fin_two, and_assoc]
  rfl

lemma nonempty (b : Box) : b.dom.Nonempty := by
  obtain ⟨x, hx⟩ := b.x.nonempty
  obtain ⟨y, hy⟩ := b.y.nonempty
  obtain ⟨p, hp⟩ := b.p.nonempty
  obtain ⟨q, hq⟩ := b.q.nonempty
  exact ⟨vec x y p q, hx, hy, hp, hq⟩

lemma compact (b : Box) : IsCompact b.dom := by
  rw [dom_prod]
  exact (isCompact_univ_pi (fun _ => Range.compact _)).prod
    (isCompact_univ_pi (fun _ => Range.compact _))

lemma convex (b : Box) : Convex ℝ b.dom := by
  rw [dom_prod]
  exact (convex_pi (fun _ _ => Range.convex _)).prod
    (convex_pi (fun _ _ => Range.convex _))

lemma legal (b : Box) {f : Plane → Plane} (hf : Allowable f) :
    Legal ⟨b.dom, f⟩ :=
  ⟨b.nonempty, b.compact, b.convex, hf⟩

end Box

/-! ## Affine arcs -/

/-- A factor and its reciprocal, both dyadic. -/
structure Factor where
  a : ℝ
  b : ℝ
  cancel : a * b = 1
  left : IsDyad a
  right : IsDyad b

namespace Factor

def one : Factor := ⟨1, 1, one_mul _, IsDyad.one, IsDyad.one⟩

def pow (i : ℤ) : Factor :=
  ⟨pow2 i, pow2 (-i), pow2.cancel i, pow2.dyad _, pow2.dyad _⟩

def sign (b : Bool) : Factor :=
  let h : IsDyad (polarity b) := by
    cases b
    · exact IsDyad.one
    · exact IsDyad.one.neg
  ⟨_, _, polarity_self b, h, h⟩

def inv (x : Factor) : Factor :=
  ⟨x.b, x.a, (mul_comm ..).trans x.cancel, x.right, x.left⟩

lemma recip (x : Factor) : x.a⁻¹ = x.b := inv_eq_of_mul_eq_one_right x.cancel
lemma ne (x : Factor) : x.a ≠ 0 := left_ne_zero_of_mul_eq_one x.cancel
lemma recip_ok (x : Factor) : IsDyad x.a⁻¹ := x.recip.symm ▸ x.right

def factors (x y : Factor) : Plane :=
  vec x.a y.a x.b y.b

lemma allowed (x y : Factor) : Allowable (fun z => factors x y * z) := by
  let a : Rn 2 := ![x.a, y.a]
  have e : factors x y = (a, a⁻¹) :=
    vec_ext rfl rfl x.recip.symm y.recip.symm
  rw [e]
  exact Allowable.squeeze a (Fin.forall_fin_two.mpr ⟨x.ne, y.ne⟩)
    (Fin.forall_fin_two.mpr ⟨x.left, y.left⟩)
    (Fin.forall_fin_two.mpr ⟨x.recip_ok, y.recip_ok⟩)

lemma factors_inv (x y : Factor) : factors x.inv y.inv * factors x y = 1 :=
  vec_ext x.inv.cancel y.inv.cancel x.cancel y.cancel

end Factor

/-- Diagonal squeeze followed by offset. -/
def Box.affine (d : Box) (x y : Factor) (v : Plane) (hv : DyadPoint v) : Arc where
  g := ⟨d.dom, fun z => v + Factor.factors x y * z⟩
  legal := d.legal ((Allowable.add_left hv).comp (x.allowed y))
  back := fun z => Factor.factors x.inv y.inv * (z - v)
  allowed := (x.inv.allowed y.inv).comp (Allowable.sub_right hv)
  undo := by
    intro z
    change _ * (v + _ - v) = _
    rw [add_sub_cancel_left, ← mul_assoc, Factor.factors_inv, one_mul]
  convex := by
    have h := (d.convex.linear_image (diagL (Factor.factors x y)).toLinearMap).translate v
    rw [image_image] at h
    exact h

/-! ## Tape box and idle -/

variable (L : Layout)

def big : Range := .radius L.R L.R_pos.le
def small : Range := .radius (1 / 8) (by est)

/-- Box suitable for a single gate, with inputs anywhere in a tape frame. -/
def tapeBox : Box := ⟨big L, small, big L, small⟩

variable {L}

lemma Run.Good.maps {r : Run L} {k : Gain} (hk : r.Good k)
    {d : ℕ} (hd : d ≤ r.depth 4) (s t : Stack) :
    MapsTo (r.tape k d s t).put r.env.mask (tapeBox L).dom := by
  intro z hz
  rw [r.put]
  exact ⟨hk.x_le hz, r.Y_le hz d s, hk.p_le hz, r.Q_le hz hd t⟩

variable (L)

/-- Spend one period at the tape head. -/
theorem idle : Build (W := Run L) (I := Unit) (O := Unit) Run.gates
    (fun r x y =>
      ∀ {P d k}, d ≤ r.depth 4 → r.Zone P d k → ∀ s t,
        Wire r.env r.env.mask P 1 (r.atSlot (x ()) k d s t) (r.atSlot (y ()) k d s t)) := by
  let g : Gate := ⟨(tapeBox L).dom, id⟩
  refine (Build.single g ((tapeBox L).legal Allowable.id)).post ?_
  intro r x y hg P d k hd hk s t
  have hop := place_hop (f := id) (E := r.env)
    hg (hk.good.maps hd s t) (fun _ => rfl)
  exact hop.wire (hk.good.valid hd) (hk.good.valid hd) (hk.here hd) (hk.here hd)

/-! ## Head move -/

variable {L}

namespace Move

def box (a : Letter L) : Box :=
  let q := Range.interval (a.enc (-(1 / 8))) (a.enc (1 / 8)) (a.enc_mono (by est))
  ⟨big L, small, big L, q⟩

/-- Move arc, oriented rightwards. Read `a` from the right stack,
write `b` on the left stack, apply gain increment `i`. -/
def arc (a b : Letter L) (i : ℤ) : Arc :=
  (box a).affine (.pow i) (Factor.pow L.β).inv
    (vec 0 (b.enc 0) 0 (-a.ord))
    (vec_dyad .zero b.enc_zero_dyad .zero a.ord_dyad.neg)

variable {a b : Letter L} {i : ℤ}

lemma read_mem {z : Plane} (hz : z ∈ (arc a b i).g.dom) : z.2 1 ∈ a.strip :=
  hz.2.2.2

private lemma enc_out (y : ℝ) : b.enc 0 + pow2 (-L.β) * y = b.enc y := by
  rw [← b.enc_diff, zero_add]

private lemma enc_in (q : ℝ) : -a.ord + pow2 L.β * a.enc q = q := by
  rw [Letter.enc, ← mul_assoc, pow2.cancel, one_mul, neg_add_cancel_left]

lemma write_mem {z : Plane} (hz : z ∈ (arc a b i).g.target) : z.1 1 ∈ b.strip := by
  obtain ⟨w, hw, rfl⟩ := hz
  change b.enc 0 + pow2 (-L.β) * (w.1 1) ∈ b.strip
  rw [enc_out]
  exact b.enc_mem hw.2.1

variable {r : Run L} {k : Gain} {d : ℕ}

private lemma action (a b : Letter L) (i : ℤ) (s t : Stack) (z : Plane) :
    (arc a b i).g.go ((r.tape k d s (a.push t)).put z) =
      (r.tape (k.bump i) (d + 1) (b.push s) t).put z := by
  rw [r.put, r.put, r.ux_bump, r.up_bump, r.Y_push, r.Q_push]
  apply vec_ext
  · exact (zero_add _).trans (mul_assoc _ _ _).symm
  · exact enc_out _
  · exact (zero_add _).trans (mul_assoc _ _ _).symm
  · exact enc_in _

private lemma dom (hd : d + 1 ≤ r.depth 4) (hk : r.Good k) (s t : Stack) :
    MapsTo (r.tape k d s (a.push t)).put r.env.mask (arc a b i).g.dom := by
  intro z hz
  rw [r.put, r.Q_push]
  exact ⟨hk.x_le hz, r.Y_le hz d s, hk.p_le hz, a.enc_mem (r.Q_le hz hd t)⟩

/-- Execution of a move. -/
theorem travel {dir : Dir} {x y : Plane} {P : Frame → Prop}
    (h : (arc a b i).Has dir r.gates x y)
    (hd : d + 1 ≤ r.depth 4)
    (hk : r.Zone P d k) (hk' : r.Zone P (d + 1) (k.bump i))
    (s t : Stack) :
    Travel dir r.env r.env.mask P 1
      (r.atSlot x k d s (a.push t))
      (r.atSlot y (k.bump i) (d + 1) (b.push s) t) := by
  have hd' := Nat.le_of_succ_le hd
  exact h.travel (dom hd hk.good s t) (action a b i s t)
    (hk.good.tape_valid hd' ..) (hk'.good.tape_valid hd ..) (hk.here hd') (hk'.here hd)

end Move

/-! ## Parking a caller label -/

namespace Parking

variable (L)

/-- Narrower box at depth zero: restrict local y near zero, since
we're going to translate it into the label strip. -/
def box : Box :=
  let h : 0 ≤ pow2 (-L.β) * (1 / 8) := mul_nonneg (pow2.pos _).le (by est)
  ⟨big L, .radius _ h, big L, small⟩

def arc (c : L.Caller) : Arc :=
  (box L).affine (.sign (L.negative c)) .one
    (vec 0 ((Letter.park c).enc 0) 0 0)
    (vec_dyad .zero (Letter.enc_zero_dyad _) .zero .zero)

variable {L}

private lemma into_strip (c : Letter L) {y : ℝ} (hy : |y| ≤ pow2 (-L.β) * (1 / 8)) :
    c.enc 0 + y ∈ c.strip := by
  rw [abs_le] at hy
  have add (z : ℝ) : c.enc 0 + pow2 (-L.β) * z = c.enc z := by
    rw [← c.enc_diff, zero_add]
  constructor
  · rw [← add, mul_neg]
    exact add_le_add le_rfl hy.1
  · rw [← add (1 / 8)]
    exact add_le_add le_rfl hy.2

private lemma mem {c : L.Caller} {z : Plane} (hz : z ∈ (arc L c).g.target) :
    z.1 1 ∈ (Letter.park c).strip := by
  obtain ⟨w, hw, rfl⟩ := hz
  change (Letter.park c).enc 0 + 1 * w.1 1 ∈ _
  rw [one_mul]
  exact into_strip _ hw.2.1

variable {r : Run L}

private lemma y_bound {v : ℝ} (hv : |v| ≤ L.R) :
    |r.Y 0 0 v| ≤ pow2 (-L.β) * (1 / 8) := by
  have d : 1 ≤ r.depth 4 := Nat.mul_pos r.b_pos (by decide)
  have hσ := r.upper d
  rw [Int.natCast_one, mul_one] at hσ
  have h : pow2 (-r.T + L.β) * |v| ≤ 1 / 8 :=
    (mul_le_mul hσ hv (abs_nonneg _) r.tiny_pos.le).trans (r.tiny_mul.trans (by est))
  calc
    _ = pow2 (-r.T) * |v| := by
      rw [Run.Y, r.uy_zero, show (0 : Stack).val = 0 from rfl, zero_add, abs_mul,
        abs_of_pos (pow2.pos _)]
    _ = pow2 (-L.β) * (pow2 (-r.T + L.β) * |v|) := by
      rw [← mul_assoc, pow2.mul, show -L.β + (-r.T + L.β) = -r.T by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow2.pos _).le

private lemma dom (c : L.Caller) (t : Stack) :
    MapsTo (r.tape 0 0 0 t).put r.env.mask (arc L c).g.dom := by
  intro z hz
  rw [r.put]
  have hk := r.goodZero false
  exact ⟨hk.x_le hz, y_bound ((abs_pos_le z 1).trans hz), hk.p_le hz,
    r.Q_le hz (Nat.zero_le _) t⟩

private lemma axis (x s v : ℝ) :
    0 + x * (1 * s * v) = x * s * v := by rw [zero_add, one_mul, mul_assoc]

def label (c : L.Caller) : Stack := (Letter.park c).push 0

private lemma action (c : L.Caller) (t : Stack) (z : Plane) :
    (arc L c).g.go ((r.tape 0 0 0 t).put z) =
      (r.tape ⟨L.negative c, 0⟩ 0 (label c) t).put z := by
  rw [r.put, r.put]
  apply vec_ext
  · exact axis _ _ _
  · change (label c).val + 1 * (0 + r.uy 0 * z.1 1) = _
    rw [one_mul, zero_add]
    rfl
  · exact axis _ _ _
  · exact (zero_add _).trans (one_mul _)

/-- On entry depth zero, nothing on the left (zero y-center), gain zero.
On exit the label is stored there and the first pair has the desired sign.
Ports in the `BiBuild` convention. -/
def task (L : Layout) (dir : Dir) : Contract (Run L) L.Caller Unit :=
  fun r x y =>
    ∀ c t, Travel dir r.env r.env.mask (fun _ => True) 1
      (r.atSlot (x c) 0 0 0 t)
      (r.atSlot (y ()) ⟨L.negative c, 0⟩ 0 (label c) t)

theorem build (L : Layout) : BiBuild Run.gates (task L) := by
  refine BiBuild.of_arcs (H := Empty) Sum.inl (fun _ => .inl ()) (arc L) ?_ ?_ ?_
  · exact fun _ _ e _ _ _ => Sum.inl.inj e
  · intro _ _ _ _ hc hd
    exact Letter.park.inj (Letter.of_mem (mem hc) (mem hd))
  intro dir r x y z has c t
  exact (has c).travel (dom c t) (action c t)
    ((r.goodZero false).tape_valid (Nat.zero_le _) ..)
    ((r.goodZero _).tape_valid (Nat.zero_le _) ..) trivial trivial

end Parking

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine
