module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

/-- Cutoff for finite sums. -/
def cut : ℕ := 9

/-- We use stencils with one central entry and two lists of entries
(think past and future). -/
structure Stencil where
  center : ℝ
  offset : Bool → ℕ → ℤ
  weight : Bool → ℕ → ℝ
  support (d : Bool) (j : ℕ) : j < cut → -(cut : ℤ) ≤ offset d j ∧ offset d j ≤ cut

namespace Stencil

variable (P Q : Stencil)

def leg (d : Bool) (a : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range cut, P.weight d j * a (P.offset d j)

def mass (d : Bool) : ℝ :=
  ∑ j ∈ Finset.range cut, |P.weight d j|

theorem leg_le (d : Bool) {a : ℤ → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A) :
    |P.leg d a| ≤ P.mass d * A := by
  rw [mass, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _))

def eval : (ℤ → ℝ) →ₗ[ℝ] ℝ where
  toFun a := P.center * a 0 + (P.leg false a + P.leg true a)
  map_add' a b := by
    simp only [Pi.add_apply, leg, mul_add, Finset.sum_add_distrib]
    ac_rfl
  map_smul' t a := by
    simp only [RingHom.id_apply, leg, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
      mul_left_comm t]

theorem eval_apply (a : ℤ → ℝ) :
    P.eval a = P.center * a 0 + (P.leg false a + P.leg true a) := rfl

theorem eval_congr {a a' : ℤ → ℝ}
    (h : ∀ i, -(cut : ℤ) ≤ i → i ≤ cut → a i = a' i) : P.eval a = P.eval a' := by
  have legEq (d) : P.leg d a = P.leg d a' :=
    Finset.sum_congr rfl fun j hj =>
      have s := P.support d j (Finset.mem_range.mp hj)
      congrArg (_ * ·) (h _ s.1 s.2)
  rw [eval_apply, eval_apply, legEq, legEq, h 0 (by omega) (by omega)]

theorem eval_bound {a : ℤ → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A) :
    |P.eval a - P.center * a 0| ≤ (P.mass false + P.mass true) * A := by
  rw [eval_apply, add_sub_cancel_left, add_mul]
  exact (abs_add_le ..).trans (add_le_add (P.leg_le _ ha) (P.leg_le _ ha))

private theorem commute_eval (z : ℤ → ℤ → ℝ) :
    P.eval (fun i => Q.eval (z i)) = Q.eval (fun j => P.eval (fun i => z i j)) := by
  let L (d) := ∑ k ∈ Finset.range cut, P.weight d k • z (P.offset d k)
  have h : (fun j => P.eval (fun i => z i j)) = P.center • z 0 + (L false + L true) := by
    funext j
    simp only [eval_apply, leg, L, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h, eval_apply]
  simp only [L, map_add, map_sum, map_smul, smul_eq_mul, leg]

variable {n : ℕ}

/-- Shift lift of a periodic function to ℤ. -/
def lift (a : ZMod n → ℝ) (i : ZMod n) (j : ℤ) : ℝ := a (i + j)

/-- Action on periodic functions of period n. -/
def op : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun a i := P.eval (lift a i)
  map_add' a b := funext fun i => P.eval.map_add (lift a i) (lift b i)
  map_smul' t a := funext fun i => P.eval.map_smul t (lift a i)

theorem op_apply (a : ZMod n → ℝ) (i : ZMod n) : P.op a i = P.eval (lift a i) := rfl

theorem commute (a : ZMod n → ℝ) : P.op (Q.op a) = Q.op (P.op a) := by
  funext i
  refine (commute_eval P Q (fun j => lift a (i+j))).trans ?_
  apply congrArg Q.eval
  funext k
  apply congrArg P.eval
  funext j
  exact congrArg a (add_right_comm _ _ _)

theorem op_bound {a : ZMod n → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A) (i : ZMod n) :
    |P.op a i - P.center * a i| ≤ (P.mass false + P.mass true) * A := by
  have h := P.eval_bound (a := lift a i) (fun _ => ha _)
  rw [show lift a i 0 = a i by rw [lift, Int.cast_zero, add_zero]] at h
  exact h

def delta (n : ℕ) (i : ZMod n) : ℝ := if i = 0 then 1 else 0

theorem delta_abs (i : ZMod n) : |delta n i| ≤ 1 := by
  unfold delta
  split
  · exact (abs_one).le
  · exact abs_zero.trans_le zero_le_one

/-- Evaluate composition on periodic delta at zero. -/
def impulse (n : ℕ) : ℝ :=
  P.eval fun i => Q.eval fun j => if (i+j) % n = 0 then 1 else 0

theorem op_delta (n : ℕ) : P.op (Q.op (delta n)) 0 = P.impulse Q n := by
  apply congrArg P.eval
  funext i
  apply congrArg Q.eval
  funext j
  change delta n (0 + (i : ZMod n) + j) = _
  simp only [delta, zero_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.dvd_iff_emod_eq_zero]

theorem impulse_eq_of_large {n m : ℕ} (hn : 2*cut < n) (hm : 2*cut < m) :
    P.impulse Q n = P.impulse Q m := by
  refine P.eval_congr fun i hi hi' => Q.eval_congr fun j hj hj' => ?_
  have e (d : ℕ) (hd : 2*cut < d) : (i+j) % d = 0 ↔ i+j = 0 :=
    ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_of_emod_eq_zero h) (by omega),
     fun h => by rw [h, Int.zero_emod]⟩
  simp only [e _ hn, e _ hm]

end Stencil

/-- Candidate orbit and tangent sequences, as pairs of half-tails.
The central terms and parameter are determined so as to satisfy
the central equations exactly. Direction flag: false = forward,
true = backward. -/
structure Sample where
  xs : Bool → ℕ → ℝ
  vs : Bool → ℕ → ℝ

/-- Position offset and edge offset used in the stencils. -/
def siteAt (d : Bool) (j : ℕ) : ℤ := if d then -(j : ℤ) else j
def edgeAt (d : Bool) (j : ℕ) : ℤ := if d then -(j : ℤ)-1 else j

namespace Sample

variable (T : Sample)

def q : ℝ := (-0.5) * (T.vs false 0 + T.vs true 0)

def x (d : Bool) : ℕ → ℝ
  | 0 => T.q
  | j+1 => T.xs d j

def v (d : Bool) : ℕ → ℝ
  | 0 => 1
  | j+1 => T.vs d j

@[simp] theorem x_zero (d) : T.x d 0 = T.q := rfl
@[simp] theorem v_zero (d) : T.v d 0 = 1 := rfl

def A : ℝ := T.q ^ 2 + T.x false 1 + T.x true 1

def w (d : Bool) (j : ℕ) : ℝ := T.v d j * T.x d (j+1) + T.x d j * T.v d (j+1)

def resX (d : Bool) (j : ℕ) : ℝ :=
  T.x d (j+1) ^ 2 + T.x d j + T.x d (j+2) - T.A

def resV (d : Bool) (j : ℕ) : ℝ :=
  2 * T.x d (j+1) * T.v d (j+1) + T.v d j + T.v d (j+2)

/-- Site and edge stencils from the truncated sequences, for the direct
(`rev = false`) or mirrored contact. -/
def V (rev : Bool) : Stencil where
  center := 1
  weight d j := T.v (rev ^^ d) (j+1)
  offset d j := siteAt d (j+1)
  support d j h := by unfold siteAt; split <;> omega

def W (rev : Bool) : Stencil where
  center := 0
  weight d j := T.w (rev ^^ d) j
  offset := edgeAt
  support d j h := by unfold edgeAt; split <;> omega

def detCoeff (n : ℕ) : ℝ :=
  (T.W true).impulse (T.V false) n - (T.V true).impulse (T.W false) n

/-- Symmetric sequence. -/
def Symmetric : Prop := T.x false = T.x true ∧ T.v false = T.v true

/-- Exact solution. -/
def Solves : Prop := ∀ d j, T.resX d j = 0 ∧ T.resV d j = 0

/-- Trial bounds. The last two are only used on their respective
arrows (symmetric tangency for the first two arrows; determinant
bound to access an extra displacement on later arrows). -/
structure Checked (asym : Bool) : Prop where
  A_lo : 5.6 ≤ T.A
  A_hi : T.A ≤ 5.8
  x_lo (d j) : 2.28 ≤ |T.x d (j+1)|
  x_hi (d j) : |T.x d (j+1)| ≤ 3.9
  v_hi (d j) : |T.v d (j+1)| ≤ 0.179
  resX (d j) : |T.resX d j| ≤ 1e-12
  resV (d j) : |T.resV d j| ≤ 1e-12
  tail (d j) (hj : 5 ≤ j) : T.x d (j+1) ≤ -2.28
  sign (d) : T.v d 5 ≤ -0.00001
  cut_left (d) : |T.v d cut| ≤ 3e-7
  cut_right (d) : |T.v d (cut+1)| ≤ 3e-7
  vmass (b) : (T.V b).mass false + (T.V b).mass true ≤ 0.5
  wmass (b) : (T.W b).mass false + (T.W b).mass true ≤ 7
  symmetric (h : asym = false) : T.Symmetric
  det (h : asym = true) (n) (hn : 2 ≤ n) (hn' : n ≤ 2*cut+1) : 0.005 ≤ |T.detCoeff n|

/-! ### Test directions detected by the stencils -/

open Stencil

private theorem mod_two (a : ZMod 2 → ℝ) (i : ZMod 2) :
    (T.V true).op a i = (T.V false).op a i := by
  have h (d) : (T.V true).leg d (lift a i) = (T.V false).leg (!d) (lift a i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (siteAt d (j+1) : ZMod 2) = siteAt (!d) (j+1) := by
      cases d <;>
        simp only [siteAt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Int.cast_neg, ZMod.neg_eq_self_mod_two]
    exact congrArg₂ (· * ·) (by cases d <;> rfl) (congrArg (a <| i + ·) e)
  rw [op_apply, op_apply, eval_apply, eval_apply, h, h, add_comm ((T.V false).leg _ _)]
  rfl

variable {T} {asym : Bool} {n : ℕ}

theorem Checked.det_all (h : T.Checked asym) (ha : asym = true) (hn : 2 ≤ n) :
    0.005 ≤ |T.detCoeff n| := by
  by_cases hn' : n ≤ 2*cut+1
  · exact h.det ha n hn hn'
  · have e (P Q : Stencil) : P.impulse Q n = P.impulse Q (2*cut+1) :=
      P.impulse_eq_of_large Q (by omega) (by omega)
    rw [detCoeff, e, e]
    exact h.det ha _ (by unfold cut; decide) le_rfl

end Sample

section

variable {a b A B : ℝ}

theorem abadd (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le ..).trans (add_le_add ha hb)

theorem absub (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub ..).trans (add_le_add ha hb)

theorem abmul (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B :=
  (abs_mul ..).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem abnext (h : |a - b| ≤ A) (hb : |b| ≤ B) : |a| ≤ A + B :=
  sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans h) |>.trans (add_le_add le_rfl hb)

theorem absymm (h : |a - b| ≤ A) : |b - a| ≤ A :=
  (abs_sub_comm ..).trans_le h

end

namespace Sample.Checked

open Stencil

variable {T : Sample} {asym : Bool} {n : ℕ} {a : ZMod n → ℝ} {A : ℝ}

private theorem Vclose (h : T.Checked asym) (b) (ha : ∀ i, |a i| ≤ A) (i) :
    |(T.V b).op a i - a i| ≤ 0.5 * A := by
  have w := (T.V b).op_bound ha i
  rw [show (T.V b).center = 1 from rfl, one_mul] at w
  exact w.trans (mul_le_mul_of_nonneg_right (h.vmass b) ((abs_nonneg _).trans (ha i)))

private theorem Vbound (h : T.Checked asym) (b) (ha : ∀ i, |a i| ≤ A) (i) :
    |(T.V b).op a i| ≤ 1.5 * A :=
  (abnext (h.Vclose b ha i) (ha i)).trans_eq (by ring)

private theorem Wbound (h : T.Checked asym) (b) (ha : ∀ i, |a i| ≤ A) (i) :
    |(T.W b).op a i| ≤ 7 * A := by
  have w := (T.W b).op_bound ha i
  rw [show (T.W b).center = 0 from rfl, zero_mul, sub_zero] at w
  exact w.trans (mul_le_mul_of_nonneg_right (h.wmass b) ((abs_nonneg _).trans (ha i)))

variable [NeZero n]

private theorem maximum (a : ZMod n → ℝ) : ∃ i, ∀ j, |a j| ≤ |a i| := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => |a i|) Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

private theorem Vmirror (h : T.Checked asym) (mirror : Prop) (hm : mirror → n = 2)
    (ha : ∀ i, (mirror → i = 0) → |(T.V false).op a i| ≤ A) :
    |(T.V true).op a 0| ≤ 3 * A := by
  by_cases m : mirror
  · obtain rfl := hm m
    rw [mod_two]
    have w := ha 0 (fun _ => rfl)
    rw [← one_mul A] at w
    exact w.trans (mul_le_mul_of_nonneg_right (by norm_num)
      ((abs_nonneg _).trans (ha 0 (fun _ => rfl))))
  · obtain ⟨i, hi⟩ := maximum a
    have w := abnext (absymm (h.Vclose false hi i)) (ha i (fun h' => (m h').elim))
    exact (h.Vbound true hi 0).trans (by linarith only [w])

private theorem test_det (h : T.Checked asym) (mirror : Prop) (hm : mirror → n = 2)
    {z : ℝ} {t : ZMod n → ℝ} (ht : t = z • (T.V false).op (delta n))
    (ha : ∀ i, (mirror → i = 0) → |(T.V false).op a i - (T.W false).op t i| ≤ A)
    (hb : |(T.V true).op a 0 - (T.W true).op t 0| ≤ A) :
    |z * T.detCoeff n| ≤ 4 * A := by
  let b := a - z • (T.W false).op (delta n)
  have va (i) (hi : mirror → i = 0) : |(T.V false).op b i| ≤ A := by
    have e : (T.V false).op b = (T.V false).op a - (T.W false).op t := by
      rw [ht, map_smul]
      unfold b
      rw [map_sub, map_smul, commute]
    rw [e]
    exact ha i hi
  have w := absub (h.Vmirror mirror hm va) hb
  have e : z * T.detCoeff n =
      (T.V true).op b 0 - ((T.V true).op a 0 - (T.W true).op t 0) := by
    unfold b
    rw [ht, map_sub, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, detCoeff, op_delta, op_delta]
    ring
  rw [e]
  exact w.trans_eq (by ring)

private theorem test_arith {x z : ℝ}
    (h : x ≤ 0.5 * x + (1e-5 * (x + z * 1.5) + 7 * (z * 1.5)))
    (h' : z * 0.005 ≤ 4 * (1e-5 * (x + z * 1.5))) :
    x ≤ 0 ∧ z ≤ 0 := by constructor <;> linarith

/-- Test directions: vary sites arbitrarily (but only common variation
if the source mode is mirror), plus one test variation on edges in the
asymmetric tangency case. If the stencil readings at our station phases
are all small enough, this is the zero direction. -/
theorem detect (h : T.Checked asym) (mirror : Prop) (hm : mirror → n = 2)
    (hn : asym = true → 2 ≤ n)
    {z : ℝ} {t : ZMod n → ℝ} (ht : t = z • (T.V false).op (delta n))
    (hz : asym = false → z = 0) (ha : mirror → ∀ i, a i = a 0)
    (small : ∀ H, 0 ≤ H → (∀ i, |a i| ≤ H) → (∀ i, |t i| ≤ H) →
      (∀ i, (mirror → i = 0) → |(T.V false).op a i - (T.W false).op t i| ≤ 1e-5 * H) ∧
      (asym = true → |(T.V true).op a 0 - (T.W true).op t 0| ≤ 1e-5 * H)) :
    a = 0 ∧ z = 0 := by
  obtain ⟨i, hi, hi0⟩ : ∃ i, (∀ j, |a j| ≤ |a i|) ∧ (mirror → i = 0) := by
    by_cases m : mirror
    · exact ⟨0, fun j => by rw [ha m j], fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := maximum a
      exact ⟨i, hi, fun h' => (m h').elim⟩
  have tb (j) : |t j| ≤ |z| * 1.5 := by
    rw [ht]
    have w := h.Vbound false delta_abs j
    rw [mul_one] at w
    exact abmul le_rfl w
  let H := |a i| + |z| * 1.5
  have hh : 0 ≤ H := add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (tb i))
  obtain ⟨d, d'⟩ := small H hh
    (fun j => le_add_of_le_of_nonneg (hi j) ((abs_nonneg _).trans (tb j)))
    (fun j => le_add_of_nonneg_of_le (abs_nonneg _) (tb j))
  have wz : |z| * 0.005 ≤ 4 * (1e-5 * H) := by
    cases he : asym
    · rw [hz he, abs_zero, zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hh)
    · refine (mul_le_mul_of_nonneg_left (h.det_all he (hn he)) (abs_nonneg _)).trans ?_
      rw [← abs_mul]
      exact h.test_det mirror hm ht d (d' he)
  have wx := abnext (absymm (h.Vclose false hi i))
    (abnext (d i hi0) (h.Wbound false tb i))
  obtain ⟨x0, z0⟩ := test_arith wx wz
  exact ⟨funext (fun j => abs_nonpos_iff.mp ((hi j).trans x0)), abs_nonpos_iff.mp z0⟩

end Sample.Checked

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

namespace Certificate

/-- A decimal representation, mantissa signed. -/
class Code (x : ℝ) where
  m : ℤ
  e : ℕ
  exact : (m : ℝ) = x * 10 ^ e

open Code

variable {x y : ℝ}

abbrev recode (x : ℝ) {y : ℝ} (c : Code x) (h : x = y) : Code y :=
  ⟨@m x c, @e x c, by subst h; exact @Code.exact x c⟩

theorem ten (k : ℕ) : (0 : ℝ) < 10 ^ k :=
  pow_pos (by norm_num) k

local instance : Code 0 := ⟨0, 0, by rw [Int.cast_zero, zero_mul]⟩
local instance : Code 1 := ⟨1, 0, by rw [Int.cast_one, pow_zero, mul_one]⟩

abbrev numeral (n : ℕ) [n.AtLeastTwo] : Code (OfNat.ofNat n) :=
  ⟨n, 0, by rw [Int.cast_natCast, pow_zero, mul_one]; exact Nat.cast_ofNat⟩

local instance : Code 2 := numeral 2
local instance : Code 7 := numeral 7

local instance (n k : ℕ) : Code (OfScientific.ofScientific n true k) :=
  ⟨n, k, by
    rw [Int.cast_natCast, NNRatCast.ofScientific_eq_ite, ite_eq_left rfl,
      NNRat.cast_divNat, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (ten k).ne']⟩

def scaled (x : ℝ) [Code x] (k : ℕ) : ℤ := m x * 10 ^ (k - e x)

theorem scaled_cast [Code x] {k : ℕ} (hk : e x ≤ k) :
    (scaled x k : ℝ) = x * 10 ^ k := by
  rw [scaled, Int.cast_mul, Code.exact, Int.cast_pow, Int.cast_ofNat,
    mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

local instance [Code x] : Code (-x) :=
  ⟨-(m x), e x, by rw [Int.cast_neg, Code.exact, neg_mul]⟩

theorem zero_of_m [Code x] (h : m x = 0) : x = 0 :=
  (mul_eq_zero.mp (show x * 10 ^ (e x) = 0 by rw [← Code.exact, h, Int.cast_zero])).resolve_right
    (ten _).ne'

-- Skip the more expensive addition if the last summand is zero.
local instance plus [Code x] [Code y] : Code (x + y) :=
  if h : m y = 0 then recode x inferInstance (by rw [zero_of_m h, add_zero])
  else ⟨scaled x (max (e x) (e y)) + scaled y (max (e x) (e y)), max (e x) (e y), by
    rw [Int.cast_add, scaled_cast (le_max_left ..), scaled_cast (le_max_right ..), add_mul]⟩

local instance [Code x] [Code y] : Code (x - y) :=
  recode (x + -y) inferInstance (sub_eq_add_neg ..).symm

local instance [Code x] [Code y] : Code (x * y) :=
  if h : m y = 0 then recode 0 inferInstance (by rw [zero_of_m h, mul_zero])
  else ⟨m x * m y, e x + e y, by
    rw [Int.cast_mul, Code.exact, Code.exact, mul_mul_mul_comm, pow_add]⟩

local instance [Code x] : Code (x ^ 2) := recode _ inferInstance (sq _).symm

local instance [Code x] : Code |x| :=
  ⟨|m x|, e x, by rw [Int.cast_abs, Code.exact, abs_mul, abs_of_pos (ten _)]⟩

local instance [cx : Code x] [cy : Code y] (p : Prop) [Decidable p] :
    Code (if p then x else y) :=
  if h : p then recode _ cx (ite_eq_left h).symm
  else recode _ cy (ite_eq_right h).symm

local instance (f : ℕ → ℝ) [hf : ∀ j, Code (f j)] (k : ℕ) :
    Code (∑ j ∈ Finset.range k, f j) :=
  Nat.rec (motive := fun i => Code (∑ j ∈ Finset.range i, f j))
    (recode _ inferInstance (Finset.sum_range_zero _).symm)
    (fun i prev => recode _ (@plus _ _ prev (hf i)) (Finset.sum_range_succ _ _).symm) k

theorem m_nonpos [Code x] : m x ≤ 0 ↔ x ≤ 0 := by
  rw [← Int.cast_nonpos (R := ℝ), Code.exact]
  simpa only [zero_mul] using (mul_le_mul_iff_left₀ (ten (e x)) (b := x) (c := 0))

local instance (priority := 2000) [Code x] [Code y] : Decidable (x ≤ y) :=
  decidable_of_iff (m (x-y) ≤ 0) (m_nonpos.trans sub_nonpos)

/-! ### Data

For each side, pairs (x, v) at sites 1 through 24 of the half-tail,
in units of 10^(-16). After that the data are extended constantly.

For example to generate: numerically solve the simultaneous equations
for orbit and tangent with periodic boundary of period 49 on [-24,24],
normalizing v₀ = 1, A unknown. Initial guess A = 6, x₀ = 0.2, x = 2.5 on
prescribed positive tail sites and -3 on all negative ones, v = 0 on both
tails. Then round to nearest.
-/

def even : List (ℤ × ℤ) :=
  [(28351727083223960, -1701921562689659),
   (-25090856555848436, -349516867513753),
   (-34313727486837481, -52013954637752),
   (-35659224981243452, -7441665476758),
   (-35851197272453506, -1058850056422),
   (-35878501738591597, -150542974190),
   (-35882383561155797, -21401215819),
   (-35882935397396060, -3042352752),
   (-35883013845211396, -432493632),
   (-35883024997164495, -61482247),
   (-35883026582499088, -8740167),
   (-35883026807866401, -1242481),
   (-35883026839904070, -176628),
   (-35883026844458467, -25109),
   (-35883026845105909, -3569),
   (-35883026845197948, -507),
   (-35883026845211032, -72),
   (-35883026845212892, -10),
   (-35883026845213157, -1),
   (-35883026845213194, 0),
   (-35883026845213200, 0),
   (-35883026845213200, 0),
   (-35883026845213200, 0),
   (-35883026845213200, 0)]

def future : List (ℤ × ℤ) :=
  [(27826549574718515, -1725743497427422),
   (-22819281371729084, -395702603117546),
   (-23568272294068549, -80186310585563),
   (23603172991857329, 17732042690085),
   (24187532278578390, -3520183637054),
   (-25776607251720317, -703131620532),
   (-34300642906658268, -104685888689),
   (-35546565616424135, -15027036525),
   (-35724952292752223, -2146019283),
   (-35750418502653930, -306250778),
   (-35754052505873662, -43699413),
   (-35754571043758975, -6235447),
   (-35754645033582952, -889731),
   (-35754655591128666, -126955),
   (-35754657097575718, -18115),
   (-35754657312529338, -2585),
   (-35754657343200883, -369),
   (-35754657347577379, -53),
   (-35754657348201857, -8),
   (-35754657348290964, -1),
   (-35754657348303678, 0),
   (-35754657348305492, 0),
   (-35754657348305751, 0),
   (-35754657348305788, 0)]

def past : List (ℤ × ℤ) :=
  [(28208592998611946, -1709922024905644),
   (-24960067144436261, -353101108014855),
   (-34178850671224433, -52763448059479),
   (-35529078663285462, -7577694409914),
   (-35722454882104030, -1082252095754),
   (-35750062104246178, -154445922411),
   (-35754001650777673, -22038167833),
   (-35754563787270912, -3144615408),
   (-35754643998160605, -448702607),
   (-35754655443385144, -64024988),
   (-35754657076494324, -9135670),
   (-35754657309521252, -1303561),
   (-35754657342771662, -186004),
   (-35754657347516134, -26541),
   (-35754657348193118, -3787),
   (-35754657348289717, -540),
   (-35754657348303500, -77),
   (-35754657348305467, -11),
   (-35754657348305748, -2),
   (-35754657348305788, 0),
   (-35754657348305793, 0),
   (-35754657348305794, 0),
   (-35754657348305794, 0),
   (-35754657348305793, 0)]

def val (i : ℤ) : ℝ := (i : ℝ) / 10^16

local instance (i : ℤ) : Code (val i) :=
  ⟨i, 16, (div_mul_cancel₀ _ (ten _).ne').symm⟩

def entry (asym d : Bool) (j : ℕ) : ℤ × ℤ :=
  let data := if asym then (if d then past else future) else even
  data[min j 23]?.getD (0, 0)

def trial (asym : Bool) : Sample where
  xs d j := val (entry asym d j).1
  vs d j := val (entry asym d j).2

/-! ### Verification -/

section
variable (b d : Bool)

local instance : Code (trial b).q :=
  inferInstanceAs (Code ((-0.5) * (val (entry b false 0).2 + val (entry b true 0).2)))

local instance : ∀ j, Code ((trial b).x d j)
  | 0 => inferInstanceAs (Code (trial b).q)
  | j+1 => inferInstanceAs (Code (val (entry b d j).1))

local instance : ∀ j, Code ((trial b).v d j)
  | 0 => inferInstanceAs (Code 1)
  | j+1 => inferInstanceAs (Code (val (entry b d j).2))

local instance : Code (trial b).A := by unfold Sample.A; infer_instance

local instance (j) : Code ((trial b).resX d j) := by unfold Sample.resX; infer_instance
local instance (j) : Code ((trial b).resV d j) := by unfold Sample.resV; infer_instance

class StencilCode (P : Stencil) where
  center : Code P.center
  weight (d : Bool) (j : ℕ) : Code (P.weight d j)

local instance : StencilCode ((trial b).V d) where
  center := inferInstanceAs (Code 1)
  weight g j := inferInstanceAs (Code ((trial b).v (d ^^ g) (j+1)))

local instance : StencilCode ((trial b).W d) where
  center := inferInstanceAs (Code 0)
  weight g j := by
    change Code ((trial b).w (d ^^ g) j)
    unfold Sample.w
    infer_instance

attribute [reducible, local instance] StencilCode.center StencilCode.weight

variable (P Q : Stencil) [StencilCode P] [StencilCode Q]

local instance : Code (P.mass d) := by unfold Stencil.mass; infer_instance

local instance (f : ℤ → ℝ) [∀ i, Code (f i)] : Code (P.eval f) := by
  change Code (P.center * f 0 + (P.leg false f + P.leg true f))
  unfold Stencil.leg
  infer_instance

local instance (n) : Code (P.impulse Q n) := by unfold Stencil.impulse; infer_instance

local instance (n) : Code ((trial b).detCoeff n) := by unfold Sample.detCoeff; infer_instance

theorem determinant : ∀ n, n ≤ 2*cut+1 → 2 ≤ n → 0.005 ≤ |(trial true).detCoeff n| := by
  decide +kernel

def Row (T : Sample) (d : Bool) (j : ℕ) : Prop :=
  2.28 ≤ |T.x d (j+1)| ∧
  |T.x d (j+1)| ≤ 3.9 ∧
  |T.v d (j+1)| ≤ 0.179 ∧
  |T.resX d j| ≤ 1e-12 ∧
  |T.resV d j| ≤ 1e-12 ∧
  (5 ≤ j → T.x d (j+1) ≤ -2.28)

theorem row_small : ∀ b d j, j ≤ 24 → Row (trial b) d j := by
  unfold Row
  decide +kernel

theorem row (j : ℕ) : Row (trial b) d j := by
  by_cases hj : j ≤ 24
  · exact row_small b d j hj
  · have c : ∀ k, (trial b).x d (j+k) = (trial b).x d (24+k)
          ∧ (trial b).v d (j+k) = (trial b).v d (24+k) := by
      obtain _|j := j
      · exact (hj (by decide)).elim
      intro k
      rw [Nat.succ_add, Nat.succ_add 23]
      have e : entry b d (j+k) = entry b d (23+k) := by
        unfold entry
        rw [min_eq_right (by omega), min_eq_right (by omega)]
      exact ⟨congrArg (fun p : ℤ × ℤ => val p.1) e, congrArg (fun p : ℤ × ℤ => val p.2) e⟩
    unfold Row Sample.resX Sample.resV
    have c₀ := c 0
    rw [Nat.add_zero] at c₀
    rw [c₀.1, c₀.2, (c 1).1, (c 1).2, (c 2).1, (c 2).2,
      show (5 ≤ j) = (5 ≤ 24) from propext (by omega)]
    exact row_small b d 24 le_rfl

theorem checked : (trial b).Checked b where
  A_lo := by revert b; decide +kernel
  A_hi := by revert b; decide +kernel
  x_lo d j := (row b d j).1
  x_hi d j := (row b d j).2.1
  v_hi d j := (row b d j).2.2.1
  resX d j := (row b d j).2.2.2.1
  resV d j := (row b d j).2.2.2.2.1
  tail d j := (row b d j).2.2.2.2.2
  sign := by revert b; decide +kernel
  cut_left := by revert b; decide +kernel
  cut_right := by revert b; decide +kernel
  vmass := by revert b; decide +kernel
  wmass := by revert b; decide +kernel
  symmetric h := by
    subst b
    exact ⟨funext fun j => by cases j <;> rfl, funext fun j => by cases j <;> rfl⟩
  det h n hn hn' := by
    subst b
    exact determinant n hn' hn

end
end Certificate

public theorem exists_checked_sample (asym : Bool) : ∃ T : Sample, T.Checked asym :=
  ⟨_, Certificate.checked asym⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
