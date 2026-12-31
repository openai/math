module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.LiftBasic
public import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring

/-!
# Amplifying precision by tilting a shear

For axes x, y from distinct pairs the Hamiltonian monomials in x, y
generate commuting shears, also at the level of lifts.
Tilting = a pullback making x into x+by. By combining tilted
monomials we can amplify precision using coefficients b
that by themselves have only shallow precision.

Here all identities are exact products (no higher-order terms).
We need to synthesize specific dyadic numbers, so take care not to
incur an odd factor even in the cubic identity.

Applied both to exact minting and to approximate linear synthesis.
To emphasize the use of fixed finite compositions, we state this over
an arbitrary index type (`I`): the input exponents can vary over the indices,
and the families of maps we can produce form a submonoid. Only a bounded residue
of the exponent is needed in addition to the scale for a coarse shear.

* `deepen`: from root shears at ±k and short roots also scaled by
  coarse dyadic, get roots at `C·2^(-p)` for a deeper exponent p.
* `deepenOne`: case k=1; achieve precisely `2^(-p)`.
* `deepenCubic`: cubic version for k=1, using deep short roots.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Synth

variable {K : Type*}

section
variable [CommRing K]

def signed (neg : Bool) (a : K) : K := bif neg then -a else a

@[simp] theorem signed_false (a : K) : signed false a = a := rfl
@[simp] theorem signed_true (a : K) : signed true a = -a := rfl
@[simp] theorem signed_not (n) (a : K) : signed (!n) a = -signed n a := by cases n <;> simp

theorem signed_mul (n) (a b : K) : signed n a * b = signed n (a * b) := by
  cases n
  · rfl
  · exact neg_mul _ _

theorem mul_signed (n) (a b : K) : a * signed n b = signed n (a * b) := by
  cases n
  · rfl
  · exact mul_neg _ _

theorem signed_xor (n m) (a : K) : signed (n ^^ m) a = signed n (signed m a) := by
  cases n <;> cases m <;> simp

end

variable {d : ℕ} [CommRing K] {x y : Axis d}

open Root Shape Lift Pairs

/-- A short-root shear adding by to x. -/
def pull (x y : Axis d) (b : K) : Sp d K :=
  (short x.swap y).sp (signed x.isRight b)

theorem pull_neg (x y : Axis d) (b : K) : pull x y (-b) = (pull x y b)⁻¹ := by
  rw [pull, pull, ← sp_neg]
  cases x.isRight <;> rfl

section
variable (h : x.pair ≠ y.pair) (b : K) (z : Pairs d K)

include h

theorem pull_fst : pull x y b z x = z x + b * z y := by
  rw [pull, sp_apply, step, Root.shape, X, ite_eq_right (by simpa using h)]
  simp only [Pi.add_apply, Pi.smul_apply, Axis.vec_of_ne h.symm, mul_zero, zero_add,
    smul_eq_mul, Axis.vec_apply, Sum.swap_swap, ite_eq_left]
  cases x <;> simp [Axis.sign]

theorem pull_snd : pull x y b z y = z y := by
  rw [pull, sp_apply, Root.shape]
  apply step_driver
  rw [drivers, ite_eq_right (by simpa using h)]
  simp

theorem pull_vec : (pull x y b)⁻¹ x.vec = x.vec + b • y.vec :=
  Sp.bracket_ext fun w => by
    rw [← (pull x y b).bracket_apply, Sp.apply_inv_apply, bracket_vec_left, pull_fst h,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bracket_vec_left,
      bracket_vec_left, smul_eq_mul]

end

def tilt (x y : Axis d) (b : K) (F : Lift d K) : Lift d K :=
  (linear (pull x y b))⁻¹ * F * linear (pull x y b)

/-! ## Two-variable fibers -/

variable [Algebra ℚ K]

/-- Lift formulas in terms of a vector field in the span of
the commuting vectors of the two axes. `c` reflects the
degree of the underlying homogeneous Hamiltonian. -/
structure Fiber (c : ℚ) (x y : Axis d) (F : Lift d K) (U V : K → K → K) : Prop where
  f (z) : F.f z = z + (U (z x) (z y) • x.vec + V (z x) (z y) • y.vec)
  k (z) : F.k z = c • (U (z x) (z y) * z x + V (z x) (z y) * z y)

namespace Fiber

variable {c : ℚ} {F G : Lift d K} {U V U' V' : K → K → K}

theorem eq (a : Fiber c x y F U V) (b : Fiber c x y G U' V')
    (h : ∀ s t, U s t = U' s t) (h' : ∀ s t, V s t = V' s t) :
    F = G :=
  Lift.ext (fun z => by rw [a.f, b.f, h, h']) (fun z => by rw [a.k, b.k, h, h'])

theorem swap (a : Fiber c x y F U V) :
    Fiber c y x F (fun s t => V t s) (fun s t => U t s) :=
  ⟨fun z => by rw [a.f, add_comm (_ • _)],
    fun z => by rw [a.k, add_comm]⟩

theorem mul (h : x.pair ≠ y.pair) (a : Fiber c x y F U V) (b : Fiber c x y G U' V') :
    Fiber c x y (F * G) (fun s t => U s t + U' s t) (fun s t => V s t + V' s t) := by
  have hx (z) : G.f z x = z x := by simp [b.f, Axis.vec_of_ne h.symm]
  have hy (z) : G.f z y = z y := by simp [b.f, Axis.vec_of_ne h]
  constructor
  · intro z
    rw [f_mul, Equiv.Perm.mul_apply, a.f, hx, hy, b.f, add_assoc, add_comm (_ + _) (_ + _),
      add_add_add_comm, add_smul, add_smul]
  · intro z
    rw [k_mul, a.k, hx, hy, b.k, add_comm, ← smul_add, add_add_add_comm, add_mul, add_mul]

theorem long (x y : Axis d) (a : K) :
    Fiber 0 x y ((quad x).lift a) (fun s _ => a * s) (fun _ _ => 0) :=
  ⟨fun z => by rw [f_lift, step, X, smul_smul, zero_smul, add_zero],
    fun z => by rw [k_lift, contact, mul_zero, zero_smul]⟩

theorem short (h : x.pair ≠ y.pair) (a : K) :
    Fiber 0 x y ((mix x y).lift a) (fun _ t => a * t) (fun s _ => a * s) :=
  ⟨fun z => by rw [f_lift, step, X, ite_eq_right h, smul_add, smul_smul, smul_smul, add_comm (_ • _)],
    fun z => by rw [k_lift, contact, mul_zero, zero_smul]⟩

theorem cubic (x y : Axis d) (a : K) :
    Fiber (-1 / 6) x y ((cubic x).lift a) (fun s _ => a * s ^ 2) (fun _ _ => 0) :=
  ⟨fun z => by rw [f_lift, step, X, smul_smul, zero_smul, add_zero],
    fun z => by rw [k_lift, contact, zero_mul, add_zero, mul_assoc, ← pow_succ, mul_smul_comm]⟩

theorem tilted (h : x.pair ≠ y.pair) (b : K)
    (a : Fiber c x y F U (fun _ _ => 0)) :
    Fiber c x y (tilt x y b F) (fun s t => U (s + b * t) t) (fun s t => U (s + b * t) t * b) := by
  rw [tilt, ← map_inv]
  constructor
  · intro z
    change (pull x y b)⁻¹ (F.f (pull x y b z)) = _
    rw [a.f, pull_fst h, pull_snd h, zero_smul, add_zero, map_add, map_smul, Sp.inv_apply_apply,
      pull_vec h, smul_add, smul_smul]
  · intro z
    rw [k_mul, k_mul, k_linear, k_linear, zero_add, add_zero, f_linear, a.k, pull_fst h, pull_snd h,
      zero_mul, add_zero, mul_add, mul_assoc]

end Fiber

/-! ## High precision from conjugation -/

section
variable (h : x.pair ≠ y.pair)
include h

/-- Add opposite tilts and subtract twice the untilted Hamiltonian. -/
theorem amplify (a b : K) :
    tilt x y b ((quad x).lift a) *
      tilt x y (-b) ((quad x).lift a) *
      ((quad x).lift (-a) * (quad x).lift (-a)) =
        (quad y).lift (2 * b ^ 2 * a) := by
  have base := Fiber.long x y a
  have neg := Fiber.long x y (-a)
  refine ((Fiber.mul h (base.tilted h b) (base.tilted h (-b))).mul h
    (neg.mul h neg)).eq (Fiber.long y x _).swap ?_ ?_ <;> intros <;> ring

/-- Subtract opposite tilts. -/
theorem toShort (a b : K) :
    tilt x y b ((quad x).lift a) *
      tilt x y (-b) ((quad x).lift (-a)) =
        (mix x y).lift (2 * b * a) := by
  refine (Fiber.mul h ((Fiber.long x y a).tilted h b)
    ((Fiber.long x y (-a)).tilted h (-b))).eq (Fiber.short h _) ?_ ?_ <;> intros <;> ring

/-- (x+a²y)³−(x−a²y)³−((y+ax)³+(y−ax)³−2y³) = 2a⁶y³. -/
theorem toCubic (a c : K) :
    tilt x y (a ^ 2) ((cubic x).lift c) *
      tilt x y (-(a ^ 2)) ((cubic x).lift (-c)) *
      (tilt y x a ((cubic y).lift (-c)) *
        tilt y x (-a) ((cubic y).lift (-c)) *
        ((cubic y).lift c * (cubic y).lift c)) = (cubic y).lift (2 * a ^ 6 * c) := by
  have p := Fiber.cubic x y c
  have q := Fiber.cubic x y (-c)
  have r := Fiber.cubic y x c
  have s := Fiber.cubic y x (-c)
  have g := h.symm
  refine (Fiber.mul h (Fiber.mul h (p.tilted h (a ^ 2)) (q.tilted h (-(a ^ 2))))
    ((Fiber.mul g (s.tilted g a) (s.tilted g (-a))).mul g (r.mul g r)).swap).eq
    (Fiber.cubic y x _).swap ?_ ?_ <;> intros <;> ring

theorem tilt_lin (u b : K) :
    tilt x y b ((lin x).lift u) = translate (u • x.vec + (u * b) • y.vec) := by
  rw [tilt, ← map_inv, lift_lin, linear_translate, map_inv, inv_mul_cancel_right,
    map_smul, pull_vec h, smul_add, smul_smul]

theorem toLin (u b : K) :
    (lin x).lift (-u) * tilt x y b ((lin x).lift u) =
      (lin y).lift (u * b) := by
  rw [tilt_lin h, translate_add, lift_neg, lift_lin, lift_lin, inv_mul_cancel_left]
  simp [Axis.vec_of_ne h]

end

theorem translate_comm (v w : Pairs d K) :
    translate v * translate w * translate (-v) * translate (-w) = central (bracket v w) := by
  rw [translate_mul, mul_assoc (central _), translate_mul, add_right_comm v w, add_neg_cancel,
    zero_add,
    ← mul_assoc, ← central_add, translate_neg, mul_inv_cancel_right, map_neg, map_add,
    LinearMap.add_apply, bracket_self, zero_add, bracket_swap, ← add_smul, add_halves, one_smul]

/-- Choose y a q-axis so the positive unit has the right sign. -/
theorem toCt {i : Fin d} (h : x.pair ≠ i) (u b : K) :
    tilt x (.inl i) b ((lin x).lift u) *
      (lin (.inr i)).lift u *
      tilt x (.inl i) b ((lin x).lift (-u)) *
      (lin (.inr i)).lift (-u) = ct.lift (u ^ 2 * b) := by
  have hq : x.pair ≠ Axis.pair (.inl i) := h
  have hp : x.pair ≠ Axis.pair (.inr i) := h
  rw [tilt_lin hq, tilt_lin hq, lift_lin, lift_lin, neg_mul, neg_smul, neg_smul, neg_smul,
    ← neg_add, translate_comm, lift_ct]
  simp [Axis.vec_of_ne hp, Axis.vec_apply, Axis.sign, sq, mul_assoc]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Synth

/-! ## Synthesizing deep coefficients -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Synth

/-- A finite-dispatch principle. -/
theorem dispatch {I X Z : Type*} {P : (I → X) → Prop} [DecidableEq Z] (z : I → Z)
    (mux : ∀ c, ∀ {f g}, P f → P g → P (fun i => if z i = c then f i else g i))
    (S : Finset Z) (hz : ∀ i, z i ∈ S) (c₀ : Z) (f : Z → I → X)
    (hf : ∀ c, P (f c)) :
    P (fun i => f (z i) i) := by
  suffices hu : ∀ s : Finset Z, P (fun i => if z i ∈ s then f (z i) i else f c₀ i) by
    simpa only [hz, ite_true] using hu S
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hf c₀
  | @insert c s _ ih =>
    refine Eq.mp (congrArg P ?_) (mux c (hf c) ih)
    funext i
    by_cases h : z i = c <;> simp [h]

variable {d : ℕ}

theorem another (hd : 2 ≤ d) (y : Axis d) : ∃ x : Axis d, x.pair ≠ y.pair := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  by_cases h : a = y.pair
  · exact ⟨.inl b, by rw [← h]; exact Fin.ne_of_val_ne (by simp [a, b])⟩
  · exact ⟨.inl a, h⟩

variable {I K : Type*}

/-- The families of lifts that we can make. -/
structure Supply (I : Type*) (d : ℕ) (K : Type*) [CommRing K] where
  has : (I → Lift d K) → Prop
  one : has (fun _ => 1)
  mul : ∀ {f g}, has f → has g → has (fun i => f i * g i)

namespace Supply

open Shape Root Lift
variable [CommRing K] (S : Supply I d K)

theorem congr {f g : I → Lift d K} (hf : S.has f) (h : ∀ i, f i = g i) : S.has g :=
  funext h ▸ hf

/-- Ability to branch on tests of `z`. -/
def Tests {Z : Type*} [DecidableEq Z] (z : I → Z) : Prop :=
  ∀ c, ∀ {f g}, S.has f → S.has g → S.has (fun i => if z i = c then f i else g i)

variable [Algebra ℚ K]

/-- Both signs at indicated coefficient. -/
def Gives (s : Shape d) (a : I → K) : Prop :=
  ∀ n, S.has fun i => s.lift (signed n (a i))

theorem gives_trivial {x y : Axis d} (h : x.pair = y.pair) (a : I → K) :
    S.Gives (mix x y) a :=
  fun _ => S.congr S.one fun _ => (lift_mix_zero h _).symm

namespace Gives

variable {S} {s : Shape d} {a b : I → K} {x y : Axis d}

theorem congr (h : S.Gives s a) (e : ∀ i, a i = b i) : S.Gives s b := funext e ▸ h

theorem opposite (h : S.Gives s a) (n) : S.has (fun i => s.lift (-signed n (a i))) := by
  simpa only [signed_not] using h (!n)

theorem repeatNat (h : S.Gives s a) (m : ℕ) :
    S.Gives s (fun i => m * a i) := by
  intro n
  induction m with
  | zero =>
    refine S.congr S.one fun i => ?_
    rw [← mul_signed, Nat.cast_zero, zero_mul, lift_zero]
  | succ m ih =>
    refine S.congr (S.mul ih (h n)) fun i => ?_
    rw [← lift_add, ← mul_signed, ← mul_signed, Nat.cast_succ, add_mul, one_mul]

theorem powTwo (h : S.Gives s a) (m : ℕ) : S.Gives s (fun i => 2 ^ m * a i) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.repeatNat (2 ^ m)

theorem powTwo_var (h : S.Gives s a) {r : I → ℕ} {m : ℕ} (test : S.Tests r)
    (hr : ∀ i, r i ≤ m) : S.Gives s (fun i => 2 ^ r i * a i) :=
  fun n => dispatch r test (Finset.range (m + 1))
    (fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hr i)))
    0 (fun c i => s.lift (signed n (2 ^ c * a i))) (fun c => h.powTwo c n)

/-! Applying tilt identities -/

theorem has_pull (h : S.Gives (mix x.swap y) b) (n) :
    S.has (fun i => linear (pull x y (signed n (b i)))) := by
  refine S.congr (h (x.isRight ^^ n)) fun i => ?_
  rw [pull, linear_sp, Root.shape, signed_xor]

theorem tilted {f} (h : S.Gives (mix x.swap y) b) (n) (hf : S.has f) :
    S.has (fun i => tilt x y (signed n (b i)) (f i)) := by
  refine S.congr (S.mul (S.mul (h.has_pull (!n)) hf) (h.has_pull n)) fun i => ?_
  rw [signed_not, pull_neg, map_inv, tilt]

theorem amp (ha : S.Gives (quad x) a) (hne : x.pair ≠ y.pair)
    (hb : S.Gives (mix x.swap y) b) :
    S.Gives (quad y) (fun i => 2 * b i ^ 2 * a i) := by
  intro n
  have hp := hb.tilted false (ha n)
  have hq := hb.tilted true (ha n)
  have hn := ha.opposite n
  refine S.congr (S.mul (S.mul hp hq) (S.mul hn hn)) fun i => ?_
  rw [signed_false, signed_true, amplify hne, mul_signed]

theorem short (ha : S.Gives (quad x) a) (hne : x.pair ≠ y.pair)
    (hb : S.Gives (mix x.swap y) b) :
    S.Gives (mix x y) (fun i => 2 * b i * a i) := by
  intro n
  refine S.congr (S.mul (hb.tilted false (ha n)) (hb.tilted true (ha.opposite n))) fun i => ?_
  rw [signed_false, signed_true, toShort hne, mul_signed]

theorem cubic (hne : x.pair ≠ y.pair)
    (hx : S.Gives (cubic x) b) (hy : S.Gives (cubic y) b)
    (h₁ : S.Gives (mix y.swap x) a) (h₂ : S.Gives (mix x.swap y) (fun i => a i ^ 2)) :
    S.Gives (cubic y) (fun i => 2 * a i ^ 6 * b i) := by
  intro n
  have h := S.mul (h₂.tilted false (hx n)) (h₂.tilted true (hx.opposite n))
  have g := S.mul (h₁.tilted false (hy.opposite n)) (h₁.tilted true (hy.opposite n))
  refine S.congr (S.mul h (S.mul g (S.mul (hy n) (hy n)))) fun i => ?_
  rw [signed_false, signed_false, signed_true, signed_true, toCubic hne, mul_signed]

end Gives

theorem amplify_all (hd : 2 ≤ d) (k : ℕ) (b : I → K)
    (base : ∀ r : Root d, S.Gives r.shape (fun _ => k))
    (coarse : ∀ x y, S.Gives (mix x y) b) (J : ℕ) (r : Root d) :
    S.Gives r.shape (fun i => 2 * k * ((2 * b i ^ 2) ^ J * k)) := by
  have step (m : ℕ) (y) : S.Gives (quad y) (fun i => (2 * b i ^ 2) ^ m * k) := by
    induction m generalizing y with
    | zero =>
      simpa only [Root.shape, pow_zero, one_mul] using base (.long y)
    | succ m ih =>
      obtain ⟨x, h⟩ := another hd y
      refine ((ih x).amp h (coarse _ _)).congr fun i => ?_
      rw [← mul_assoc, ← pow_succ']
  cases r with
  | long x =>
    simpa only [Root.shape, Nat.cast_mul, Nat.cast_ofNat] using (step J x).repeatNat (2 * k)
  | short x y =>
    by_cases h : x.pair = y.pair
    · exact S.gives_trivial h _
    · exact (step J x).short h (base (.short _ _))

end Supply

/-! ## Aligning binary exponents -/

def roundUp (m p : ℕ) : ℕ := p / m + 1
def slack (m p : ℕ) : ℕ := m - p % m

theorem slack_le (m p) : slack m p ≤ m := Nat.sub_le ..

theorem aligned {m : ℕ} (hm : 0 < m) (p : ℕ) :
    m * roundUp m p = slack m p + p := by
  rw [roundUp, Nat.mul_succ, slack]
  have := Nat.mod_add_div p m
  have := Nat.mod_lt p hm
  omega

/-- Fixed charge from the synthesis generators and number of stages. -/
def fee (k J : ℕ) : ℕ := (2 * k ^ 2) ^ (J + 1)

def height (k J : ℕ) : ℕ → ℕ := roundUp (2 * k * J)

variable [Field K] [CharZero K]

private theorem cancel_bits (n p : ℕ) :
    (2 : K) ^ n * (2 ^ (n + p))⁻¹ = (2 ^ p)⁻¹ := by
  rw [pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (OfNat.ofNat_ne_zero (R := K) 2)), one_mul]

omit [CharZero K] in
private theorem exponent_calc (k J h : ℕ) :
    (2 : K) * k * ((2 * (k * (2 ^ (k * h))⁻¹) ^ 2) ^ J * k) =
      fee k J * (2 ^ (2 * k * J * h))⁻¹ := by
  simp only [fee, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← inv_pow]
  ring

open Shape
namespace Supply

variable (S : Supply I d K)

theorem deepen (hd : 2 ≤ d) {k J : ℕ} (hk : 0 < k) (hJ : 0 < J) (p : I → ℕ)
    (base : ∀ r : Root d, S.Gives r.shape (fun _ => k))
    (coarse : ∀ x y, S.Gives (mix x y) (fun i => k * (2 ^ (k * height k J (p i)))⁻¹))
    (test : S.Tests (fun i => slack (2 * k * J) (p i)))
    (r : Root d) :
    S.Gives r.shape (fun i => fee k J * (2 ^ p i)⁻¹) := by
  have h := S.amplify_all hd k _ base coarse J r
  refine (h.powTwo_var test (fun _ => slack_le _ _)).congr fun i => ?_
  have hm : 0 < 2 * k * J := Nat.mul_pos (Nat.mul_pos (by decide) hk) hJ
  rw [exponent_calc, height, aligned hm, mul_left_comm, cancel_bits]

theorem deepenOne (hd : 2 ≤ d) {J : ℕ} (hJ : 0 < J) (p : I → ℕ)
    (base : ∀ r : Root d, S.Gives r.shape (fun _ => 1))
    (coarse : ∀ x y, S.Gives (mix x y) (fun i => (2 ^ roundUp (2 * J) (J + 1 + p i))⁻¹))
    (test : S.Tests (fun i => slack (2 * J) (J + 1 + p i)))
    (r : Root d) :
    S.Gives r.shape (fun i => (2 ^ p i)⁻¹) := by
  have h := S.deepen hd (k := 1) (by decide) hJ (fun i => J + 1 + p i)
  simp only [Nat.cast_one, height, mul_one, one_mul] at h
  refine (h base coarse test r).congr fun i => ?_
  rw [fee, one_pow, mul_one, Nat.cast_pow, Nat.cast_ofNat, cancel_bits]

theorem deepenCubic (hd : 2 ≤ d) (p : I → ℕ)
    (base : ∀ x, S.Gives (cubic x) (fun _ => 1))
    (short₁ : ∀ x y, S.Gives (mix x y) (fun i => (2 ^ roundUp 6 (1 + p i))⁻¹))
    (short₂ : ∀ x y, S.Gives (mix x y) (fun i => (2 ^ (roundUp 6 (1 + p i) * 2))⁻¹))
    (test : S.Tests (fun i => slack 6 (1 + p i))) (y) :
    S.Gives (cubic y) (fun i => (2 ^ p i)⁻¹) := by
  obtain ⟨x, hxy⟩ := another hd y
  have g := Gives.cubic hxy (base _) (base _) (short₁ _ _)
    ((short₂ _ _).congr (fun i => by rw [pow_mul, inv_pow]))
  refine (g.powTwo_var test (fun _ => slack_le _ _)).congr fun i => ?_
  rw [mul_one, inv_pow, ← pow_mul, Nat.mul_comm _ 6, aligned (by decide : 0 < 6),
    ← add_assoc, ← mul_assoc, ← pow_succ, cancel_bits]

end Supply
end OAI.MathematicalPhysics.NewtonianGravity.Three.Synth
