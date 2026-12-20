module

public import OAI.NumberTheory.BSD.C09.Wave.Phase

@[expose] public section
noncomputable section
open scoped Quaternion

namespace OAI.NumberTheory.BSD

structure Wave where
  q : ℍ
  a : ℝ
  b : ℝ
  len : 1 < b - a
  ne : q ≠ 0

/-- A formal sum of waves. -/
def WaveSum : Type := Multiset Wave
deriving AddCancelCommMonoid

namespace WaveSum

/-- Generator. -/
def gen (w : Wave) : WaveSum := ({w} : Multiset Wave)

@[simp] theorem gen_ne_zero (w : Wave) : gen w ≠ 0 := by
  change ({w} : Multiset Wave) ≠ 0; simp

open Classical in
/-- Wave with mixed degree `q` on the open interval `(a,b)`; zero if length ≤ 1. -/
def single (q : ℍ) (a b : ℝ) : WaveSum :=
  if h : 1 < b - a ∧ q ≠ 0 then gen ⟨q,a,b,h.1,h.2⟩ else 0

theorem single_eq_gen {q : ℍ} {a b : ℝ} (hl : 1 < b - a) (hq : q ≠ 0) :
    single q a b = gen ⟨q,a,b,hl,hq⟩ := dite_eq_left ⟨hl,hq⟩

theorem single_mk (w : Wave) : single w.q w.a w.b = gen w :=
  single_eq_gen w.len w.ne

@[simp] theorem single_eq_zero {q : ℍ} {a b : ℝ} :
    single q a b = 0 ↔ b - a ≤ 1 ∨ q = 0 := by
  unfold single
  split <;> simp_all [← not_lt, or_iff_not_imp_left]

@[simp] theorem single_zero (a b : ℝ) : single 0 a b = 0 := by simp

theorem single_short (q : ℍ) {a b : ℝ} (h : b - a ≤ 1) :
    single q a b = 0 := single_eq_zero.mpr (.inl h)

/-- Induction by zero, a nonzero wave and (general) addition. -/
@[induction_eliminator, elab_as_elim]
theorem induction {motive : WaveSum → Prop} (P : WaveSum)
    (zero : motive 0)
    (single : ∀ q a b, 1 < b - a → q ≠ 0 → motive (single q a b))
    (add : ∀ P Q, motive P → motive Q → motive (P + Q)) : motive P := by
  induction P using Multiset.induction with
  | empty => exact zero
  | @cons w P ih =>
    have hw := single w.q w.a w.b w.len w.ne
    rw [single_mk] at hw
    rw [← Multiset.singleton_add]
    exact add (gen w) P hw ih

section
variable {M : Type*} [AddCommMonoid M]

/-- Define an additive map by specifying the value on each wave. -/
def lift (f : Wave → M) : WaveSum →+ M where
  toFun P := (Multiset.map f P).sum
  map_zero' := by
    change (Multiset.map f 0).sum = 0
    simp
  map_add' P Q := by
    change Multiset Wave at P Q
    exact (congrArg Multiset.sum (Multiset.map_add f P Q)).trans (Multiset.sum_add ..)

@[simp] theorem lift_gen (f : Wave → M) (w : Wave) : lift f (gen w) = f w := by
  change (Multiset.map f {w}).sum = _
  simp

theorem lift_single (f : Wave → M) {q : ℍ} {a b : ℝ}
    (hl : 1 < b - a) (hq : q ≠ 0) :
    lift f (single q a b) = f ⟨q,a,b,hl,hq⟩ := by
  rw [single_eq_gen hl hq, lift_gen]

end

section actions
variable (P Q : WaveSum) (q : ℍ) (a b : ℝ)
variable {ι : Type*} (s : Finset ι) (f : ι → WaveSum)

def starHom : WaveSum →+ WaveSum := lift (fun w => single (star w.q) (-w.b) (-w.a))

@[simp] theorem starHom_single :
    starHom (single q a b) = single (star q) (-b) (-a) := by
  by_cases hl : 1 < b - a
  · by_cases hq : q = 0
    · simp [hq]
    exact lift_single _ hl hq
  rw [single_short _ (not_lt.mp hl), map_zero, single_short _ (by linarith)]

instance : StarAddMonoid WaveSum where
  star := starHom
  star_involutive P := by
    induction P <;> simp [*]
  star_add := map_add starHom

@[simp] theorem star_single :
    star (single q a b) = single (star q) (-b) (-a) := starHom_single ..

theorem starHom_apply : starHom P = star P := rfl

variable (r t : ℝ)

/-- Scale by the positive part. -/
def smulHom (r : ℝ) : WaveSum →+ WaveSum :=
  lift (fun w => single (max r 0 • w.q) w.a w.b)

instance : DistribSMul ℝ WaveSum where
  smul r := smulHom r
  smul_add r := map_add (smulHom r)
  smul_zero r := map_zero (smulHom r)

theorem smulHom_apply : smulHom r P = r • P := rfl

@[simp] theorem smul_single (r : ℝ) (q : ℍ) (a b : ℝ) :
    r • single q a b = single (max r 0 • q) a b := by
  by_cases hl : 1 < b - a
  · by_cases hq : q = 0
    · simp [hq]
    exact lift_single _ hl hq
  simp [single_short _ (not_lt.mp hl)]

instance : SMulWithZero ℝ WaveSum where
  zero_smul P := by induction P <;> simp [*, smul_add]

instance : StarModule ℝ WaveSum where
  star_smul r P := by induction P <;> simp [*, smul_add]

@[simp] theorem one_smul_real : (1 : ℝ) • P = P := by
  induction P <;> simp [*, smul_add]

theorem smul_of_nonpos {r : ℝ} (hr : r ≤ 0) (P : WaveSum) : r • P = 0 := by
  induction P <;> simp [*, smul_add]

theorem smul_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (P : WaveSum) :
    r • t • P = (r * t) • P := by
  have h : max (r * t) 0 = r * max t 0 := by
    simpa using (mul_max_of_nonneg t 0 hr).symm
  induction P <;> simp [*, smul_smul, smul_add]

instance : SMulCommClass ℝ ℝ WaveSum where
  smul_comm r t P := by
    induction P
    · simp
    · simp [smul_smul, mul_comm]
    · simp [smul_add, *]

variable {G : PhaseGroup}

def trHom (z : Z G) : WaveSum →+ WaveSum :=
  lift (fun w => single (w.q * z.mark) (w.a + z.t) (w.b + z.t))

/-- Translate on the right. -/
def tr (P : WaveSum) (z : Z G) : WaveSum := trHom z P

@[simp] theorem tr_zero (z : Z G) : (0 : WaveSum).tr z = 0 :=
  map_zero (trHom z)
@[simp] theorem tr_add (z : Z G) : (P+Q).tr z = P.tr z + Q.tr z :=
  map_add (trHom z) ..
@[simp] theorem tr_sum (z : Z G) :
    (∑ i ∈ s, f i).tr z = ∑ i ∈ s, (f i).tr z :=
  map_sum (trHom z) ..

@[simp] theorem tr_single (z : Z G) :
    (single q a b).tr z = single (q * z.mark) (a + z.t) (b + z.t) := by
  by_cases hl : 1 < b - a
  · by_cases hq : q = 0
    · simp [hq]
    exact lift_single _ hl hq
  rw [single_short _ (not_lt.mp hl), tr_zero, single_short _ (by linarith)]

def tlHom (z : Z G) : WaveSum →+ WaveSum :=
  lift (fun w => single (z.mark * w.q) (w.a + z.t) (w.b + z.t))

/-- Translate on the left. -/
def tl (P : WaveSum) (z : Z G) : WaveSum := tlHom z P

@[simp] theorem tl_zero (z : Z G) : (0 : WaveSum).tl z = 0 :=
  map_zero (tlHom z)
@[simp] theorem tl_add (z : Z G) : (P+Q).tl z = P.tl z + Q.tl z :=
  map_add (tlHom z) ..
@[simp] theorem tl_sum (z : Z G) :
    (∑ i ∈ s, f i).tl z = ∑ i ∈ s, (f i).tl z :=
  map_sum (tlHom z) ..

@[simp] theorem tl_single (z : Z G) :
    (single q a b).tl z = single (z.mark * q) (a + z.t) (b + z.t) := by
  by_cases hl : 1 < b - a
  · by_cases hq : q = 0
    · simp [hq]
    exact lift_single _ hl hq
  rw [single_short _ (not_lt.mp hl), tl_zero, single_short _ (by linarith)]

variable (x y z : Z G)

@[simp] theorem tr_smul : (r • P).tr z = r • P.tr z := by
  induction P <;> simp [*, smul_add]

@[simp] theorem tr_one : P.tr (1 : Z G) = P := by
  induction P <;> simp [*]

@[simp] theorem tr_tr : (P.tr x).tr y = P.tr (x*y) := by
  induction P <;> simp [*, mul_assoc, add_assoc]

theorem star_tr : star (P.tr z) = z.freq • (star P).tl z⁻¹ := by
  induction P with
  | zero => simp
  | add => simp [smul_add, *]
  | single =>
    simp only [tr_single, star_single, star_mul, tl_single, smul_single,
      max_eq_left z.freq_nonneg, Z.t_inv]
    rw [← z.freq_smul_mark_inv]
    simp [add_comm]

@[simp] theorem tl_smul : (r • P).tl z = r • P.tl z := by
  induction P <;> simp [*, smul_add]

@[simp] theorem tl_one : P.tl (1 : Z G) = P := by
  induction P <;> simp [*]

@[simp] theorem tl_tl : (P.tl x).tl y = P.tl (y*x) := by
  induction P <;> simp [*, mul_assoc, add_assoc, add_comm x.t y.t]

theorem star_tl : star (P.tl z) = z.freq • (star P).tr z⁻¹ := by
  induction P with
  | zero => simp
  | add => simp [smul_add, *]
  | single =>
    simp only [tl_single, star_single, star_mul, tr_single, smul_single,
      max_eq_left z.freq_nonneg, Z.t_inv]
    rw [← z.freq_smul_mark_inv]
    simp [add_comm]

theorem tl_tr : (P.tr x).tl y = (P.tl y).tr x := by
  induction P <;> simp [*, mul_assoc, add_assoc, add_comm, add_left_comm]

/-- Translate in log frequency only. -/
def shift (P : WaveSum) (t : ℝ) : WaveSum :=
  P.tr (Z.e t : Z ⊤)

@[simp] theorem shift_zero : P.shift 0 = P := by simp [shift]
@[simp] theorem zero_shift : (0 : WaveSum).shift t = 0 := tr_zero _
@[simp] theorem shift_add : (P + Q).shift t = P.shift t + Q.shift t := tr_add ..
@[simp] theorem shift_sum : (∑ i ∈ s, f i).shift t = ∑ i ∈ s, (f i).shift t := tr_sum ..
@[simp] theorem shift_smul : (r • P).shift t = r • P.shift t := tr_smul ..

@[simp] theorem shift_shift : (P.shift r).shift t = P.shift (r+t) := by
  rw [shift, shift, tr_tr, ← Z.e_add, shift]

@[simp] theorem shift_single :
    (single q a b).shift t = single (Real.exp (t/2) • q) (a+t) (b+t) := by
  simp [shift, Z.mark]

theorem tr_e : P.tr (Z.e t : Z G) = P.shift t := by
  induction P <;> simp [*, Z.mark]

theorem tl_e : P.tl (Z.e t : Z G) = P.shift t := by
  induction P <;> simp [*, Z.mark]

theorem star_shift : star (P.shift t) = Real.exp t • (star P).shift (-t) := by
  rw [shift, star_tr, Z.freq_e, ← Z.e_neg, tl_e]

/-- Log-scale the source by `r` and target by `t`. -/
def weight (P : WaveSum) (r t : ℝ) : WaveSum := Real.exp t • P.shift (r-t)

@[simp] theorem weight_zero : (0 : WaveSum).weight r t = 0 := by simp [weight]
@[simp] theorem weight_add : (P+Q).weight r t = P.weight r t + Q.weight r t := by
  simp [weight, smul_add]
@[simp] theorem weight_sum :
    (∑ i ∈ s, f i).weight r t = ∑ i ∈ s, (f i).weight r t := by simp [weight, Finset.smul_sum]
@[simp] theorem weight_smul (u : ℝ) : (u • P).weight r t = u • P.weight r t := by
  simp only [weight, shift_smul]
  rw [smul_comm]
@[simp] theorem weight_self : P.weight r r = Real.exp r • P := by simp [weight]
theorem weight_zero_zero : P.weight 0 0 = P := by simp
theorem weight_src : P.weight r 0 = P.shift r := by simp [weight]

@[simp] theorem weight_weight (r' t' : ℝ) :
    (P.weight r t).weight r' t' = P.weight (r+r') (t+t') := by
  simp only [weight, shift_smul, shift_shift,
    smul_smul_of_nonneg (Real.exp_pos t').le, Real.exp_add]
  rw [mul_comm, sub_add_sub_comm]

@[simp] theorem star_weight :
    star (P.weight r t) = (star P).weight t r := by
  simp only [weight, star_smul, star_trivial, star_shift,
    smul_smul_of_nonneg (Real.exp_pos t).le, ← Real.exp_add]
  simp

theorem weight_tgt : P.weight 0 t = star ((star P).shift t) := by
  rw [← weight_src, star_weight, star_star]

end actions

variable (P Q : WaveSum) {ι : Type*} (s : Finset ι) (f : ι → WaveSum)
variable (r t : ℝ) {G : PhaseGroup} (z : Z G)

section moments

open Real

def qHom : WaveSum →+ ℍ :=
  lift (fun w => w.q)

/-- Mixed degree. -/
def q (P : WaveSum) : ℍ := qHom P

@[simp] theorem q_zero : (0 : WaveSum).q = 0 := map_zero qHom
@[simp] theorem q_add : (P+Q).q = P.q + Q.q := map_add qHom ..
@[simp] theorem q_sum : (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q := map_sum qHom ..

theorem q_single (q : ℍ) {a b : ℝ} (hl : 1 < b - a) :
    (single q a b).q = q := by
  by_cases hq : q = 0
  · simp [hq]
  exact lift_single _ hl hq

def ampHom : WaveSum →+ ℝ :=
  lift (fun w => 8 * ‖w.q‖)

/-- Amplitude. -/
def amp (P : WaveSum) : ℝ := ampHom P

@[simp] theorem amp_zero : (0 : WaveSum).amp = 0 := map_zero ampHom
@[simp] theorem amp_add : (P+Q).amp = P.amp + Q.amp := map_add ampHom ..
@[simp] theorem amp_sum : (∑ i ∈ s, f i).amp = ∑ i ∈ s, (f i).amp := map_sum ampHom ..

theorem amp_single (q : ℍ) {a b : ℝ} (hl : 1 < b - a) :
    (single q a b).amp = 8 * ‖q‖ := by
  by_cases hq : q = 0
  · simp [hq]
  exact lift_single _ hl hq

def errHom : WaveSum →+ ℝ :=
  lift (fun w => 8 * ‖w.q‖ / √(w.b-w.a))

/-- Error parameter. -/
def err (P : WaveSum) : ℝ := errHom P

@[simp] theorem err_zero : (0 : WaveSum).err = 0 := map_zero errHom
@[simp] theorem err_add : (P+Q).err = P.err + Q.err := map_add errHom ..
@[simp] theorem err_sum : (∑ i ∈ s, f i).err = ∑ i ∈ s, (f i).err := map_sum errHom ..

theorem err_single (q : ℍ) {a b : ℝ} (hl : 1 < b - a) :
    (single q a b).err = 8 * ‖q‖ / √(b-a) := by
  by_cases hq : q = 0
  · simp [hq]
  exact lift_single _ hl hq

def massHom : WaveSum →+ ℝ :=
  lift (fun w => 8 * ‖w.q‖ / (w.b-w.a) * (2 * (exp (-w.a/2) - exp (-w.b/2))))

/-- Mass. -/
def mass (P : WaveSum) : ℝ := massHom P

@[simp] theorem mass_zero : (0 : WaveSum).mass = 0 := map_zero massHom
@[simp] theorem mass_add : (P+Q).mass = P.mass + Q.mass := map_add massHom ..
@[simp] theorem mass_sum : (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass := map_sum massHom ..

theorem mass_single (q : ℍ) {a b : ℝ} (hl : 1 < b - a) :
    (single q a b).mass = 8 * ‖q‖ / (b-a) * (2 * (exp (-a/2) - exp (-b/2))) := by
  by_cases hq : q = 0
  · simp [hq]
  exact lift_single _ hl hq

def comassHom : WaveSum →+ ℝ :=
  lift (fun w => 8 * ‖w.q‖ / (w.b-w.a) * (2 * (exp (w.b/2) - exp (w.a/2))))

/-- Comass. -/
def comass (P : WaveSum) : ℝ := comassHom P

@[simp] theorem comass_zero : (0 : WaveSum).comass = 0 := map_zero comassHom
@[simp] theorem comass_add : (P+Q).comass = P.comass + Q.comass := map_add comassHom ..
@[simp] theorem comass_sum : (∑ i ∈ s, f i).comass = ∑ i ∈ s, (f i).comass := map_sum comassHom ..

theorem comass_single (q : ℍ) {a b : ℝ} (hl : 1 < b - a) :
    (single q a b).comass = 8 * ‖q‖ / (b-a) * (2 * (exp (b/2) - exp (a/2))) := by
  by_cases hq : q = 0
  · simp [hq]
  exact lift_single _ hl hq

@[simp] theorem q_star : (star P).q = star P.q := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [star_single, q_single _ (by linarith), q_single _ hl]

theorem q_smul (r : ℝ) (P : WaveSum) : (r • P).q = max r 0 • P.q := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add]
  | single q a b hl =>
    rw [smul_single, q_single _ hl, q_single _ hl]

theorem q_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : WaveSum) :
    (r • P).q = r • P.q := by rw [q_smul, max_eq_left hr]

@[simp] theorem amp_star : (star P).amp = P.amp := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [star_single, amp_single _ (by linarith), amp_single _ hl]
    simp

theorem amp_smul (r : ℝ) (P : WaveSum) : (r • P).amp = max r 0 * P.amp := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add, mul_add]
  | single q a b hl =>
    rw [smul_single, amp_single _ hl, amp_single _ hl]
    rw [norm_smul, Real.norm_of_nonneg (le_max_right ..)]
    ring

theorem amp_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : WaveSum) :
    (r • P).amp = r * P.amp := by rw [amp_smul, max_eq_left hr]

@[simp] theorem err_star : (star P).err = P.err := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [star_single, err_single _ (by linarith), err_single _ hl]
    rw [show -a - -b = b - a by ring]
    simp

theorem err_smul (r : ℝ) (P : WaveSum) : (r • P).err = max r 0 * P.err := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add, mul_add]
  | single q a b hl =>
    rw [smul_single, err_single _ hl, err_single _ hl]
    rw [norm_smul, Real.norm_of_nonneg (le_max_right ..)]
    ring

theorem err_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : WaveSum) :
    (r • P).err = r * P.err := by rw [err_smul, max_eq_left hr]

@[simp] theorem mass_star : (star P).mass = P.comass := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [star_single, mass_single _ (by linarith), comass_single _ hl]
    rw [show -a - -b = b - a by ring]
    simp

theorem mass_smul (r : ℝ) (P : WaveSum) : (r • P).mass = max r 0 * P.mass := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add, mul_add]
  | single q a b hl =>
    rw [smul_single, mass_single _ hl, mass_single _ hl]
    rw [norm_smul, Real.norm_of_nonneg (le_max_right ..)]
    ring

theorem mass_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : WaveSum) :
    (r • P).mass = r * P.mass := by rw [mass_smul, max_eq_left hr]

@[simp] theorem comass_star : (star P).comass = P.mass := by
  simpa only [star_star] using (mass_star (star P)).symm

theorem comass_smul (r : ℝ) (P : WaveSum) : (r • P).comass = max r 0 * P.comass := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add, mul_add]
  | single q a b hl =>
    rw [smul_single, comass_single _ hl, comass_single _ hl]
    rw [norm_smul, Real.norm_of_nonneg (le_max_right ..)]
    ring

theorem comass_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : WaveSum) :
    (r • P).comass = r * P.comass := by rw [comass_smul, max_eq_left hr]

theorem rho_cancel (z : Z G) (a : ℝ) :
    z.rho * exp (-(a+z.t)/2) = exp (-a/2) := by
  rw [Z.rho, ← exp_add]; congr 1; ring

@[simp] theorem q_tr : (P.tr z).q = P.q * z.mark := by
  induction P with
  | zero => simp
  | add => simp [*, add_mul]
  | single q a b hl =>
    rw [tr_single, q_single _ (by linarith), q_single _ hl]

@[simp] theorem q_tl : (P.tl z).q = z.mark * P.q := by
  induction P with
  | zero => simp
  | add => simp [*, mul_add]
  | single q a b hl =>
    rw [tl_single, q_single _ (by linarith), q_single _ hl]

@[simp] theorem amp_tr : (P.tr z).amp = z.rho * P.amp := by
  induction P with
  | zero => simp
  | add => simp [*, mul_add]
  | single q a b hl =>
    rw [tr_single, amp_single _ (by linarith), amp_single _ hl,
      norm_mul, Z.norm_mark]
    ring

@[simp] theorem amp_tl : (P.tl z).amp = z.rho * P.amp := by
  induction P with
  | zero => simp
  | add => simp [*, mul_add]
  | single q a b hl =>
    rw [tl_single, amp_single _ (by linarith), amp_single _ hl,
      norm_mul, Z.norm_mark]
    ring

@[simp] theorem err_tr : (P.tr z).err = z.rho * P.err := by
  induction P with
  | zero => simp
  | add => simp [*, mul_add]
  | single q a b hl =>
    rw [tr_single, err_single _ (by linarith), err_single _ hl,
      norm_mul, Z.norm_mark, add_sub_add_right_eq_sub]
    ring

@[simp] theorem err_tl : (P.tl z).err = z.rho * P.err := by
  induction P with
  | zero => simp
  | add => simp [*, mul_add]
  | single q a b hl =>
    rw [tl_single, err_single _ (by linarith), err_single _ hl,
      norm_mul, Z.norm_mark, add_sub_add_right_eq_sub]
    ring

@[simp] theorem mass_tr : (P.tr z).mass = P.mass := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [tr_single, mass_single _ (by linarith), mass_single _ hl,
      norm_mul, Z.norm_mark, add_sub_add_right_eq_sub]
    rw [← rho_cancel z a, ← rho_cancel z b]
    ring

@[simp] theorem mass_tl : (P.tl z).mass = P.mass := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl =>
    rw [tl_single, mass_single _ (by linarith), mass_single _ hl,
      norm_mul, Z.norm_mark, add_sub_add_right_eq_sub]
    rw [← rho_cancel z a, ← rho_cancel z b]
    ring

@[simp] theorem comass_tr : (P.tr z).comass = z.freq * P.comass := by
  rw [← mass_star, star_tr, mass_smul_of_nonneg z.freq_nonneg, mass_tl, mass_star]

@[simp] theorem comass_tl : (P.tl z).comass = z.freq * P.comass := by
  rw [← mass_star, star_tl, mass_smul_of_nonneg z.freq_nonneg, mass_tr, mass_star]

@[simp] theorem q_shift : (P.shift t).q = exp (t/2) • P.q := by
  simp [shift, Z.mark]

@[simp] theorem q_weight : (P.weight r t).q = exp ((r+t)/2) • P.q := by
  rw [weight, q_smul_of_nonneg (exp_pos t).le, q_shift,
    smul_smul, ← exp_add, show t + (r-t)/2 = (r+t)/2 by ring]

@[simp] theorem amp_shift : (P.shift t).amp = exp (t/2) * P.amp := by
  simp [shift]

@[simp] theorem amp_weight : (P.weight r t).amp = exp ((r+t)/2) * P.amp := by
  rw [weight, amp_smul_of_nonneg (exp_pos t).le, amp_shift,
    ← mul_assoc, ← exp_add, show t + (r-t)/2 = (r+t)/2 by ring]

@[simp] theorem err_shift : (P.shift t).err = exp (t/2) * P.err := by
  simp [shift]

@[simp] theorem err_weight : (P.weight r t).err = exp ((r+t)/2) * P.err := by
  rw [weight, err_smul_of_nonneg (exp_pos t).le, err_shift,
    ← mul_assoc, ← exp_add, show t + (r-t)/2 = (r+t)/2 by ring]

@[simp] theorem mass_shift : (P.shift t).mass = P.mass := by
  simp [shift]

@[simp] theorem mass_weight : (P.weight r t).mass = exp t * P.mass := by
  rw [weight, mass_smul_of_nonneg (exp_pos t).le, mass_shift]

@[simp] theorem comass_shift : (P.shift t).comass = exp t * P.comass := by
  simp [shift]

@[simp] theorem comass_weight : (P.weight r t).comass = exp r * P.comass := by
  rw [weight, comass_smul_of_nonneg (exp_pos t).le, comass_shift,
    ← mul_assoc, ← exp_add, show t + (r-t) = r by ring]

theorem norm_q_le : 8 * ‖P.q‖ ≤ P.amp := by
  induction P with
  | zero => simp
  | add P Q =>
    rw [q_add, amp_add]
    linarith [norm_add_le P.q Q.q]
  | single q a b hl =>
    rw [q_single _ hl, amp_single _ hl]

private theorem moment_pos (F : WaveSum →+ ℝ)
    (h : ∀ q a b, 1 < b - a → q ≠ 0 → 0 < F (single q a b)) :
    P ≠ 0 → 0 < F P := by
  induction P with
  | zero => simp
  | single q a b hl hq => exact fun _ => h _ _ _ hl hq
  | add A B ia ib =>
    by_cases ha : A = 0
    · rwa [ha, zero_add]
    by_cases hb : B = 0
    · rwa [hb, add_zero]
    rw [map_add]
    exact fun _ => add_pos (ia ha) (ib hb)

theorem amp_pos {P : WaveSum} (hP : P ≠ 0) : 0 < P.amp := by
  refine moment_pos _ ampHom ?_ hP
  intro q a b hl hq
  change 0 < (single q a b).amp
  rw [amp_single _ hl]
  positivity

@[simp] theorem amp_nonneg : 0 ≤ P.amp := by
  by_cases h : P = 0
  · simp [h]
  exact (amp_pos h).le

@[simp] theorem amp_eq_zero : P.amp = 0 ↔ P = 0 := by
  constructor
  · exact not_imp_not.mp fun h => (amp_pos h).ne'
  · rintro rfl; simp

theorem err_pos {P : WaveSum} (hP : P ≠ 0) : 0 < P.err := by
  refine moment_pos _ errHom ?_ hP
  intro q a b hl hq
  change 0 < (single q a b).err
  rw [err_single _ hl]
  have : 0 < b-a := by linarith
  positivity

@[simp] theorem err_nonneg : 0 ≤ P.err := by
  by_cases h : P = 0
  · simp [h]
  exact (err_pos h).le

@[simp] theorem err_eq_zero : P.err = 0 ↔ P = 0 := by
  constructor
  · exact not_imp_not.mp fun h => (err_pos h).ne'
  · rintro rfl; simp

theorem mass_pos {P : WaveSum} (hP : P ≠ 0) : 0 < P.mass := by
  refine moment_pos _ massHom ?_ hP
  intro q a b hl hq
  change 0 < (single q a b).mass
  rw [mass_single _ hl]
  have : 0 < b-a := by linarith
  have : 0 < exp (-a/2) - exp (-b/2) := sub_pos.mpr <| exp_lt_exp.mpr (by linarith)
  positivity

@[simp] theorem mass_nonneg : 0 ≤ P.mass := by
  by_cases h : P = 0
  · simp [h]
  exact (mass_pos h).le

@[simp] theorem mass_eq_zero : P.mass = 0 ↔ P = 0 := by
  constructor
  · exact not_imp_not.mp fun h => (mass_pos h).ne'
  · rintro rfl; simp

theorem comass_pos {P : WaveSum} (hP : P ≠ 0) : 0 < P.comass := by
  rw [← mass_star]
  exact mass_pos (by simpa)

@[simp] theorem comass_nonneg : 0 ≤ P.comass := by
  by_cases h : P = 0
  · simp [h]
  exact (comass_pos h).le

@[simp] theorem comass_eq_zero : P.comass = 0 ↔ P = 0 := by
  constructor
  · exact not_imp_not.mp fun h => (comass_pos h).ne'
  · rintro rfl; simp

theorem err_le_amp : P.err ≤ P.amp := by
  induction P with
  | zero => simp
  | add P Q ip iq =>
    rw [err_add, amp_add]
    exact add_le_add ip iq
  | single q a b hl =>
    rw [err_single _ hl, amp_single _ hl]
    exact div_le_self (by positivity) (one_le_sqrt.mpr hl.le)

end moments

section support
open Set

def waves (P : WaveSum) : Multiset Wave := P
@[simp] theorem waves_gen (w : Wave) : (gen w).waves = {w} := rfl
@[simp] theorem waves_zero : (0 : WaveSum).waves = 0 := rfl
@[simp] theorem waves_add : (P+Q).waves = P.waves + Q.waves := rfl

/-- Open log-frequency support. -/
def support (P : WaveSum) : Set ℝ := ⋃ w ∈ P.waves, Ioo w.a w.b

@[simp] theorem support_zero : (0 : WaveSum).support = ∅ := by simp [support]
@[simp] theorem support_add : (P+Q).support = P.support ∪ Q.support := by
  ext
  simp [support, or_and_right, and_or_left, exists_or]

@[simp] theorem support_sum : (∑ i ∈ s, f i).support = ⋃ i ∈ s, (f i).support := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem support_single {q : ℍ} {a b : ℝ} (hl : 1 < b-a) (hq : q ≠ 0) :
    (single q a b).support = Ioo a b := by
  simp [single_eq_gen hl hq, support]

theorem support_single_subset (q : ℍ) (a b : ℝ) :
    (single q a b).support ⊆ Ioo a b := by
  unfold single
  split <;> simp [support]

theorem support_smul_of_pos {r : ℝ} (hr : 0 < r) (P : WaveSum) :
    (r • P).support = P.support := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add]
  | single q a b hl hq =>
    rw [smul_single, max_eq_left hr.le,
      support_single hl (smul_ne_zero hr.ne' hq), support_single hl hq]

theorem support_smul_subset (r : ℝ) (P : WaveSum) : (r • P).support ⊆ P.support := by
  rcases le_or_gt r 0 with hr|hr
  · simp [smul_of_nonpos hr]
  rw [support_smul_of_pos hr]

@[simp] theorem mem_support_star : t ∈ (star P).support ↔ -t ∈ P.support := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl hq =>
    rw [star_single, support_single hl hq, support_single (by linarith) (by simpa)]
    simp only [mem_Ioo]
    grind

@[simp] theorem mem_support_tr : t ∈ (P.tr z).support ↔ t-z.t ∈ P.support := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl hq =>
    rw [tr_single, support_single hl hq, support_single (by linarith)
      (mul_ne_zero hq z.mark_ne)]
    simp only [mem_Ioo]
    grind

@[simp] theorem mem_support_tl : t ∈ (P.tl z).support ↔ t-z.t ∈ P.support := by
  rw [← neg_neg t, ← mem_support_star, star_tl, support_smul_of_pos z.freq_pos]
  simp [sub_eq_add_neg, add_comm]

@[simp] theorem mem_support_shift : t ∈ (P.shift r).support ↔ t-r ∈ P.support := by
  simp [shift]

@[simp] theorem mem_support_weight (x : ℝ) :
    x ∈ (P.weight r t).support ↔ x-(r-t) ∈ P.support := by
  rw [weight, support_smul_of_pos (Real.exp_pos t), mem_support_shift]

theorem isOpen_support : IsOpen P.support :=
  isOpen_iUnion (fun _ => isOpen_iUnion fun _ => isOpen_Ioo)

theorem isBounded_support : Bornology.IsBounded P.support := by
  induction P with
  | zero => simp
  | add P Q ip iq =>
    rw [support_add]
    exact ip.union iq
  | single q a b hl hq =>
    rw [support_single hl hq]
    exact isCompact_Icc.isBounded.subset Set.Ioo_subset_Icc_self

end support

section existence
open Filter Real Topology

theorem tendsto_err_single (q : ℍ) (a : ℝ) :
    Tendsto (fun b => (single q a b).err) atTop (𝓝 0) := by
  have h : Tendsto (fun b => 8 * ‖q‖ / √(b-a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (a+1)] with b hb
  rw [err_single _ (by linarith)]

theorem tendsto_mass_single (q : ℍ) (a : ℝ) :
    Tendsto (fun b => (single q a b).mass) atTop (𝓝 0) := by
  have h : Tendsto (fun b => 8 * ‖q‖ / (b-a) * (2 * exp (-a/2))) atTop (𝓝 0) := by
    rw [← zero_mul (2 * exp (-a/2))]
    exact (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun b => mass_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (a+1)] with b hb
  rw [mass_single _ (by linarith)]
  have : 0 < b - a := by linarith
  gcongr
  exact sub_le_self _ (by positivity)

theorem exists_small_mass_right (q : ℍ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : WaveSum, P.q = q ∧ P.amp = 8 * ‖q‖ ∧ P.err < ε ∧ P.mass < ε ∧
      P.support ⊆ Set.Ioi a := by
  obtain ⟨b,hb,herr,hmass⟩ := ((eventually_gt_atTop (a+1)).and
    (((tendsto_err_single q a).eventually_lt_const hε).and
      ((tendsto_mass_single q a).eventually_lt_const hε))).exists
  have hl : 1 < b-a := by linarith
  exact ⟨single q a b, q_single _ hl, amp_single _ hl, herr, hmass,
    (support_single_subset ..).trans Set.Ioo_subset_Ioi_self⟩

theorem exists_small_mass (q : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : WaveSum, P.q = q ∧ P.amp = 8 * ‖q‖ ∧ P.err < ε ∧ P.mass < ε := by
  obtain ⟨P,hq,ha,he,hm,_⟩ := exists_small_mass_right q 0 hε
  exact ⟨P,hq,ha,he,hm⟩

theorem exists_small_comass_left (q : ℍ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : WaveSum, P.q = q ∧ P.amp = 8 * ‖q‖ ∧ P.err < ε ∧ P.comass < ε ∧
      P.support ⊆ Set.Iio b := by
  obtain ⟨P,hq,ha,he,hm,hs⟩ := exists_small_mass_right (star q) (-b) hε
  refine ⟨star P, ?_⟩
  simp [hq, ha, he, hm]
  intro t ht
  rw [mem_support_star] at ht
  exact neg_lt_neg_iff.mp (Set.mem_Ioi.mp (hs ht))

theorem exists_small_comass (q : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : WaveSum, P.q = q ∧ P.amp = 8 * ‖q‖ ∧ P.err < ε ∧ P.comass < ε := by
  obtain ⟨P,hq,ha,he,hm,_⟩ := exists_small_comass_left q 0 hε
  exact ⟨P,hq,ha,he,hm⟩

end existence

end WaveSum

end OAI.NumberTheory.BSD
