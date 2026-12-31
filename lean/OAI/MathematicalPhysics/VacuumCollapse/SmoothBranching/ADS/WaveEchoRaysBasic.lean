module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Geometry of echo boxes

See in particular the box scales, size test and row geometry in the
echo chapter (ADS). The basic conventions for a point on the doubled
cylinder and an ambient covector are introduced here. Also the
box equivalence relation, the measurement of a covector in a box,
and change of widths across a box.

* `x` on the cylinder (`KESU`). Time first, then position q on the
  unit 3-sphere; polar coordinates χ∈[0,π], n unit 3-vector, s=sin χ.
* coσ = t−σχ for σ a sign.
* `L` a width function on K; p>0 a standard tier exponent.
  Write ε for the price scale (P=ε^(−p)). Polar boxes have widths
  L(coσ)/P in coσ; width 1/P in angle. In the core (s much smaller
  than L(t)), use Cartesian boxes at width L(t)/P. The rim is
  the union of boxes meeting the wall.
* Ambient covector −E dt + Y·dq with Y tangent to q.
* `view` measures the local components for the relevant box,
  width-scaled except for the common factor 1/P. In particular low
  means price ≥−p. At the rim, `view` only records components tangent
  to constant-depth slices.

The boxes, like the prices, include subpower losses. In particular
they are equivalence classes instead of a cover with overlaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

/-! ### Helpers for relative estimates -/

namespace ZoomCalc.ExactPrice

variable {p q : ℝ}
variable {R : Type} [Field R] [Prices R] [PriceGroup R] [PriceInv R]
variable {A : Type} [Prices A] [AddCommGroup A] [Module R A] [PriceSMul R A]
variable {x y : R} {a : A}

lemma inv_smul_price_iff (hy : ExactPrice q y) :
    Price p (y⁻¹ • a) ↔ Price (p+q) a := by
  constructor
  · intro h
    simpa only [smul_inv_smul₀ hy.ne_zero, add_comm q] using hy.price.smul h
  · intro h
    simpa only [add_comm p q, neg_add_cancel_left] using hy.low.inv.smul h

lemma inv_smul_high_iff (hy : ExactPrice q y) :
    High p (y⁻¹ • a) ↔ High (p+q) a := by
  constructor
  · intro h
    simpa only [smul_inv_smul₀ hy.ne_zero, add_comm q] using hy.price.smul_high h
  · intro h
    simpa only [add_comm p q, neg_add_cancel_left] using hy.low.inv.smul_high h

lemma inv_smul_low_iff (hy : ExactPrice q y) :
    Low p (y⁻¹ • a) ↔ Low (p+q) a :=
  not_congr hy.inv_smul_high_iff

lemma inv_smul_exact_iff (hy : ExactPrice q y) :
    ExactPrice p (y⁻¹ • a) ↔ ExactPrice (p+q) a :=
  ⟨fun h => ⟨hy.inv_smul_price_iff.mp h.price, hy.inv_smul_low_iff.mp h.low⟩,
   fun h => ⟨hy.inv_smul_price_iff.mpr h.price, hy.inv_smul_low_iff.mpr h.low⟩⟩

lemma inv_smul_price_zero_iff (hy : ExactPrice q y) : Price 0 (y⁻¹ • a) ↔ Price q a := by
  rw [hy.inv_smul_price_iff, zero_add]

lemma inv_smul_high_zero_iff (hy : ExactPrice q y) : High 0 (y⁻¹ • a) ↔ High q a := by
  rw [hy.inv_smul_high_iff, zero_add]

lemma inv_smul_low_zero_iff (hy : ExactPrice q y) : Low 0 (y⁻¹ • a) ↔ Low q a := by
  rw [hy.inv_smul_low_iff, zero_add]

lemma inv_smul_exact_zero_iff (hy : ExactPrice q y) : ExactPrice 0 (y⁻¹ • a) ↔ ExactPrice q a := by
  rw [hy.inv_smul_exact_iff, zero_add]

variable [PriceMul R]

lemma div_price_iff (hy : ExactPrice q y) : Price p (x/y) ↔ Price (p+q) x := by
  rw [div_eq_mul_inv, mul_comm]
  exact hy.inv_smul_price_iff

lemma div_high_iff (hy : ExactPrice q y) : High p (x/y) ↔ High (p+q) x := by
  rw [div_eq_mul_inv, mul_comm]
  exact hy.inv_smul_high_iff

lemma div_low_iff (hy : ExactPrice q y) : Low p (x/y) ↔ Low (p+q) x := by
  rw [div_eq_mul_inv, mul_comm]
  exact hy.inv_smul_low_iff

lemma div_exact_iff (hy : ExactPrice q y) : ExactPrice p (x/y) ↔ ExactPrice (p+q) x := by
  rw [div_eq_mul_inv, mul_comm]
  exact hy.inv_smul_exact_iff

lemma div_price_zero_iff (hy : ExactPrice q y) : Price 0 (x/y) ↔ Price q x := by
  rw [hy.div_price_iff, zero_add]

lemma div_high_zero_iff (hy : ExactPrice q y) : High 0 (x/y) ↔ High q x := by
  rw [hy.div_high_iff, zero_add]

lemma div_low_zero_iff (hy : ExactPrice q y) : Low 0 (x/y) ↔ Low q x := by
  rw [hy.div_low_iff, zero_add]

lemma div_exact_zero_iff (hy : ExactPrice q y) : ExactPrice 0 (x/y) ↔ ExactPrice q x := by
  rw [hy.div_exact_iff, zero_add]

end ZoomCalc.ExactPrice

namespace ZoomCalc
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
variable {p : ℝ} {a b : A}

lemma Price.also (ha : Price p a) (hb : Price p (b-a)) : Price p b := by
  simpa only [sub_add_cancel] using hb.add ha

lemma High.also (ha : High p a) (hb : High p (b-a)) : High p b := by
  simpa only [sub_add_cancel] using hb.add ha

lemma ExactPrice.also (ha : ExactPrice p a) (hb : High p (b-a)) : ExactPrice p b := by
  simpa only [add_sub_cancel] using ha.add hb

end ZoomCalc

namespace Echo.Rays

open ZoomCalc

/-! ### Signs -/

set_option backward.isDefEq.respectTransparency.types false in
inductive Dir
  | plus
  | minus
  deriving DecidableEq, Fintype

namespace Dir

instance : Neg Dir := ⟨fun | plus => minus | minus => plus⟩

@[simp] lemma neg_plus : -plus = minus := rfl
@[simp] lemma neg_minus : -minus = plus := rfl
@[simp] lemma neg_neg (σ : Dir) : - -σ = σ := by cases σ <;> rfl
@[simp] lemma neg_ne (σ : Dir) : -σ ≠ σ := by cases σ <;> decide

lemma eq_or_eq_neg (σ τ : Dir) : σ = τ ∨ σ = -τ := by cases σ <;> cases τ <;> decide

variable [Zoom]

def val : Dir → K
  | plus => 1
  | minus => -1

@[simp] lemma val_plus : plus.val = 1 := rfl
@[simp] lemma val_minus : minus.val = -1 := rfl

variable (σ : Dir)

@[simp] lemma val_neg : (-σ).val = -σ.val := by cases σ <;> simp
@[simp] lemma val_sq : σ.val ^ 2 = 1 := by cases σ <;> simp
@[simp] lemma val_mul : σ.val * σ.val = 1 := by rw [← sq, val_sq]
@[simp] lemma abs_val : |σ.val| = 1 := by cases σ <;> simp

@[simp] lemma sin_val_mul (a : K) : K.sin (σ.val * a) = σ.val * K.sin a := by
  cases σ <;> simp

@[simp] lemma cos_val_mul (a : K) : K.cos (σ.val * a) = K.cos a := by cases σ <;> simp

lemma exactPrice_val : ExactPrice 0 σ.val := by
  cases σ with
  | plus => exact .one
  | minus => exact .neg .one

lemma price_val : Price 0 σ.val := σ.exactPrice_val.price

lemma val_ne_zero : σ.val ≠ 0 := σ.exactPrice_val.ne_zero

end Dir

/-! ### Points and ambient covectors -/

variable [Zoom]

abbrev Vec := Fin 3 → K
abbrev Vec4 := Fin 4 → K

/-- (E,Y), with pairing −E dt + Y·dq. -/
abbrev Cov := K × Vec4

abbrev View := Cov × (Dir → K) × Vec

abbrev χ (x : KESU) := KESU.chi x
def s (x : KESU) : K := K.sin (χ x)
/-- Unit direction (zero at the poles). -/
def n (x : KESU) : Vec := (s x)⁻¹ • KS3.xyz x.2
def co (x : KESU) (σ : Dir) : K := x.1 - σ.val * χ x
def mid (x : KESU) : K := x.1 - K.pi / 2

def Tan (x : KESU) (ξ : Cov) : Prop := x.2.1 ⬝ᵥ ξ.2 = 0

structure Null (x : KESU) (ξ : Cov) : Prop where
  tan : Tan x ξ
  quad : ξ.2 ⬝ᵥ ξ.2 = ξ.1 ^ 2

/-- Radial component, off the poles. -/
def R (x : KESU) (ξ : Cov) : K := -reQ ξ.2 / s x
/-- Component for −d(coσ), off the poles. -/
def w (x : KESU) (σ : Dir) (ξ : Cov) : K := (ξ.1 + σ.val * R x ξ) / 2
/-- Angular momentum. -/
def J (x : KESU) (ξ : Cov) : Vec := cross3 (KS3.xyz x.2) (imQ ξ.2)
/-- Transported spatial velocity at reference time θ. -/
def mom (x : KESU) (θ : K) (ξ : Cov) : Vec4 :=
  K.cos (x.1 - θ) • ξ.2 + (K.sin (x.1 - θ) * ξ.1) • x.2.1
def H (x : KESU) (θ : K) (ξ : Cov) : Vec := imQ (mom x θ ξ)
def D (x : KESU) (θ : K) (ξ : Cov) : K := reQ (mom x θ ξ)

/-- Joined algebraically along a null geodesic (zero maps to zero, any points). -/
structure Travel (x : KESU) (ξ : Cov) (y : KESU) (η : Cov) : Prop where
  left : Null x ξ
  right : Null y η
  energy : η.1 = ξ.1
  pos : ξ.1 • y.2.1 = (ξ.1*K.cos (y.1-x.1)) • x.2.1 + K.sin (y.1-x.1) • ξ.2
  vel : η.2 = K.cos (y.1-x.1) • ξ.2 - (ξ.1*K.sin (y.1-x.1)) • x.2.1

/-! ### Boxes -/

structure Width (L : K → K) : Prop where
  pos (t : K) : 0 < L t
  price (t : K) : Price 0 (L t)
  lip (t u : K) : ∃ a, Price 0 a ∧ L t - L u = a * K.sin (t - u)

def Core (L : K → K) (x : KESU) : Prop := High 0 (s x / L x.1)
def Rim (L : K → K) (p : ℝ) (x : KESU) : Prop :=
  Price p ((χ x - K.pi/2) / L (mid x))

structure Adj (L : K → K) (p : ℝ) (x y : KESU) : Prop where
  core : Core L x → Price p ((y.1-x.1)/L x.1) ∧ Price p ((L x.1)⁻¹ • (y.2.1 - x.2.1))
  polar : ¬ Core L x →
    (∀ σ, Price p ((co y σ - co x σ)/L (co x σ))) ∧ Price p (n y - n x)

open Classical in
/-- What a box sees of a covector. -/
def view (L : K → K) (p : ℝ) (x : KESU) (ξ : Cov) : View :=
  if Core L x then (L x.1 • ξ, 0, 0)
  else if Rim L p x then ((L (mid x) * ξ.1, 0), 0, J x ξ)
  else (0, (fun σ => L (co x σ) * w x σ ξ), J x ξ)

/-! ### Elementary polar estimates -/

variable {x y z : KESU} {L : K → K} {p a : ℝ}

lemma χ_nonneg (x : KESU) : 0 ≤ χ x := KS3.chi_nonneg _
lemma χ_le_pi (x : KESU) : χ x ≤ K.pi := KS3.chi_le_pi _
lemma cos_χ (x : KESU) : K.cos (χ x) = KESU.z x := KS3.cos_chi _
lemma s_eq (x : KESU) : s x = krad (KS3.xyz x.2) := KS3.sin_chi _
lemma s_nonneg (x : KESU) : 0 ≤ s x := KS3.sin_chi_nonneg _
lemma price_s (x : KESU) : Price 0 (s x) := .sin _

lemma sq_s_add_sq_z (x : KESU) : s x ^ 2 + KESU.z x ^ 2 = 1 := by
  rw [← cos_χ,s,K.sin_sq_add_cos_sq]

lemma s_smul_n (x : KESU) : s x • n x = KS3.xyz x.2 := by
  by_cases h : s x = 0
  · rw [h,zero_smul]
    exact (krad_eq_zero.mp ((s_eq x).symm.trans h)).symm
  · exact smul_inv_smul₀ h _

lemma krad_n (hx : s x ≠ 0) : krad (n x) = 1 := by
  rw [n,krad_smul,← s_eq,abs_inv,abs_of_nonneg (s_nonneg x),inv_mul_cancel₀ hx]

lemma dot_n (hx : s x ≠ 0) : n x ⬝ᵥ n x = 1 := krad_eq_one.mp (krad_n hx)

lemma exactPrice_n (hx : s x ≠ 0) : ExactPrice 0 (n x) := by
  rw [← exactPrice_krad_iff,krad_n hx]
  exact .one

lemma price_n (x : KESU) : Price 0 (n x) := by
  by_cases hx : s x = 0
  · rw [n,hx,inv_zero,zero_smul]
    exact .zero
  · exact (exactPrice_n hx).price

lemma n_polar (t r : K) (u : KS2) (hr : 0 < r) (hr' : r < K.pi) :
    n (t,KS3.polar r u) = u.1 := by
  change (K.sin (KS3.chi (KS3.polar r u)))⁻¹ • KS3.xyz (KS3.polar r u) = _
  rw [KS3.chi_polar _ hr.le hr'.le, KS3.xyz_polar,
      inv_smul_smul₀ (K.sin_pos_of_pos_of_lt_pi hr hr').ne']

lemma co_add (x : KESU) (σ : Dir) : co x σ + co x (-σ) = 2 * x.1 := by
  rw [co,co,Dir.val_neg]
  ring

lemma co_sub (x : KESU) (σ : Dir) : co x σ - co x (-σ) = -2 * σ.val * χ x := by
  rw [co,co,Dir.val_neg]
  ring

lemma co_plus (x : KESU) : co x .plus = x.1 - χ x := by rw [co,Dir.val_plus,one_mul]
lemma co_minus (x : KESU) : co x .minus = x.1 + χ x := by simp [co]

lemma sin_sub_co (x : KESU) (σ : Dir) : K.sin (x.1 - co x σ) = σ.val * s x := by
  rw [co,sub_sub_cancel,Dir.sin_val_mul,s]

lemma abs_sub_pi_div_two (x : KESU) : |χ x - K.pi/2| ≤ K.pi/2 := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,neg_add_cancel,add_halves]
  exact ⟨χ_nonneg x,χ_le_pi x⟩

lemma price_z_iff : Price a (KESU.z x) ↔ Price a (χ x - K.pi/2) := by
  have e : K.sin (χ x - K.pi/2) = -KESU.z x := by rw [K.sin_sub_pi_div_two,cos_χ]
  rw [← price_neg_iff,← e]
  exact ⟨Price.of_sin (abs_sub_pi_div_two _), Price.sin_of⟩

lemma sin_co_sub_mid (x : KESU) (σ : Dir) : K.sin (co x σ - mid x) = KESU.z x := by
  rw [co,mid,sub_sub_sub_cancel_left,K.sin_pi_div_two_sub,Dir.cos_val_mul,cos_χ]

lemma price_s_sub (h : Price a (χ x - χ y)) : Price a (s x - s y) :=
  h.of_abs_le (K.abs_sin_sub_sin_le ..)

lemma price_z_sub (h : Price a (χ x - χ y)) : Price a (KESU.z x - KESU.z y) := by
  rw [← cos_χ, ← cos_χ]
  exact h.of_abs_le (K.abs_cos_sub_cos_le ..)

lemma price_val_sub (hχ : Price a (χ x - χ y)) (hn : Price a (s y • (n x - n y))) :
    Price a (x.2.1 - y.2.1) := by
  refine .of_imQ_reQ ?_ (price_z_sub hχ)
  change Price a (KS3.xyz x.2 - KS3.xyz y.2)
  rw [← s_smul_n, ← s_smul_n]
  apply Price.sub_trans (b := s y • n x)
  · rw [← sub_smul]
    exact ((price_s_sub hχ).smul (price_n x)).mono (add_zero _).ge
  · rwa [← smul_sub]

lemma price_co_sub (ht : Price a (x.1 - y.1)) (hχ : Price a (χ x - χ y))
    (σ : Dir) : Price a (co x σ - co y σ) := by
  rw [co,co,sub_sub_sub_comm,← mul_sub]
  exact ht.sub ((σ.price_val.mul hχ).mono (zero_add _).ge)

lemma exactPrice_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (two_ne_zero : (2:ℝ) ≠ 0)

lemma price_time_sub (h : ∀ σ, Price a (co x σ - co y σ)) : Price a (x.1 - y.1) := by
  have e : x.1 - y.1 = ((co x .plus - co y .plus) + (co x .minus - co y .minus))/2 := by
    rw [co_plus,co_plus,co_minus,co_minus]
    ring
  rw [e]
  exact (((h _).add (h _)).div exactPrice_two.low).mono (sub_zero _).ge

lemma price_χ_sub (h : ∀ σ, Price a (co x σ - co y σ)) : Price a (χ x - χ y) := by
  have g := (price_time_sub h).sub (h .plus)
  rwa [co_plus,co_plus, sub_sub_sub_comm x.1 (χ x), sub_sub_cancel] at g

/-! ### Width comparison -/

namespace Width

variable (hL : Width L) {t u : K}

include hL

lemma ne (t : K) : L t ≠ 0 := (hL.pos t).ne'

lemma exactAt (t : K) : ∃ a, ExactPrice a (L t) := exists_exact (hL.ne t)

lemma eq (h : K.sin (t-u) = 0) : L t = L u := by
  obtain ⟨_,_,e⟩ := hL.lip t u
  rwa [h,mul_zero,sub_eq_zero] at e

lemma add_of_sin_zero (t : K) (hu : K.sin u = 0) : L (t+u) = L t :=
  hL.eq (by rwa [add_sub_cancel_left])

lemma sub_of_sin_zero (t : K) (hu : K.sin u = 0) : L (t-u) = L t := by
  rw [sub_eq_add_neg,hL.add_of_sin_zero _ (by rw [K.sin_neg,hu,neg_zero])]

lemma price_sub_sin (h : Price a (K.sin (t-u))) : Price a (L t - L u) := by
  obtain ⟨_,ha,e⟩ := hL.lip t u
  rw [e]
  exact (ha.mul h).mono (zero_add _).ge

lemma price_sub (h : Price a (t-u)) : Price a (L t - L u) :=
  hL.price_sub_sin h.sin_of

lemma high_sub_sin (h : High a (K.sin (t-u))) : High a (L t - L u) :=
  let ⟨_,hb,h⟩ := h
  (hL.price_sub_sin h).high hb

lemma high_sub (h : High a (t-u)) : High a (L t - L u) :=
  let ⟨_,hb,h⟩ := h
  (hL.price_sub h).high hb

lemma exact_of_sin (hu : ExactPrice a (L u)) (h : High a (K.sin (t-u))) :
    ExactPrice a (L t) := hu.also (hL.high_sub_sin h)

lemma exact_of_sub (hu : ExactPrice a (L u)) (h : High a (t-u)) :
    ExactPrice a (L t) := hu.also (hL.high_sub h)

lemma price_rel (h : Price p ((t-u) / L u)) : Price p ((L t-L u) / L u) := by
  obtain ⟨_,hu⟩ := hL.exactAt u
  rw [hu.div_price_iff] at h ⊢
  exact hL.price_sub h

lemma exact_of_rel (hp : 0 < p) (hu : ExactPrice a (L u)) (h : Price p ((t-u) / L u)) :
    ExactPrice a (L t) :=
  hL.exact_of_sub hu ((hu.div_price_iff.mp h).high (lt_add_of_pos_left _ hp))

lemma exact_rel (hp : 0 < p) (h : Price p ((t-u) / L u)) : ExactPrice 0 (L t / L u) := by
  obtain ⟨_,hu⟩ := hL.exactAt u
  exact hu.div_exact_zero_iff.mpr (hL.exact_of_rel hp hu h)

lemma symm_rel (hp : 0 < p) (h : Price p ((t-u) / L u)) : Price p ((u-t) / L t) := by
  obtain ⟨_,hu⟩ := hL.exactAt u
  exact (hL.exact_of_rel hp hu h).div_price_iff.mpr (hu.div_price_iff.mp h).sub_symm

lemma trans_rel {r : K} (hp : 0 < p) (h : Price p ((t-u) / L u)) (g : Price p ((r-t) / L t)) :
    Price p ((r-u) / L u) := by
  obtain ⟨_,hu⟩ := hL.exactAt u
  exact hu.div_price_iff.mpr
    (((hL.exact_of_rel hp hu h).div_price_iff.mp g).sub_trans (hu.div_price_iff.mp h))

omit hL in
lemma mk_of_lip {M : K} (pos : ∀ t, 0 < L t) (price : ∀ t, Price 0 (L t))
    (hM : Price 0 M) (h : ∀ t u, |L t-L u| ≤ M * |K.sin (t-u)|) : Width L := by
  refine ⟨pos,price,fun t u => ?_⟩
  by_cases h' : K.sin (t-u) = 0
  · have e := h t u
    rw [h',abs_zero,mul_zero,abs_nonpos_iff] at e
    exact ⟨0,.zero, by rw [e,zero_mul]⟩
  refine ⟨_, hM.of_abs_le ?_, (div_mul_cancel₀ _ h').symm⟩
  rw [abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr h')).mpr (h t u)).trans (le_abs_self _)

lemma price_sub_co (hs : Price a (s x)) (σ : Dir) : Price a (L (co x σ)-L x.1) := by
  apply Price.sub_symm
  apply hL.price_sub_sin
  rw [sin_sub_co]
  exact (σ.price_val.mul hs).mono (zero_add _).ge

lemma high_sub_co (hs : High a (s x)) (σ : Dir) : High a (L (co x σ)-L x.1) :=
  let ⟨_,hb,hs⟩ := hs
  (hL.price_sub_co hs σ).high hb

lemma price_co (hs : Price a (s x)) (ht : Price a (L x.1)) (σ : Dir) : Price a (L (co x σ)) :=
  ht.also (hL.price_sub_co hs σ)

end Width

/-! ### Core and polar regimes -/

lemma core_iff (ht : ExactPrice a (L x.1)) : Core L x ↔ High a (s x) :=
  ht.div_high_zero_iff

lemma Core.high_s (hx : Core L x) (ht : ExactPrice a (L x.1)) : High a (s x) :=
  (core_iff ht).mp hx

lemma Core.exact_co (hx : Core L x) (hL : Width L) (ht : ExactPrice a (L x.1)) (σ : Dir) :
    ExactPrice a (L (co x σ)) := ht.also (hL.high_sub_co (hx.high_s ht) σ)

lemma Core.exact_co_rel (hx : Core L x) (hL : Width L) (σ : Dir) :
    ExactPrice 0 (L (co x σ)/L x.1) :=
  let ⟨_, ht⟩ := hL.exactAt x.1
  ht.div_exact_zero_iff.mpr (hx.exact_co hL ht σ)

lemma core_of_zero (h : s x = 0) : Core L x := by
  rw [Core,h,zero_div]
  exact .zero

lemma s_ne (hx : ¬ Core L x) : s x ≠ 0 := mt core_of_zero hx

lemma not_core_iff (hL : Width L) (hs : ExactPrice a (s x)) :
    ¬ Core L x ↔ Price a (L x.1) := by
  obtain ⟨_,ht⟩ := hL.exactAt x.1
  rw [core_iff ht,hs.high_iff,not_lt,ht.price_iff]

lemma not_core_iff' (hL : Width L) :
    ¬ Core L x ↔ s x ≠ 0 ∧ Price 0 (L x.1 / s x) := by
  by_cases h : s x = 0
  · simp [core_of_zero h,h]
  obtain ⟨_,hs⟩ := exists_exact h
  rw [not_core_iff hL hs,hs.div_price_zero_iff,and_iff_right h]

lemma not_core_of_exact (hL : Width L) (hs : ExactPrice 0 (s x)) : ¬ Core L x :=
  (not_core_iff hL hs).mpr (hL.price _)

lemma polar_co (hx : ¬ Core L x) (hL : Width L) (hs : ExactPrice a (s x)) (σ : Dir) :
    Price a (L (co x σ)) :=
  hL.price_co hs.price ((not_core_iff hL hs).mp hx) σ

lemma polar_co_rel (hx : ¬ Core L x) (hL : Width L) (σ : Dir) :
    Price 0 (L (co x σ)/s x) :=
  let ⟨_, hs⟩ := exists_exact (s_ne hx)
  hs.div_price_zero_iff.mpr (polar_co hx hL hs σ)

lemma not_high_s_z (hs : High 0 (s x)) (hz : High 0 (KESU.z x)) : False := by
  have h := (hs.mul hs).add (hz.mul hz)
  rw [zero_add,← sq,← sq,sq_s_add_sq_z] at h
  exact ExactPrice.one.low h

lemma exact_z (hs : High 0 (s x)) : ExactPrice 0 (KESU.z x) :=
  ⟨KS3.price_z _,not_high_s_z hs⟩

lemma exact_s (hz : High 0 (KESU.z x)) : ExactPrice 0 (s x) :=
  ⟨price_s x, (not_high_s_z · hz)⟩

lemma Core.high_s_zero (hx : Core L x) (hL : Width L) : High 0 (s x) :=
  let ⟨_, ht⟩ := hL.exactAt x.1
  (hx.high_s ht).mono ((hL.price _).le ht.low)

lemma Core.exact_z (hx : Core L x) (hL : Width L) : ExactPrice 0 (KESU.z x) :=
  Rays.exact_z (hx.high_s_zero hL)

/-! ### Rim regime -/

lemma rim_iff (hm : ExactPrice a (L (mid x))) :
    Rim L p x ↔ Price (p+a) (χ x - K.pi/2) :=
  hm.div_price_iff

lemma rim_iff_z (hL : Width L) :
    Rim L p x ↔ Price p (KESU.z x / L (mid x)) := by
  obtain ⟨_,hm⟩ := hL.exactAt (mid x)
  rw [rim_iff hm,hm.div_price_iff,price_z_iff]

lemma rim_of_zero (h : KESU.z x = 0) : Rim L p x := by
  have e : χ x = K.pi/2 := (KS3.z_eq_zero_iff _).mp h
  rw [Rim,e,sub_self,zero_div]
  exact .zero

namespace Rim

variable (hx : Rim L p x)
include hx

lemma price_χ (hm : ExactPrice a (L (mid x))) : Price (p+a) (χ x - K.pi/2) :=
  (rim_iff hm).mp hx

lemma price_z (hm : ExactPrice a (L (mid x))) : Price (p+a) (KESU.z x) :=
  price_z_iff.mpr (hx.price_χ hm)

variable (hL : Width L) (hp : 0 < p)
include hL

lemma price_z_base : Price p (KESU.z x) :=
  let ⟨_, hm⟩ := hL.exactAt (mid x)
  (hx.price_z hm).mono (le_add_of_nonneg_right ((hL.price _).le hm.low))

lemma price_sub_co (hm : ExactPrice a (L (mid x))) (σ : Dir) :
    Price (p+a) (L (co x σ) - L (mid x)) :=
  hL.price_sub_sin (by rw [sin_co_sub_mid]; exact hx.price_z hm)

lemma price_sub_co_rel (σ : Dir) :
    Price p ((L (co x σ) - L (mid x))/L (mid x)) :=
  let ⟨_, hm⟩ := hL.exactAt (mid x)
  hm.div_price_iff.mpr (hx.price_sub_co hL hm σ)

include hp

lemma exact_s : ExactPrice 0 (s x) := Rays.exact_s ((hx.price_z_base hL).high hp)

lemma not_core : ¬ Core L x := not_core_of_exact hL (hx.exact_s hL hp)

lemma exact_co (hm : ExactPrice a (L (mid x))) (σ : Dir) :
    ExactPrice a (L (co x σ)) :=
  hm.also ((hx.price_sub_co hL hm σ).high (lt_add_of_pos_left _ hp))

lemma exact_co_rel (σ : Dir) : ExactPrice 0 (L (co x σ)/L (mid x)) :=
  let ⟨_, hm⟩ := hL.exactAt (mid x)
  hm.div_exact_zero_iff.mpr (hx.exact_co hL hp hm σ)

end Rim

lemma rim_iff_co (hL : Width L) (hp : 0 < p) (σ : Dir) :
    Rim L p x ↔ Price p (KESU.z x / L (co x σ)) := by
  constructor
  · intro hx
    obtain ⟨_, hm⟩ := hL.exactAt (mid x)
    exact (hx.exact_co hL hp hm σ).div_price_iff.mpr (hx.price_z hm)
  · intro hz
    obtain ⟨b, hc⟩ := hL.exactAt (co x σ)
    rw [hc.div_price_iff] at hz
    have h : Price (p+b) (L (mid x) - L (co x σ)) :=
      (hL.price_sub_sin (t := co x σ) (u := mid x) (by rw [sin_co_sub_mid]; exact hz)).sub_symm
    have hm := hc.also (h.high (lt_add_of_pos_left _ hp))
    rw [rim_iff hm,← price_z_iff]
    exact hz

lemma z_ne (hx : ¬ Rim L p x) : KESU.z x ≠ 0 := mt rim_of_zero hx

lemma not_rim_iff (hL : Width L) (hz : ExactPrice a (KESU.z x)) :
    ¬ Rim L p x ↔ High (a-p) (L (mid x)) := by
  obtain ⟨_, hm⟩ := hL.exactAt (mid x)
  rw [rim_iff_z hL,hm.div_price_iff,hz.price_iff,not_le,hm.high_iff,sub_lt_iff_lt_add']

lemma not_rim_iff_co (hL : Width L) (hp : 0 < p) (σ : Dir) (hz : ExactPrice a (KESU.z x)) :
    ¬ Rim L p x ↔ High (a-p) (L (co x σ)) := by
  obtain ⟨_, hc⟩ := hL.exactAt (co x σ)
  rw [rim_iff_co hL hp σ,hc.div_price_iff,hz.price_iff,not_le,hc.high_iff,sub_lt_iff_lt_add']

/-! ### Adjacency -/

namespace Adj

lemma refl (x : KESU) : Adj L p x x := by
  constructor <;> simp

lemma of_core (hx : Core L x)
    (ht : Price p ((y.1-x.1)/L x.1)) (hq : Price p ((L x.1)⁻¹ • (y.2.1 - x.2.1))) :
    Adj L p x y :=
  ⟨fun _ => ⟨ht,hq⟩,fun g => (g hx).elim⟩

lemma of_polar (hx : ¬ Core L x)
    (hc : ∀ σ, Price p ((co y σ - co x σ)/L (co x σ))) (hn : Price p (n y - n x)) :
    Adj L p x y :=
  ⟨fun g => (hx g).elim,fun _ => ⟨hc,hn⟩⟩

lemma core_at_iff (hx : Core L x) (ht : ExactPrice a (L x.1)) :
    Adj L p x y ↔ Price (p+a) (y.1-x.1) ∧ Price (p+a) (y.2.1-x.2.1) := by
  rw [← ht.div_price_iff,← ht.inv_smul_price_iff]
  exact ⟨fun g => g.core hx, fun g => of_core hx g.1 g.2⟩

lemma polar_iff (hx : ¬ Core L x) :
    Adj L p x y ↔ (∀ σ, Price p ((co y σ - co x σ)/L (co x σ))) ∧ Price p (n y - n x) :=
  ⟨fun g => g.polar hx, fun g => of_polar hx g.1 g.2⟩

variable (h : Adj L p x y) (hL : Width L)
include h

lemma price_n (hx : ¬ Core L x) : Price p (n y - n x) := (h.polar hx).2

include hL

lemma price_rel (σ : Dir) : Price p ((co y σ - co x σ)/L (co x σ)) := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := hL.exactAt x.1
    obtain ⟨ht',hq'⟩ := (core_at_iff hx ht).mp h
    exact (hx.exact_co hL ht σ).div_price_iff.mpr (price_co_sub ht' hq'.chi_sub σ)
  · exact (h.polar hx).1 σ

lemma price_width (σ : Dir) : Price p ((L (co y σ)-L (co x σ))/L (co x σ)) :=
  hL.price_rel (h.price_rel hL σ)

lemma price_co {σ : Dir} (hc : Price a (L (co x σ))) : Price (p+a) (co y σ - co x σ) :=
  let ⟨_,hc'⟩ := hL.exactAt (co x σ)
  (hc'.div_price_iff.mp (h.price_rel hL σ)).mono (by gcongr; exact hc.le hc'.low)

lemma price_time (hc : ∀ σ, Price a (L (co x σ))) : Price (p+a) (y.1-x.1) :=
  price_time_sub (fun σ => h.price_co hL (hc σ))

lemma price_χ (hc : ∀ σ, Price a (L (co x σ))) : Price (p+a) (χ y - χ x) :=
  price_χ_sub (fun σ => h.price_co hL (hc σ))

lemma price_s (hc : ∀ σ, Price a (L (co x σ))) : Price (p+a) (s y - s x) :=
  price_s_sub (h.price_χ hL hc)

lemma price_val (hs : Price a (s x)) (ht : Price a (L x.1)) :
    Price (p+a) (y.2.1 - x.2.1) := by
  by_cases hx : Core L x
  · obtain ⟨_,ht'⟩ := hL.exactAt x.1
    exact ((core_at_iff hx ht').mp h).2.mono (by gcongr; exact ht.le ht'.low)
  · exact price_val_sub (h.price_χ hL (hL.price_co hs ht))
      ((hs.smul (h.price_n hx)).mono (add_comm _ _).le)

lemma price_time_base : Price p (y.1-x.1) :=
  (h.price_time hL (fun _ => hL.price _)).mono (add_zero _).ge

lemma price_val_base : Price p (y.2.1-x.2.1) :=
  (h.price_val hL (Rays.price_s x) (hL.price _)).mono (add_zero _).ge

lemma price_s_rel (hx : ¬ Core L x) : Price p ((s y - s x)/s x) :=
  let ⟨_,hs⟩ := exists_exact (s_ne hx)
  hs.div_price_iff.mpr (h.price_s hL (polar_co hx hL hs))

variable (hp : 0 < p)
include hp

lemma exact_co (σ : Dir) (hc : ExactPrice a (L (co x σ))) :
    ExactPrice a (L (co y σ)) :=
  hL.exact_of_rel hp hc (h.price_rel hL σ)

lemma exact_co_rel (σ : Dir) : ExactPrice 0 (L (co y σ)/L (co x σ)) :=
  hL.exact_rel hp (h.price_rel hL σ)

lemma exact_core (hx : Core L x) (ht : ExactPrice a (L x.1)) : ExactPrice a (L y.1) :=
  hL.exact_of_rel hp ht (h.core hx).1

lemma exact_s (hx : ¬ Core L x) (hs : ExactPrice a (s x)) : ExactPrice a (s y) :=
  hs.also ((h.price_s hL (polar_co hx hL hs)).high (lt_add_of_pos_left _ hp))

lemma core_right (hx : Core L x) : Core L y :=
  let ⟨_,ht⟩ := hL.exactAt x.1
  have hδ := h.price_s hL (fun σ => (hx.exact_co hL ht σ).price)
  (core_iff (h.exact_core hL hp hx ht)).mpr
    ((hx.high_s ht).also (hδ.high (lt_add_of_pos_left _ hp)))

lemma polar_right (hx : ¬ Core L x) : ¬ Core L y :=
  let ⟨_,hs⟩ := exists_exact (s_ne hx)
  have hδ := hL.price_sub (h.price_time hL (polar_co hx hL hs))
  (not_core_iff hL (h.exact_s hL hp hx hs)).mpr
    (((not_core_iff hL hs).mp hx).also (hδ.mono (le_add_of_nonneg_left hp.le)))

lemma core_iff : Core L x ↔ Core L y :=
  ⟨h.core_right hL hp, fun hy => not_not.mp (fun hx => h.polar_right hL hp hx hy)⟩

lemma symm : Adj L p y x := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := hL.exactAt x.1
    obtain ⟨h₁,h₂⟩ := (core_at_iff hx ht).mp h
    exact (core_at_iff (h.core_right hL hp hx) (h.exact_core hL hp hx ht)).mpr
      ⟨h₁.sub_symm,h₂.sub_symm⟩
  · exact of_polar (h.polar_right hL hp hx)
      (fun σ => hL.symm_rel hp (h.price_rel hL σ)) (h.price_n hx).sub_symm

lemma trans (g : Adj L p y z) : Adj L p x z := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := hL.exactAt x.1
    obtain ⟨h₁,h₂⟩ := (core_at_iff hx ht).mp h
    obtain ⟨g₁,g₂⟩ :=
      (core_at_iff (h.core_right hL hp hx) (h.exact_core hL hp hx ht)).mp g
    exact (core_at_iff hx ht).mpr ⟨g₁.sub_trans h₁,g₂.sub_trans h₂⟩
  · exact of_polar hx
      (fun σ => hL.trans_rel hp (h.price_rel hL σ) (g.price_rel hL σ))
      ((g.price_n (h.polar_right hL hp hx)).sub_trans (h.price_n hx))

omit h in
lemma equivalence : Equivalence (Adj L p) :=
  ⟨refl,fun h => h.symm hL hp,fun h g => h.trans hL hp g⟩

lemma price_mid (hx : Rim L p x) : Price p ((mid y - mid x)/L (mid x)) := by
  obtain ⟨_,hm⟩ := hL.exactAt (mid x)
  rw [hm.div_price_iff,mid,mid,sub_sub_sub_cancel_right]
  exact h.price_time hL fun σ => (hx.exact_co hL hp hm σ).price

lemma exact_mid (hx : Rim L p x) (hm : ExactPrice a (L (mid x))) :
    ExactPrice a (L (mid y)) :=
  hL.exact_of_rel hp hm (h.price_mid hL hp hx)

lemma rim_right (hx : Rim L p x) : Rim L p y :=
  let ⟨_,hm⟩ := hL.exactAt (mid x)
  (rim_iff (h.exact_mid hL hp hx hm)).mpr
    ((h.price_χ hL fun σ => (hx.exact_co hL hp hm σ).price).sub_trans (hx.price_χ hm))

lemma rim_iff : Rim L p x ↔ Rim L p y :=
  ⟨h.rim_right hL hp,(h.symm hL hp).rim_right hL hp⟩

omit h in
lemma rim_at_iff (hx : Rim L p x) (hm : ExactPrice a (L (mid x))) :
    Adj L p x y ↔ Price (p+a) (y.1-x.1) ∧ Price (p+a) (χ y-χ x) ∧ Price p (n y-n x) := by
  constructor
  · intro h
    have hc := fun σ => (hx.exact_co hL hp hm σ).price
    exact ⟨h.price_time hL hc,h.price_χ hL hc,h.price_n (hx.not_core hL hp)⟩
  · rintro ⟨ht,hχ,hn⟩
    exact of_polar (hx.not_core hL hp)
      (fun σ => (hx.exact_co hL hp hm σ).div_price_iff.mpr (price_co_sub ht hχ σ)) hn

lemma high_χ (hx : ¬ Rim L p x) (hz : ExactPrice a (KESU.z x)) :
    High a (χ y - χ x) := by
  obtain ⟨u,hu,hu'⟩ := (not_rim_iff_co hL hp .plus hz).mp hx
  obtain ⟨v,hv,hv'⟩ := (not_rim_iff_co hL hp .minus hz).mp hx
  refine (h.price_χ hL ?_).high (sub_lt_iff_lt_add'.mp (lt_min hu hv))
  intro σ
  cases σ with
  | plus => exact hu'.mono (min_le_left ..)
  | minus => exact hv'.mono (min_le_right ..)

lemma high_z (hx : ¬ Rim L p x) (hz : ExactPrice a (KESU.z x)) :
    High a (KESU.z y - KESU.z x) :=
  let ⟨_,hv,h'⟩ := h.high_χ hL hp hx hz
  (price_z_sub h').high hv

lemma z_pos (hx : ¬ Rim L p x) (hz : 0 ≤ KESU.z x) : 0 < KESU.z y := by
  obtain ⟨_,hz'⟩ := exists_exact (z_ne hx)
  have hlt := (h.high_z hL hp hx hz').sub_symm.abs_lt hz'.low
  rw [abs_of_nonneg hz] at hlt
  simpa using sub_lt_iff_lt_add.mp (abs_lt.mp hlt).2

lemma z_nonneg_iff (hx : ¬ Rim L p x) : 0 ≤ KESU.z x ↔ 0 ≤ KESU.z y :=
  ⟨fun hz => (h.z_pos hL hp hx hz).le,
   fun hz => ((h.symm hL hp).z_pos hL hp ((not_congr (h.rim_iff hL hp)).mp hx) hz).le⟩

end Adj

/-- Core coordinates. -/
lemma adj_core_xyz_iff (hL : Width L) (hp : 0 < p) (hx : Core L x)
    (ht : ExactPrice a (L x.1)) :
    Adj L p x y ↔ Price (p+a) (y.1-x.1) ∧
      Price (p+a) (KS3.xyz y.2 - KS3.xyz x.2) ∧ (0 ≤ KESU.z x ↔ 0 ≤ KESU.z y) := by
  constructor
  · intro h
    obtain ⟨ht',hv⟩ := (Adj.core_at_iff hx ht).mp h
    exact ⟨ht',hv.imQ,h.z_nonneg_iff hL hp (fun g => g.not_core hL hp hx)⟩
  rintro ⟨ht',hi,hz⟩
  apply (Adj.core_at_iff hx ht).mpr
  refine ⟨ht',.of_imQ_reQ hi ?_⟩
  change Price (p+a) (KESU.z y - KESU.z x)
  have hlo : Low 0 (KESU.z x + KESU.z y) := by
    apply (hx.exact_z hL).low.of_abs_le
    by_cases hz' : 0 ≤ KESU.z x
    · rw [abs_of_nonneg hz']
      exact (le_add_of_nonneg_right (hz.mp hz')).trans (le_abs_self _)
    · rw [abs_of_nonpos (le_of_not_ge hz')]
      exact (neg_le_neg (add_le_of_nonpos_right (le_of_not_ge (mt hz.mpr hz')))).trans
        (neg_le_abs _)
  have hs : Price (p+a) (s x - s y) := by
    rw [s_eq,s_eq]
    exact hi.sub_symm.krad_sub
  have e : KESU.z y - KESU.z x = (s x - s y)*(s x + s y)/(KESU.z x + KESU.z y) := by
    rw [eq_div_iff hlo.ne_zero]
    linear_combination sq_s_add_sq_z y - sq_s_add_sq_z x
  rw [e]
  exact ((hs.mul ((price_s x).add (price_s y))).div hlo).mono (by rw [sub_zero,add_zero])

/-- The rim consists exactly of the boxes meeting the wall. -/
lemma rim_iff_adj (hL : Width L) (hp : 0 < p) :
    Rim L p x ↔ ∃ y, Adj L p x y ∧ KESU.z y = 0 := by
  constructor
  · intro hx
    obtain ⟨_,hm⟩ := hL.exactAt (mid x)
    let u : KS2 := ⟨n x,dot_n (hx.exact_s hL hp).ne_zero⟩
    let y : KESU := (x.1,KS3.polar (K.pi/2) u)
    have e : χ y = K.pi/2 :=
      KS3.chi_polar u K.pi_div_two_mem_Icc.1 K.pi_div_two_mem_Icc.2
    have en : n y = n x :=
      n_polar _ _ u (half_pos K.pi_pos) (half_lt_self K.pi_pos)
    refine ⟨y, (Adj.rim_at_iff hL hp hx hm).mpr ?_, (KS3.z_eq_zero_iff _).mpr e⟩
    rw [e,en,show y.1 = x.1 from rfl,sub_self,sub_self]
    exact ⟨.zero,(hx.price_χ hm).sub_symm,.zero⟩
  · rintro ⟨_,h,hz⟩
    exact (h.rim_iff hL hp).mpr (rim_of_zero hz)

/-! ### Refinement -/

variable {L' : K → K} {p' : ℝ}

structure Finer (L' : K → K) (p' : ℝ) (L : K → K) (p : ℝ) : Prop where
  old : Width L
  new : Width L'
  le : p ≤ p'
  price_rel (t : K) : Price 0 (L' t / L t)

namespace Finer

variable (h : Finer L' p' L p)
include h

lemma price {t : K} (ht : Price a (L t)) : Price a (L' t) := by
  obtain ⟨_,ht'⟩ := h.old.exactAt t
  exact (ht'.div_price_zero_iff.mp (h.price_rel t)).mono (ht.le ht'.low)

lemma high {t : K} (ht : High a (L t)) : High a (L' t) :=
  let ⟨_,hb,ht⟩ := ht
  (h.price ht).high hb

lemma core (hx : Core L' x) : Core L x :=
  let ⟨_,ht⟩ := h.old.exactAt x.1
  let ⟨_,ht'⟩ := h.new.exactAt x.1
  (core_iff ht).mpr ((hx.high_s ht').mono ((h.price ht.price).le ht'.low))

lemma rim (hx : Rim L' p' x) : Rim L p x :=
  let ⟨_,hm⟩ := h.old.exactAt (mid x)
  let ⟨_,hm'⟩ := h.new.exactAt (mid x)
  (rim_iff hm).mpr
    ((hx.price_χ hm').mono (add_le_add h.le ((h.price hm.price).le hm'.low)))

lemma adj (g : Adj L' p' x y) : Adj L p x y := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := h.old.exactAt x.1
    have hs := (hx.high_s ht).price
    have ht' := h.price ht.price
    exact (Adj.core_at_iff hx ht).mpr
      ⟨(g.price_time h.new (h.new.price_co hs ht')).mono (add_le_add h.le le_rfl),
        (g.price_val h.new hs ht').mono (add_le_add h.le le_rfl)⟩
  · refine Adj.of_polar hx (fun σ => ?_) ((g.price_n (mt h.core hx)).mono h.le)
    obtain ⟨_,hc⟩ := h.old.exactAt (co x σ)
    exact hc.div_price_iff.mpr
      ((g.price_co h.new (h.price hc.price)).mono (add_le_add h.le le_rfl))

end Finer

/-! ### Symmetries -/

lemma χ_inversion (x : KESU) : χ (KESU.inversion x) = χ x := KS3.chi_inv _
lemma s_inversion (x : KESU) : s (KESU.inversion x) = s x :=
  congrArg K.sin (χ_inversion x)

lemma n_inversion (x : KESU) : n (KESU.inversion x) = -n x := by
  rw [n,s_inversion,KESU.inversion]
  change (s x)⁻¹ • KS3.xyz x.2⁻¹ = _
  rw [KS3.xyz_inv, smul_neg, n]

lemma co_inversion (x : KESU) (σ : Dir) : co (KESU.inversion x) σ = co x σ := by
  rw [co,χ_inversion]
  rfl

lemma core_inversion : Core L (KESU.inversion x) ↔ Core L x := by
  rw [Core,s_inversion]
  rfl

lemma rim_inversion : Rim L p (KESU.inversion x) ↔ Rim L p x := by
  rw [Rim,χ_inversion]
  rfl

lemma Adj.inversion (h : Adj L p x y) (hL : Width L) :
    Adj L p (KESU.inversion x) (KESU.inversion y) := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := hL.exactAt x.1
    obtain ⟨ht',hq⟩ := (Adj.core_at_iff hx ht).mp h
    refine (Adj.core_at_iff (core_inversion.mpr hx) ht).mpr
      ⟨ht',.of_imQ_reQ ?_ hq.reQ⟩
    change Price _ (KS3.xyz y.2⁻¹ - KS3.xyz x.2⁻¹)
    rw [KS3.xyz_inv,KS3.xyz_inv,neg_sub_neg]
    exact hq.sub_symm.imQ
  · apply Adj.of_polar ((not_congr core_inversion).mpr hx)
    · intro σ
      rw [co_inversion,co_inversion]
      exact (h.polar hx).1 σ
    · rw [n_inversion,n_inversion,neg_sub_neg]
      exact (h.price_n hx).sub_symm

lemma χ_mirror (x : KESU) : χ (KESU.mirror x) = K.pi - χ x := KS3.chi_mirror _

lemma s_mirror (x : KESU) : s (KESU.mirror x) = s x := by
  rw [s,χ_mirror,K.sin_pi_sub,s]

lemma n_mirror (x : KESU) : n (KESU.mirror x) = n x := by
  rw [n,s_mirror]
  change (s x)⁻¹ • KS3.xyz (KS3.mirror x.2) = _
  rw [KS3.xyz_mirror,n]

lemma co_mirror (x : KESU) (σ : Dir) :
    co (KESU.mirror x) σ = co x (-σ) - σ.val * K.pi := by
  rw [co,χ_mirror,show (KESU.mirror x).1 = x.1 from rfl,co,Dir.val_neg]
  ring

lemma Width.co_mirror (hL : Width L) (x : KESU) (σ : Dir) :
    L (co (KESU.mirror x) σ) = L (co x (-σ)) := by
  rw [Rays.co_mirror]
  exact hL.sub_of_sin_zero _ (by rw [Dir.sin_val_mul,K.sin_pi,mul_zero])

lemma core_mirror : Core L (KESU.mirror x) ↔ Core L x := by
  rw [Core,s_mirror]
  rfl

lemma rim_mirror : Rim L p (KESU.mirror x) ↔ Rim L p x := by
  rw [Rim,χ_mirror,show K.pi - χ x - K.pi/2 = -(χ x - K.pi/2) by ring,
      neg_div,price_neg_iff]
  rfl

lemma Adj.mirror (h : Adj L p x y) (hL : Width L) :
    Adj L p (KESU.mirror x) (KESU.mirror y) := by
  by_cases hx : Core L x
  · obtain ⟨_,ht⟩ := hL.exactAt x.1
    obtain ⟨ht',hq⟩ := (Adj.core_at_iff hx ht).mp h
    refine (Adj.core_at_iff (core_mirror.mpr hx) ht).mpr
      ⟨ht',.of_imQ_reQ ?_ ?_⟩
    · change Price _ (KS3.xyz (KS3.mirror y.2) - KS3.xyz (KS3.mirror x.2))
      rw [KS3.xyz_mirror,KS3.xyz_mirror]
      exact hq.imQ
    · change Price _ (-KS3.z y.2 - -KS3.z x.2)
      rw [neg_sub_neg]
      exact hq.sub_symm.reQ
  · apply Adj.of_polar ((not_congr core_mirror).mpr hx)
    · intro σ
      rw [hL.co_mirror,co_mirror,co_mirror,sub_sub_sub_cancel_right]
      exact (h.polar hx).1 _
    · rw [n_mirror,n_mirror]
      exact h.price_n hx

lemma co_shift (x : KESU) (t : K) (σ : Dir) :
    co (KESU.shift t x) σ = co x σ + t := add_sub_right_comm ..

lemma mid_shift (x : KESU) (t : K) :
    mid (KESU.shift t x) = mid x + t := add_sub_right_comm ..

variable {t : K}

lemma core_shift (hL : Width L) (ht : K.sin t = 0) :
    Core L (KESU.shift t x) ↔ Core L x := by
  rw [Core,show (KESU.shift t x).1 = x.1 + t from rfl,hL.add_of_sin_zero _ ht]
  rfl

lemma rim_shift (hL : Width L) (ht : K.sin t = 0) :
    Rim L p (KESU.shift t x) ↔ Rim L p x := by
  rw [Rim,mid_shift,hL.add_of_sin_zero _ ht]
  rfl

lemma Adj.shift (h : Adj L p x y) (hL : Width L) (ht : K.sin t = 0) :
    Adj L p (KESU.shift t x) (KESU.shift t y) := by
  constructor
  · intro hx
    rw [show (KESU.shift t x).1 = x.1 + t from rfl,
        show (KESU.shift t y).1 = y.1 + t from rfl,add_sub_add_right_eq_sub,
        hL.add_of_sin_zero _ ht]
    exact h.core ((core_shift hL ht).mp hx)
  · intro hx
    have g := h.polar ((not_congr (core_shift hL ht)).mp hx)
    refine ⟨fun σ => ?_,g.2⟩
    rw [co_shift,co_shift,add_sub_add_right_eq_sub,hL.add_of_sin_zero _ ht]
    exact g.1 σ

/-! ### Linearity of measurements -/

lemma view_core (hx : Core L x) (ξ : Cov) :
    view L p x ξ = (L x.1 • ξ, 0, 0) := ite_eq_left hx

lemma view_polar (hx : ¬ Core L x) (hr : ¬ Rim L p x) (ξ : Cov) :
    view L p x ξ = (0, (fun σ => L (co x σ) * w x σ ξ), J x ξ) := by
  rw [view,ite_eq_right hx,ite_eq_right hr]

lemma view_rim_of (hx : ¬ Core L x) (hr : Rim L p x) (ξ : Cov) :
    view L p x ξ = ((L (mid x) * ξ.1, 0), 0, J x ξ) := by
  rw [view,ite_eq_right hx,ite_eq_left hr]

lemma view_rim (hL : Width L) (hp : 0 < p) (hr : Rim L p x) (ξ : Cov) :
    view L p x ξ = ((L (mid x) * ξ.1, 0), 0, J x ξ) :=
  view_rim_of (hr.not_core hL hp) hr ξ

section
variable (L : K → K) (p : ℝ) (x : KESU) (σ : Dir)
variable (c : K) (ξ η : Cov)

lemma R_add : R x (ξ+η) = R x ξ + R x η := by
  rw [R,Prod.snd_add,kreQ_add,neg_add,add_div,R,R]

lemma R_smul : R x (c • ξ) = c * R x ξ := by
  rw [R,Prod.smul_snd,kreQ_smul,← mul_neg,mul_div_assoc,R]

lemma w_add : w x σ (ξ+η) = w x σ ξ + w x σ η := by
  rw [w,w,w,R_add,Prod.fst_add,mul_add,add_add_add_comm,add_div]

lemma w_smul : w x σ (c • ξ) = c * w x σ ξ := by
  rw [w,w,R_smul,Prod.smul_fst,smul_eq_mul,mul_left_comm σ.val,← mul_add,mul_div_assoc]

lemma J_add : J x (ξ+η) = J x ξ + J x η := kcross3_add ..

lemma J_smul : J x (c • ξ) = c • J x ξ := kcross3_smul ..

lemma view_add : view L p x (ξ+η) = view L p x ξ + view L p x η := by
  by_cases hx : Core L x
  · rw [view_core hx,view_core hx,view_core hx,smul_add]
    ext <;> simp
  by_cases hr : Rim L p x
  · rw [view_rim_of hx hr,view_rim_of hx hr,view_rim_of hx hr,J_add,Prod.fst_add,mul_add]
    ext <;> simp
  rw [view_polar hx hr,view_polar hx hr,view_polar hx hr,J_add]
  ext <;> simp [w_add,mul_add]

lemma view_smul : view L p x (c • ξ) = c • view L p x ξ := by
  by_cases hx : Core L x
  · rw [view_core hx,view_core hx,smul_comm _ c]
    ext <;> simp
  by_cases hr : Rim L p x
  · rw [view_rim_of hx hr,view_rim_of hx hr,J_smul,
        Prod.smul_fst,smul_eq_mul,mul_left_comm _ c]
    ext <;> simp
  rw [view_polar hx hr,view_polar hx hr,J_smul]
  ext <;> simp [w_smul,mul_left_comm _ c]

end

variable (L : K → K) (p : ℝ) (x : KESU) (σ : Dir) (ξ η : Cov)

def viewL : Cov →ₗ[K] View where
  toFun := view L p x
  map_add' := view_add L p x
  map_smul' := view_smul L p x

@[simp] lemma view_zero : view L p x 0 = 0 := map_zero (viewL L p x)
lemma view_neg : view L p x (-ξ) = -view L p x ξ := map_neg (viewL L p x) ξ
lemma view_sub : view L p x (ξ-η) = view L p x ξ - view L p x η := map_sub (viewL L p x) ξ η

lemma view_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    view L p x (∑ i ∈ S, f i) = ∑ i ∈ S, view L p x (f i) :=
  map_sum (viewL L p x) f S

def wL : Cov →ₗ[K] K where
  toFun := w x σ
  map_add' := w_add x σ
  map_smul' := w_smul x σ

@[simp] lemma w_zero : w x σ 0 = 0 := map_zero (wL x σ)
lemma w_neg : w x σ (-ξ) = -w x σ ξ := map_neg (wL x σ) ξ
lemma w_sub : w x σ (ξ-η) = w x σ ξ - w x σ η := map_sub (wL x σ) ξ η

lemma w_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    w x σ (∑ i ∈ S, f i) = ∑ i ∈ S, w x σ (f i) :=
  map_sum (wL x σ) f S

def RL : Cov →ₗ[K] K where
  toFun := R x
  map_add' := R_add x
  map_smul' := R_smul x

@[simp] lemma R_zero : R x 0 = 0 := map_zero (RL x)
lemma R_neg : R x (-ξ) = -R x ξ := map_neg (RL x) ξ
lemma R_sub : R x (ξ-η) = R x ξ - R x η := map_sub (RL x) ξ η

lemma R_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    R x (∑ i ∈ S, f i) = ∑ i ∈ S, R x (f i) :=
  map_sum (RL x) f S

def JL : Cov →ₗ[K] Vec where
  toFun := J x
  map_add' := J_add x
  map_smul' := J_smul x

@[simp] lemma J_zero : J x 0 = 0 := map_zero (JL x)
lemma J_neg : J x (-ξ) = -J x ξ := map_neg (JL x) ξ
lemma J_sub : J x (ξ-η) = J x ξ - J x η := map_sub (JL x) ξ η

lemma J_sum {ι : Type*} (S : Finset ι) (f : ι → Cov) :
    J x (∑ i ∈ S, f i) = ∑ i ∈ S, J x (f i) :=
  map_sum (JL x) f S

end Echo.Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
