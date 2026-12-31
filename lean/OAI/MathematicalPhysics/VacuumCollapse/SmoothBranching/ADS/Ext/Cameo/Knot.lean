module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Knot interpolation

We prescribe angular homogeneous Taylor jets by taking the degree
`k` coefficient along `k+1` lines. We can also read these coefficients
via divided differences on a very small mesh (this is useful to lift
the jets as a function of the other variables).

The interactions used in the optical prescription provide kernels on
these angular variables. At a fixed degree each such
**column** contributes a vector proportional to `shape b` where
`b` is its wave vector. Prescribing the moments at a column's own
degree and imposing their vanishing at the other degrees of the jet
makes the synthesis block diagonal. We recover all jet coordinates by
inversion, even after certain changes of angular arguments common to
the columns (when the matrix becomes block triangular instead).

This file is the low analytic/algebraic API for these operations.

Compare ADS bchirp, optical dictionary, especially the paragraph on
interpolation and size, and the Vandermonde moment interpolation used
there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Matrix

/-- An angular jet coordinate: degree and transverse slope. -/
@[ext]
structure Channel (n : ℕ) where
  k : ℕ
  le : k ≤ n
  line : Fin (k+1)
deriving DecidableEq

variable {n : ℕ}

namespace Channel

def slope (c : Channel n) : Fin (n+1) :=
  Fin.castLE (Nat.add_le_add_right c.le _) c.line

def equiv (n : ℕ) : Channel n ≃ (Σ k : Fin (n+1), Fin (k.val+1)) where
  toFun c := ⟨⟨_, Nat.lt_succ_iff.mpr c.le⟩, c.line⟩
  invFun x := ⟨_, Nat.le_of_lt_succ x.1.isLt, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Channel n) := Fintype.ofEquiv _ (equiv n).symm

end Channel

section

variable [Zoom]

abbrev Screen := Fin 2 → K

namespace Channel

variable (c : Channel n)

/-- Direction with integer slope. -/
def dir : Screen := ![1, c.line.val]

def sample (e : ℝ) (i : Fin (c.k+1)) : Screen :=
  (mon e * i.val) • c.dir

@[no_expose] def scale (e : ℝ) (i : Fin (c.k+1)) : K :=
  mon (-(c.k * e)) * K.real
    ((vandermonde (fun i : Fin (c.k+1) => (i.val : ℝ)))⁻¹ (Fin.last _) i)

theorem scale_def (e : ℝ) (i : Fin (c.k+1)) :
    c.scale e i = mon (-(c.k * e)) * K.real
      ((vandermonde (fun i : Fin (c.k+1) => (i.val : ℝ)))⁻¹ (Fin.last _) i) := by
  rw [scale]

end Channel

variable {A : Type}

def jet [Sub A] [SMul K A] [Prices A] (n : ℕ) (f : Screen → A) (c : Channel n) : A :=
  coeffZ (fun t => f (t • c.dir)) c.k

/-- Numerically sampled jet coefficient. -/
def dd [AddCommMonoid A] [SMul K A]
    (n : ℕ) (e : ℝ) (f : Screen → A) (c : Channel n) : A :=
  ∑ i, c.scale e i • f (c.sample e i)

/-- Optical pole kernel. -/
def kernel (t : K) (b z : Screen) : K :=
  (t + b ⬝ᵥ z)⁻¹ ^ 2

def shape (b : Screen) (c : Channel n) : K :=
  (-1)^c.k * (c.k + 1 : K) * (b ⬝ᵥ c.dir)^c.k
variable {ι : Type} [Fintype ι]

/-- Inverse power moment contributing to the jet along a direction. -/
def moment {R : Type} [Field R] (t a : ι → R) (k : ℕ) : R :=
  ∑ i, a i * (t i)⁻¹ ^ (k+2)

/-- Pole stencil response. -/
def column (t a : ι → K) (b z : Screen) : K :=
  ∑ i, a i * kernel (t i) b z

/-- Delivery across the range of slopes. -/
structure Spans {κ : Type} (b : κ → Screen) : Prop where
  coords :
    ∃ u L : κ → K, (∀ i, b i = ![u i, u i * L i]) ∧
    (∀ i, ExactPrice 0 (u i)) ∧ (∀ i, Price 0 (L i)) ∧
    (∀ i j, i ≠ j → ExactPrice 0 (L i - L j))

end

/-! ## Contract -/

local macro "∀cart " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

class KnotTheory : Prop where
  /-- A mesh inside the angular aperture computes accurate Taylor
  coefficients. -/
  taylor : ∀ [Zoom], ∀cart A,
    ∀ {f : Screen → A} {p s : ℝ} {n : ℕ} (c : Channel n),
    Hol f (disc s 0) →
    (∀ z ∈ disc s 0, Price p (f z)) →
    Price (p - c.k*s) (jet n f c) ∧
    ∀ e, s < e → Price (p+e-(c.k+1)*s) (dd n e f c - jet n f c)
  /-- Recover a value to Taylor accuracy. -/
  recover : ∀ [Zoom], ∀cart A,
    ∀ {f : Screen → A} {p s w r : ℝ} {n : ℕ} {z : Screen},
    Hol f (disc s 0) →
    (∀ z ∈ disc s 0, Price p (f z)) →
    (∀ c : Channel n, Price w (jet n f c)) →
    Price r z → s < r → 0 ≤ r →
    Price (min w (p+((n : ℝ)+1)*(r-s))) (f z)
  jet_column : ∀ [Zoom] {ι : Type} [Fintype ι] {t : ι → K}
    {b : Screen} (a : ι → K) {n : ℕ} (c : Channel n),
    (∀ i, ExactPrice 0 (t i)) →
    Price 0 b →
    jet n (column t a b) c = moment t a c.k * shape b c
  /-- Place moments, simultaneously closing a large polynomial
  annihilation range for the regular part of the transaction. -/
  stencil (n stop N d : ℕ) (t : Fin N → ℝ) :
    n + stop + 3 ≤ N → Function.Injective t → (∀ i, t i ≠ 0) →
    ∃ a : Fin N → ℝ,
      (∀ i, a i ≠ 0) ∧
      (∀ j < stop, ∑ i, a i * (t i)^j = 0) ∧
      (∀ k ≤ n, moment t a k = if k = d then 1 else 0)
  /-- Invert the kernel response matrix through a recharting. -/
  right_inverse : ∀ [Zoom] {n : ℕ} {ι : Type} [Fintype ι]
    {b : Fin (n+1) → Screen} {t a : Channel n → ι → K}
    {R : Screen → K} {Z : Screen → Screen} {j : K}
    {J : Matrix (Channel n) (Channel n) K},
    Spans b →
    (∀ d i, ExactPrice 0 (t d i)) →
    (∀ d i, Price 0 (a d i)) →
    (∀ d k, k ≤ n → moment (t d) (a d) k = if k = d.k then 1 else 0) →
    Hol R (disc 0 0) →
    Hol Z (disc 0 0) →
    (∀ z ∈ disc 0 0, Price 0 (R z)) →
    (∀ z ∈ disc 0 0, Price 0 (Z z)) →
    ExactPrice 0 (R 0) → Z 0 = 0 →
    (∀ v, difZ Z 0 v = j • v) → ExactPrice 0 j →
    (∀ c d, J c d = jet n (fun z =>
      R z * column (t d) (a d) (b d.slope) (Z z)) c) →
    ∃ J' : Matrix (Channel n) (Channel n) K,
      (∀ c d, Price 0 (J' c d)) ∧ J * J' = 1
/-! ## Elementary operations -/

variable [Zoom] {ι A : Type} {p s r e q : ℝ}

namespace Channel

variable (c : Channel n)

omit [Zoom] in
theorem slope_val : c.slope.val = c.line.val := rfl

theorem price_dir : Price 0 c.dir := by
  intro i
  fin_cases i
  · exact Price.one
  · exact Price.natCast _

theorem price_sample (e : ℝ) (i : Fin (c.k+1)) : Price e (c.sample e i) := by
  simpa only [sample, add_zero] using
    ((Price.mon e).mul (Price.natCast i.val)).smul c.price_dir

theorem sample_mem (i : Fin (c.k+1)) (h : s < e) :
    c.sample e i ∈ disc s 0 := by
  rw [mem_disc, sub_zero]
  exact (c.price_sample e i).high h

theorem price_scale (e : ℝ) (i : Fin (c.k+1)) :
    Price (-(c.k*e)) (c.scale e i) := by
  rw [scale_def]
  exact ((Price.mon (-(c.k*e))).mul (Price.real _)).mono (by rw [add_zero])

end Channel

section

variable [AddCommMonoid A] [Module K A]

theorem dd_congr {f g : Screen → A} {c : Channel n}
    (h : ∀ i, f (c.sample e i) = g (c.sample e i)) :
    dd n e f c = dd n e g c :=
  Finset.sum_congr rfl fun i _ => congrArg _ (h i)

variable (e)

theorem dd_zero (c : Channel n) :
    dd n e (fun _ => 0 : Screen → A) c = 0 := by simp [dd]

theorem dd_add (f g : Screen → A) (c : Channel n) :
    dd n e (fun z => f z + g z) c = dd n e f c + dd n e g c := by
  simp only [dd, smul_add, Finset.sum_add_distrib]
theorem dd_sum (s : Finset ι) (f : ι → Screen → A) (c : Channel n) :
    dd n e (fun z => ∑ i ∈ s, f i z) c = ∑ i ∈ s, dd n e (f i) c := by
  simp only [dd, Finset.smul_sum]
  exact Finset.sum_comm

theorem dd_const_smul {R : Type} [DistribSMul R A] [SMulCommClass K R A]
    (a : R) (f : Screen → A) (c : Channel n) :
    dd n e (fun z => a • f z) c = a • dd n e f c := by
  unfold dd
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem dd_smul_const (f : Screen → K) (a : A) (c : Channel n) :
    dd n e (fun z => f z • a) c = dd n e f c • a := by
  unfold dd
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => (smul_assoc ..).symm

end

theorem dd_sub [AddCommGroup A] [Module K A]
    (e : ℝ) (f g : Screen → A) (c : Channel n) :
    dd n e (fun z => f z - g z) c = dd n e f c - dd n e g c := by
  simp only [dd, smul_sub, Finset.sum_sub_distrib]
/-- Crude price with mesh loss. -/
theorem price_dd_raw [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A] [PriceSMul K A]
    {f : Screen → A} {c : Channel n}
    (hp : ∀ i, Price p (f (c.sample e i))) :
    Price (p - c.k*e) (dd n e f c) := by
  rw [sub_eq_add_neg, add_comm]
  exact .sum fun i _ => (c.price_scale e i).smul (hp i)

variable {b : Screen}

private theorem price_dot {z : Screen} (hb : Price 0 b) (hz : Price p z) : Price p (b ⬝ᵥ z) :=
  .sum fun i _ => by simpa only [zero_add] using (hb i).mul (hz i)

private theorem hol_dot (b : Screen) (S : Set Screen) :
    Hol (fun z => b ⬝ᵥ z) S :=
  .sum fun i _ => .mul (.const _) (Hol.id.apply i)

theorem price_shape (hb : Price 0 b) (c : Channel n) : Price 0 (shape b c) := by
  simpa only [shape, mul_zero, add_zero] using
    ((Price.one.neg.pow c.k).mul ((Price.natCast c.k).add Price.one)).mul
      ((price_dot hb c.price_dir).pow c.k)

theorem exact_pole {t : K} {z : Screen}
    (ht : ExactPrice 0 t) (hb : Price 0 b) (hz : z ∈ disc 0 0) :
    ExactPrice 0 (t + b ⬝ᵥ z) := by
  rw [mem_disc, sub_zero] at hz
  obtain ⟨_, hp, hz⟩ := hz
  exact ht.add ((price_dot hb hz).high hp)

theorem price_kernel {t : K} {z : Screen}
    (ht : ExactPrice 0 t) (hb : Price 0 b) (hz : z ∈ disc 0 0) :
    Price 0 (kernel t b z) := by
  simpa only [kernel, neg_zero, mul_zero] using (exact_pole ht hb hz).inv.price.pow 2

theorem hol_kernel [ArcTheory] {t : K} (ht : ExactPrice 0 t) (hb : Price 0 b) :
    Hol (kernel t b) (disc 0 0) :=
  .pow (.inv (.add (.const _) (hol_dot b _)) (fun _ hz => exact_pole ht hb hz)) 2

omit [Zoom] in
theorem map_moment {R S : Type} [Field R] [Field S]
    [Fintype ι] (f : R →+* S) (t a : ι → R) (k : ℕ) :
    f (moment t a k) = moment (f ∘ t) (f ∘ a) k := by
  simp [moment]

section

variable [Fintype ι] {t a : ι → K}

theorem price_column {z : Screen} (ht : ∀ i, ExactPrice 0 (t i)) (ha : ∀ i, Price 0 (a i))
    (hb : Price 0 b) (hz : z ∈ disc 0 0) :
    Price 0 (column t a b z) :=
  .sum fun i _ => ((ha i).mul (price_kernel (ht i) hb hz)).mono (zero_add _).ge

theorem hol_column [ArcTheory] (ht : ∀ i, ExactPrice 0 (t i)) (hb : Price 0 b) :
    Hol (column t a b) (disc 0 0) :=
  .sum fun i _ => .mul (.const _) (hol_kernel (ht i) hb)

end

theorem Spans.price {b : ι → Screen} (h : Spans b) (i : ι) : Price 0 (b i) := by
  obtain ⟨u, L, hb, hu, hl, _⟩ := h.coords
  rw [hb]
  intro j
  fin_cases j
  · exact (hu i).price
  · exact ((hu i).price.mul (hl i)).mono (zero_add _).ge

/-! ## Aperture estimates -/

namespace KnotTheory

omit [Zoom] in
private theorem close_aperture [Prices A] {v : A} (hs : 0 < s) (k : ℕ)
    (h : ∀ u, 0 < u → u < s → Price (p - k*u) v) : Price p v := by
  refine Price.close fun q hq => ?_
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hs
    (div_pos (sub_pos.mpr hq) (show 0 < (k:ℝ)+1 from by positivity)))
  apply (h u hu (lt_min_iff.mp hu').1).mono
  have hlt := (lt_div_iff₀' (by positivity)).mp (lt_min_iff.mp hu').2
  exact le_sub_comm.mp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.le).trans hlt.le)

variable [KnotTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Screen → A} {c : Channel n}

theorem price_dd (hf : Hol f (disc s 0)) (hp : ∀ z ∈ disc s 0, Price p (f z))
    (he : s < e) :
    Price (p - c.k*s) (dd n e f c) := by
  have ⟨h, h'⟩ := taylor c hf hp
  specialize h' e he
  rw [add_mul, one_mul, add_sub_add_comm] at h'
  have h'' := h'.mono (le_add_of_nonneg_right (sub_nonneg.mpr he.le))
  simpa only [sub_add_cancel] using h''.add h

/-- If a DD has aperture witnesses of a given price, it itself inherits
the price. No coherence of the witnesses is needed. -/
theorem aperture_price {d : A} (c : Channel n) (he : 0 < e)
    (h : ∀ s, 0 < s → s < e → ∃ f : Screen → A, Hol f (disc s 0) ∧
        (∀ z ∈ disc s 0, Price p (f z)) ∧ d = dd n e f c) :
    Price p d := by
  refine close_aperture he c.k (fun s hs hs' => ?_)
  obtain ⟨f, hf, hp, rfl⟩ := h s hs hs'
  exact price_dd hf hp hs'

/-- Recover a sample value from DD measurements instead of true jets,
with an extra error proportional to mesh size. -/
theorem aperture_recover {v : A} {z : Screen} (he : 0 < e) (hr : 0 < r) (hz : Price r z)
    (hqe : q ≤ p + e) (hqr : q ≤ p + ((n:ℝ)+1)*r)
    (h : ∀ s, 0 < s → s < e → s < r →
      ∃ f : Screen → A, Hol f (disc s 0) ∧
        (∀ z ∈ disc s 0, Price p (f z)) ∧
        (∀ c : Channel n, Price q (dd n e f c)) ∧ v = f z) :
    Price q v := by
  refine close_aperture (lt_min he hr) (n+1) (fun s hs hs' => ?_)
  rw [Nat.cast_add, Nat.cast_one]
  obtain ⟨hse, hsr⟩ := lt_min_iff.mp hs'
  obtain ⟨f, hf, hp, hd, rfl⟩ := h s hs hse hsr
  have jet_price (c : Channel n) : Price (q - ((n:ℝ)+1)*s) (jet n f c) := by
    have h' := (taylor c hf hp).2 e hse
    have errle : q - ((n:ℝ)+1)*s ≤ p+e-((c.k:ℝ)+1)*s :=
      sub_le_sub hqe (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr c.le) 1) hs.le)
    have hj := ((hd c).mono (sub_le_self _ (mul_nonneg (by positivity) hs.le))).sub
      (h'.mono errle)
    rwa [sub_sub_cancel] at hj
  refine (recover hf hp jet_price hz hsr hr.le).mono (le_min le_rfl ?_)
  rw [mul_sub, ← add_sub_assoc]
  exact sub_le_sub_right hqr _

variable [ArcTheory]

/-- Pole stencil receipt on the aperture, robust to price-`q`
error. The measurement must be a DD of a holomorphic function agreeing
with the column model up to that price. -/
theorem kernel_dd [Fintype ι] {t a : ι → K} {m d : A}
    (ht : ∀ i, ExactPrice 0 (t i)) (ha : ∀ i, Price 0 (a i))
    (hb : Price 0 b) (hm : Price p m) (he : 0 < e)
    (h : ∀ s, 0 < s → s < e →
      ∃ f : Screen → A, Hol f (disc s 0) ∧
        (∀ z ∈ disc s 0, Price q (f z - column t a b z • m)) ∧ d = dd n e f c) :
    Price (min q (p + e)) (d - (moment t a c.k * shape b c) • m) := by
  have col := hol_column (a := a) ht hb
  have model_err : Price q (d - dd n e (column t a b) c • m) := by
    refine aperture_price c he fun s hs hse => ?_
    obtain ⟨f, hf, hp, rfl⟩ := h s hs hse
    exact ⟨_, hf.sub ((col.mono (disc_anti hs.le)).smul (.const m)), hp, by
      rw [dd_sub, dd_smul_const]⟩
  have paid_err := (taylor c col (fun _ => price_column ht ha hb)).2 e he
  rw [jet_column a c ht hb, zero_add, mul_zero, sub_zero] at paid_err
  have err := paid_err.smul hm
  rw [sub_smul, add_comm] at err
  have sum := (model_err.mono (min_le_left ..)).add (err.mono (min_le_right ..))
  rwa [sub_add_sub_cancel] at sum

omit [ArcTheory] in
theorem right_inverse_simple [Fintype ι] {b : Fin (n+1) → Screen}
    {t a : Channel n → ι → K} {J : Matrix (Channel n) (Channel n) K}
    (hb : Spans b) (ht : ∀ d i, ExactPrice 0 (t d i)) (ha : ∀ d i, Price 0 (a d i))
    (hm : ∀ d k, k ≤ n → moment (t d) (a d) k = if k = d.k then 1 else 0)
    (hJ : ∀ c d, J c d = moment (t d) (a d) c.k * shape (b d.slope) c) :
    ∃ J' : Matrix (Channel n) (Channel n) K, (∀ c d, Price 0 (J' c d)) ∧ J * J' = 1 := by
  refine right_inverse hb ht ha hm (.const 1) .id (fun _ _ => .one) ?_
    .one rfl (j := 1) (fun v => by rw [difZ_id, one_smul]) .one ?_
  · intro z hz
    rw [mem_disc, sub_zero] at hz
    exact hz.price
  · intro c d
    simp only [one_mul]
    rw [jet_column (a d) c (ht d), hJ]
    exact hb.price _

end KnotTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo
