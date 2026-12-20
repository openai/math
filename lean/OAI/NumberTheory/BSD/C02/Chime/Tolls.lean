module

public import OAI.NumberTheory.BSD.C02.Chime.Core
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bell

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter
open MeasureTheory Momentum
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev place (site : E → Site) (u : ℕ+ → E) (b : ℕ+ → ℝ) : ℕ+ → Shot :=
  fun t => ⟨site (u t),b t⟩

abbrev curve (u : ℕ+ → E) (b : ℕ+ → ℝ) : ℕ+ → E → ℝ :=
  fun t q => ⟪u t,q⟫ + b t


inductive Bare (s : Bell p A) (site : E → Site) :
    (ℕ+ → A) → (ℕ+ → E → ℝ) → Prop
  | leaf {y u b} (h : s.Absorbs (taps p y (fun t => site (u t)) b)) :
    Bare s site y (curve u b)
  | add {y z f g} (h : Bare s site y f) (i : Bare s site z g) :
    Bare s site (fun t => y t + z t) (fun t q => min (f t q) (g t q))
  | max {y f g} (h : Bare s site y f) (i : Bare s site y g) :
    Bare s site y (fun t q => max (f t q) (g t q))
  | mono {y f g} (h : Bare s site y f) (i : ∀ᶠ t in divF, ∀ q, g t q ≤ f t q) :
    Bare s site y g

/-- A majorant for the profile difference, wrt ν at each temperature. -/
def Cover [FiniteDimensional ℝ E] [MeasurableSpace E]
    (H f g : ℕ+ → E → ℝ) : Prop :=
  ∀ᶠ t in divF, Integrable (H t) (ν E t) ∧
    ∀ᵐ q ∂ν E t, max (f t q - g t q) 0 ≤ H t q


class Charges : Prop where
  taps_le {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : Bell p A} {r : E → Site} (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {y g} (h : Bare s r y g) {H u b} (hc : Cover H (curve u b) g) :
    s * taps p y (fun t => r (u t)) b ≤ s * cashes (fun t => ∫ q, H t q ∂ν E t)
  masks_le {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : Bell p A} {r : E → Site} (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {y g} (h : Bare s r y g) {H u b d a}
    (hab : ∀ᶠ t in divF, a t < b t)
    (hc : Cover H (fun t q => min (curve u b t q) (curve d a t q)) g) :
    s * masks p y (place r u b) (place r d a) ≤ s * cashes (fun t => ∫ q, H t q ∂ν E t)
  stock_masks {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
    (y : ℕ+ → A) {u d : ℕ+ → Shot} (h : ∀ᶠ t in divF, (d t).depth < (u t).depth ∨ d t = u t) :
    (masks p y u d).Stock
  decode_bit (p : Nat.Primes) {α : Type} [Finite α] (f : α → Bool)
    {u d : Shot} (h : d.depth < u.depth) (k : d.depth ≤ 0) :
    record p f d.site ≤ mask p (fun i => if f i then 1 else 0) u d *
      cash (rho d.site u.site * Real.log ((u.depth - 2*d.depth)/(u.depth-d.depth)))


lemma taps_mono (y : ℕ+ → A) (x) {a b}
    (h : ∀ᶠ t in divF, a t ≤ b t) :
    taps p y x a ≤ taps p y x b :=
  le_of_device (h.mono fun _ k _ =>
    Device.tap_weaken _ _ (div_le_div_of_nonneg_right k (by positivity)) _)

lemma tap_mono (y : A) (x) {a b} (h : a ≤ b) :
    tap p y x a ≤ tap p y x b :=
  taps_mono _ _ (Eventually.of_forall fun _ => h)

lemma taps_add (y z : ℕ+ → A) (x b) :
    taps p (fun t => y t + z t) x b ≤ taps p y x b * taps p z x b :=
  le_of_device (Eventually.of_forall fun _ _ => Device.tap_add ..)

lemma taps_neg (y : ℕ+ → A) (x b) :
    taps p (fun t => - y t) x b = taps p y x b :=
  eq_of_device (Eventually.of_forall fun _ _ => Device.tap_neg ..)

lemma tap_neg (y : A) (x b) : tap p (-y) x b = tap p y x b := taps_neg ..

lemma taps_mul (y z : ℕ+ → A) (x a b) :
    taps p (fun t => y t * z t) x (fun t => a t + b t) ≤ taps p y x a * taps p z x b :=
  le_of_device (Eventually.of_forall fun _ _ =>
    (Device.tap_weaken _ _ (add_div ..).le _).trans (Device.tap_mul ..))

lemma tap_mul (y z : A) (x a b) :
    tap p (y * z) x (a+b) ≤ tap p y x a * tap p z x b :=
  taps_mul _ _ _ _ _


lemma taps_algebraMap (z : ℕ+ → Cp p) (x b) (h : ∀ᶠ t in divF, ‖z t‖ ≤ Real.exp (-b t)) :
    taps p (fun t => algebraMap (Cp p) A (z t)) x b = 1 := by
  apply le_antisymm _ (stock_taps ..).pos
  apply le_of_device
  filter_upwards [h] with t k P
  refine Device.here_le_mul (Device.here_tap ..) (Device.here_pure ..)
    (fun _ => ()) (fun n => (z t)^n) ?_ ?_
  · intro n
    simp [Algebra.smul_def]
  · intro n hn
    change b t / t * n + Real.log (P.v ((z t)^n)) ≤ 0
    rw [P.log_v]
    have L : Real.log ‖(z t)^n‖ ≤ n * (-b t) := by
      rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr hn),Real.exp_nat_mul,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) k _
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right L (by positivity))).trans
      (le_of_eq (by ring))

lemma taps_zero (x b) : taps p (fun _ => (0 : A)) x b = 1 := by
  simpa using taps_algebraMap (p:=p) (A:=A) (fun _ => 0) x b
    (Eventually.of_forall fun _ => by simp [Real.exp_nonneg])

lemma tap_zero (x b) : tap p (0 : A) x b = 1 := taps_zero ..

lemma tap_add (y z : A) (x b) :
    tap p (y+z) x b ≤ tap p y x b * tap p z x b :=
  taps_add _ _ _ _


lemma tap_pow_recover (y : A) (x a b) {k : ℕ} (hk : 0 < k) :
    tap p y x a ≤ tap p (y^k) x (k*a) * tap p y x b := by
  let e (t : ℕ+) : ℝ := |a/t-b/t| * k
  have he : (cashes e : Bell p A) = 1 := by
    rw [← cash_zero]
    exact cashes_eq_cash (by
      simpa using ((tendsto_const_nhds (x:=a)).div_atTop tendsto_real |>.sub
        ((tendsto_const_nhds (x:=b)).div_atTop tendsto_real)).abs.mul_const (k:ℝ))
  rw [← mul_one (tap p (y^k) _ _ * _), ← he,tap,tap,tap,taps,taps,taps,mul_mk,mk_mul_cashes]
  exact le_of_device (Eventually.of_forall fun t _ => (Device.tap_pow_recover _ x _ (b/t) y hk).trans
    (((Device.tap_weaken _ _ (by ring_nf; exact le_rfl) _).prod_left _).bonus _))

lemma Bare.neg {s : Bell p A} {r : E → Site} {y f} (h : Bare s r y f) :
    Bare s r (fun t => -y t) f := by
  induction h with
  | leaf h => exact .leaf (by rwa [taps_neg])
  | add _ _ i j => simp_rw [neg_add]; exact i.add j
  | max _ _ i j => exact i.max j
  | mono _ h i => exact i.mono h


lemma Bare.send {B : Type} [CommRing B] [Algebra (Cp p) B]
    {s : Bell p A} {r : E → Site} {y f} (h : Bare s r y f) (φ : A →ₐ[Cp p] B) :
    Bare (send φ s) r (fun t => φ (y t)) f := by
  induction h with
  | leaf h =>
    exact .leaf (by simpa [Bell.send,sends_taps] using h.send φ)
  | add _ _ i j => simp_rw [map_add]; exact i.add j
  | max _ _ i j => exact i.max j
  | mono _ h i => exact i.mono h

lemma Bare.mul_right {s : Bell p A} {r : E → Site} {y f} (h : Bare s r y f) (b) :
    Bare (s*b) r y f := by
  induction h with
  | leaf h => exact .leaf (h.mul_right _)
  | add _ _ i j => exact i.add j
  | max _ _ i j => exact i.max j
  | mono _ h i => exact i.mono h


lemma binds_splits (y : ℕ+ → A) (u d k) :
    binds p y u d (splits p y u d * k) = binds p y u d k := by
  rw [binds_eq,binds_eq,← mul_assoc,(stock_splits ..).idem]

lemma binds_split (y : ℕ+ → A) (u d) (b : Bell p A) :
    binds p y u d (send Polynomial.CAlgHom b * splits p y u d) = b * masks p y u d := by
  rw [binds_mul,masks]
  congr 1
  exact (congrArg _ (mul_one _).symm).trans (binds_splits ..)

lemma binds_lift (y : ℕ+ → A) (u d) (b : Bell p A) :
    binds p y u d (send Polynomial.CAlgHom b) = b * masks p y u d := by
  rw [← mul_one (send _ b),binds_mul,masks]

variable [Charges]

lemma stock_mask (y : A) {u d : Shot} (h : d.depth < u.depth ∨ d = u) :
    (mask p y u d).Stock :=
  Charges.stock_masks _ (Eventually.of_forall fun _ => h)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {s : Bell p A} {r : E → Site} {y : ℕ+ → A} {g : ℕ+ → E → ℝ}


lemma Bare.absorb_taps (h : Bare s r y g) (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {u b} (hc : ∀ᶠ t in divF, ∀ᵐ q ∂ν E t, curve u b t q ≤ g t q) :
    s.Absorbs (taps p y (fun t => r (u t)) b) := by
  refine (Charges.taps_le hr h (H := fun _ _ => 0) ?_).trans ?_
  · filter_upwards [hc] with t k
    exact ⟨integrable_zero ..,k.mono fun _ l => max_le (sub_nonpos.mpr l) le_rfl⟩
  · simp only [integral_zero]
    rw [show (cashes (fun _ => 0) : Bell p A) = 1 from cash_zero,mul_one]

lemma Bare.absorb_masks (h : Bare s r y g) (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {u b d a} (hab : ∀ᶠ t in divF, a t < b t)
    (hc : ∀ᶠ t in divF, ∀ᵐ q ∂ν E t, min (curve u b t q) (curve d a t q) ≤ g t q) :
    s.Absorbs (masks p y (place r u b) (place r d a)) := by
  refine (Charges.masks_le hr h (H := fun _ _ => 0) hab ?_).trans ?_
  · filter_upwards [hc] with t k
    exact ⟨integrable_zero ..,k.mono fun _ l => max_le (sub_nonpos.mpr l) le_rfl⟩
  · simp only [integral_zero]
    rw [show (cashes (fun _ => 0) : Bell p A) = 1 from cash_zero,mul_one]

end OAI.NumberTheory.BSD.C02.Bell
