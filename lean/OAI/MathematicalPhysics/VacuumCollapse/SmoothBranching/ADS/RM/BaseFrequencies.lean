module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin

/-!
# Spectral convention on a long cylinder

For the estimates of ADS chapters X,Y we run much of the
argument on a time circle. Its radius `Period.rad` is arbitrary ≥ 1;
frequency indices are independent of it. This file defines the basic frequency
notation and Sobolev weights.

* `CField I` — spacetime distribution data with `I → ℂ` components.
* `SField I` — corresponding spatial data (on the round three-sphere).
* `tau` — temporal frequency with sign for i∂t.
* `lam` — spectral magnitude (Japanese-bracketed).
* `full`, `temp`, `spat`, `slice` — weights of any real order.

Also introduced here: basic separation by time-frequency fibers,
the periodicity predicate `Per`, modes, and the `barOp` reality involution
(just the explicit array operation for now).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro
open scoped Real

/-- Time-circle parameter. -/
class Period where
  rad : ℝ
  valid : 1 ≤ rad

namespace Period

variable [Period]

def len : ℝ := 2 * π * rad

theorem rad_pos : 0 < rad := lt_of_lt_of_le zero_lt_one valid

theorem len_pos : 0 < len := mul_pos (mul_pos zero_lt_two Real.pi_pos) rad_pos

end Period

/-- Cylinder frequency index. -/
abbrev CIdx := ℤ × S3.Freq

/-- Cylinder Fourier coefficients with `I` components. -/
abbrev CField (I : Type) := Arr (CIdx × I)

/-- Spatial Fourier coefficients. -/
abbrev SField (I : Type) := Arr (S3.Freq × I)

/-! ## Frequency magnitudes -/

/-- Frequency for i∂t. Thus the time wave has exponent `-i * tau k * t`. -/
def tau [Period] (k : ℤ) : ℝ := -(k : ℝ) / Period.rad

section
variable [Period]

@[simp] theorem tau_zero : tau 0 = 0 := by simp [tau]

theorem tau_add (k l : ℤ) : tau (k+l) = tau k + tau l := by
  simp only [tau, Int.cast_add, neg_add_rev, add_div]
  exact add_comm ..

@[simp] theorem tau_neg (k : ℤ) : tau (-k) = -tau k := by simp [tau, neg_div]

theorem tau_sub (k l : ℤ) : tau (k-l) = tau k - tau l := by
  rw [sub_eq_add_neg, tau_add, tau_neg, sub_eq_add_neg]
end

/-- Spatial spectral magnitude. -/
def slam (l : S3.Freq) : ℝ := (S3.deg l : ℝ) + 1

theorem one_le_slam (l : S3.Freq) : 1 ≤ slam l :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem slam_pos (l : S3.Freq) : 0 < slam l := zero_lt_one.trans_le (one_le_slam l)

def lamAt (t : ℝ) (l : S3.Freq) : ℝ := Real.sqrt (t ^ 2 + slam l ^ 2)

theorem lamAt_sq (t : ℝ) (l : S3.Freq) : lamAt t l ^ 2 = t ^ 2 + slam l ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp] theorem lamAt_zero (l : S3.Freq) : lamAt 0 l = slam l := by
  rw [lamAt, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact Real.sqrt_sq (slam_pos l).le

theorem slam_le_lamAt (t : ℝ) (l : S3.Freq) : slam l ≤ lamAt t l :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem lamAt_pos (t : ℝ) (l : S3.Freq) : 0 < lamAt t l :=
  (slam_pos l).trans_le (slam_le_lamAt ..)

theorem one_le_lamAt (t : ℝ) (l : S3.Freq) : 1 ≤ lamAt t l :=
  (one_le_slam l).trans (slam_le_lamAt ..)

/-- One-dimensional Japanese bracket. -/
def br (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

theorem br_sq (t : ℝ) : br t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

@[simp] theorem br_zero : br 0 = 1 := by simp [br]
@[simp] theorem br_neg (t : ℝ) : br (-t) = br t := by rw [br, neg_sq]; rfl

theorem one_le_br (t : ℝ) : 1 ≤ br t :=
  Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem br_pos (t : ℝ) : 0 < br t := zero_lt_one.trans_le (one_le_br t)

theorem abs_le_br (t : ℝ) : |t| ≤ br t := Real.le_sqrt_of_sq_le (by
  rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)

theorem br_le_lamAt (t : ℝ) (l : S3.Freq) : br t ≤ lamAt t l := by
  unfold lamAt
  apply Real.le_sqrt_of_sq_le
  rw [br_sq, add_comm]
  exact add_le_add_right (one_le_pow₀ (one_le_slam l)) _

section
variable [Period]

def tlam (k : ℤ) : ℝ := br (tau k)

theorem one_le_tlam (k : ℤ) : 1 ≤ tlam k := one_le_br _
theorem tlam_pos (k : ℤ) : 0 < tlam k := br_pos _

theorem tlam_sq (k : ℤ) : tlam k ^ 2 = 1 + tau k ^ 2 := br_sq _

theorem abs_tau_le (k : ℤ) : |tau k| ≤ tlam k := abs_le_br _

def lam (k : CIdx) : ℝ := lamAt (tau k.1) k.2

theorem lam_sq (k : CIdx) : lam k ^ 2 = tau k.1 ^ 2 + slam k.2 ^ 2 :=
  lamAt_sq ..

theorem slam_le_lam (k : CIdx) : slam k.2 ≤ lam k := slam_le_lamAt ..
theorem tlam_le_lam (k : CIdx) : tlam k.1 ≤ lam k := br_le_lamAt ..

theorem lam_pos (k : CIdx) : 0 < lam k := lamAt_pos ..
theorem one_le_lam (k : CIdx) : 1 ≤ lam k := one_le_lamAt ..
end

/-! ## Sobolev weights -/

variable {I J : Type} {s t : ℝ}

/-- Family of power weights parametrized by Sobolev order. -/
@[ext]
structure SobWt (I : Type) where
  freq : I → ℝ
  one_le_freq (i) : 1 ≤ freq i

namespace SobWt

variable (w : SobWt I)

theorem freq_pos (i) : 0 < w.freq i := zero_lt_one.trans_le (w.one_le_freq i)

def weight (s : ℝ) : Wt I :=
  ⟨fun i => w.freq i ^ s, fun i => Real.rpow_pos_of_pos (w.freq_pos i) _⟩

instance : CoeFun (SobWt I) (fun _ => ℝ → Wt I) := ⟨weight⟩

theorem apply (s : ℝ) (i : I) : w s i = w.freq i ^ s := rfl

@[simp] theorem zero : w 0 = 1 := Wt.ext' fun _ => Real.rpow_zero _

theorem one (i : I) : w 1 i = w.freq i := Real.rpow_one _

theorem add (s t : ℝ) : w (s+t) = w s * w t :=
  Wt.ext' fun i => Real.rpow_add (w.freq_pos i) ..

theorem neg (s : ℝ) : w (-s) = (w s)⁻¹ :=
  Wt.ext' fun i => Real.rpow_neg (w.freq_pos i).le _

theorem sub (s t : ℝ) : w (s-t) = w s / w t :=
  Wt.ext' fun i => Real.rpow_sub (w.freq_pos i) ..

theorem mul (s t : ℝ) : w (s*t) = (w s).rpow t :=
  Wt.ext' fun i => Real.rpow_mul (w.freq_pos i).le ..

@[simp] theorem inv (s : ℝ) : (w s)⁻¹ = w (-s) := (w.neg s).symm

theorem mono (h : s ≤ t) : w s ≤ w t :=
  fun i => Real.rpow_le_rpow_of_exponent_le (w.one_le_freq i) h

theorem one_le (h : 0 ≤ s) : 1 ≤ w s := w.zero ▸ w.mono h
theorem le_one (h : s ≤ 0) : w s ≤ 1 := w.zero ▸ w.mono h

theorem cmp {z : SobWt I} (hz : ∀ i, w.freq i ≤ z.freq i) (h : 0 ≤ s) : w s ≤ z s :=
  fun i => Real.rpow_le_rpow (w.freq_pos i).le (hz i) h

def pull (f : J → I) : SobWt J :=
  ⟨fun j => w.freq (f j), fun j => w.one_le_freq (f j)⟩

theorem pull_eq (f : J → I) (s : ℝ) : w.pull f s = (w s).pull f := rfl

def fiber : SobWt (I × J) := w.pull Prod.fst

theorem fiber_eq (s : ℝ) : w.fiber s = ((w s).fiber : Wt (I × J)) := rfl

end SobWt

def sFreq : SobWt S3.Freq := ⟨slam, one_le_slam⟩
def sliceFreq (t : ℝ) : SobWt S3.Freq := ⟨lamAt t, one_le_lamAt t⟩

/-- Spatial Sobolev weight. -/
def spat : SobWt (S3.Freq × I) := sFreq.fiber

/-- Spatial weight at fixed temporal frequency. -/
def slice (t : ℝ) : SobWt (S3.Freq × I) := (sliceFreq t).fiber

theorem spat_apply (s : ℝ) (p : S3.Freq × I) : spat s p = slam p.1 ^ s := rfl
theorem slice_apply (t s : ℝ) (p : S3.Freq × I) : slice t s p = lamAt t p.1 ^ s := rfl

@[simp] theorem slice_zero : slice 0 = (spat : SobWt (S3.Freq × I)) :=
  SobWt.ext (funext fun _ => lamAt_zero _)

theorem spat_le_slice (t : ℝ) (h : 0 ≤ s) : spat s ≤ (slice t s : Wt (S3.Freq × I)) :=
  spat.cmp (fun _ => slam_le_lamAt ..) h

def tFreq [Period] : SobWt ℤ := ⟨tlam, one_le_tlam⟩

def fullFreq [Period] : SobWt CIdx := ⟨lam, one_le_lam⟩
def tempFreq [Period] : SobWt CIdx := tFreq.pull Prod.fst
def spatFreq : SobWt CIdx := sFreq.pull Prod.snd

section
variable [Period]

/-- Full (isotropic) Sobolev weight on the cylinder. -/
def full : SobWt (CIdx × I) := fullFreq.fiber

/-- Temporal Sobolev weight on the cylinder. -/
def temp : SobWt (CIdx × I) := tempFreq.fiber

theorem full_apply (s : ℝ) (p : CIdx × I) : full s p = lam p.1 ^ s := rfl
theorem temp_apply (s : ℝ) (p : CIdx × I) : temp s p = tlam p.1.1 ^ s := rfl

theorem temp_le_full (h : 0 ≤ s) : temp s ≤ (full s : Wt (CIdx × I)) :=
  temp.cmp (fun _ => tlam_le_lam _) h
end

/-- Spatial Sobolev weight on the cylinder. -/
def cspat : SobWt (CIdx × I) := spatFreq.fiber

theorem cspat_apply (s : ℝ) (p : CIdx × I) : cspat s p = slam p.1.2 ^ s := rfl

theorem cspat_le_full [Period] (h : 0 ≤ s) : cspat s ≤ (full s : Wt (CIdx × I)) :=
  cspat.cmp (fun _ => slam_le_lam _) h

/-! ## Passing to fibers at fixed temporal frequencies -/

/-- Take k-th temporal frequency. -/
def fiber (k : ℤ) : CField I →ₗ[ℂ] SField I :=
  reindexOp fun p => ((k, p.1), p.2)

/-- Include at the k-th temporal frequency. -/
def inject (k : ℤ) : SField I →ₗ[ℂ] CField I where
  toFun u p := if p.1.1 = k then u (p.1.2, p.2) else 0
  map_add' u v := funext fun _ => by simp [ite_add_ite]
  map_smul' a u := funext fun _ => by simp [mul_ite]

theorem fiber_ext {u v : CField I} (h : ∀ k, fiber k u = fiber k v) : u = v :=
  funext fun p => congrFun (h p.1.1) (p.1.2, p.2)

theorem fiber_apply (k : ℤ) (u : CField I) (p) : fiber k u p = u ((k, p.1), p.2) := rfl

theorem inject_apply (k : ℤ) (v : SField I) (p) :
    inject k v p = if p.1.1 = k then v (p.1.2, p.2) else 0 := rfl

@[simp] theorem fiber_inject (k : ℤ) (v : SField I) : fiber k (inject k v) = v :=
  funext fun _ => ite_eq_left rfl

theorem fiber_inject_ne {k l : ℤ} (h : k ≠ l) (v : SField I) :
    fiber k (inject l v) = 0 := funext fun _ => ite_eq_right h

def fiberWt (w : ℤ → Wt (S3.Freq × I)) : Wt (CIdx × I) :=
  ⟨fun p => w p.1.1 (p.1.2, p.2), fun _ => Wt.pos ..⟩

def wfiber (k : ℤ) (w : Wt (CIdx × I)) : Wt (S3.Freq × I) :=
  w.pull fun p => ((k, p.1), p.2)

@[simp] theorem wfiber_fiberWt (k : ℤ) (w : ℤ → Wt (S3.Freq × I)) :
    wfiber k (fiberWt w) = w k := rfl

@[simp] theorem fiberWt_wfiber (w : Wt (CIdx × I)) :
    fiberWt (fun k => wfiber k w) = w := rfl

@[simp] theorem wfiber_full [Period] (k : ℤ) (s : ℝ) :
    wfiber k (full s) = (slice (tau k) s : Wt (S3.Freq × I)) := rfl

@[simp] theorem wfiber_cspat (k : ℤ) (s : ℝ) :
    wfiber k (cspat s) = (spat s : Wt (S3.Freq × I)) := rfl

/-! ## Elementary spatial symmetries

In these definitions the signs and index permutations are the explicit action
on harmonics in the `S3.psi` convention.
-/

def sbarIdx (l : S3.Freq) : S3.Freq :=
  ⟨l.1, l.2.1.rev, l.2.2.rev⟩

def smirrorIdx (l : S3.Freq) : S3.Freq :=
  ⟨l.1, l.2.2.rev, l.2.1.rev⟩

def sbarSign (l : S3.Freq) : ℂ := (-1) ^ (l.2.1.val + l.2.2.val)
def smirrorSign (l : S3.Freq) : ℂ := (-1) ^ S3.deg l * sbarSign l

open scoped ComplexConjugate

def sbarOp : SField I →ₗ⋆[ℂ] SField I where
  toFun u p := sbarSign p.1 * conj (u (sbarIdx p.1, p.2))
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' a _ := funext fun _ => by simp [mul_left_comm]

def barOp : CField I →ₗ⋆[ℂ] CField I where
  toFun u p := sbarSign p.1.2 * conj (u ((-p.1.1, sbarIdx p.1.2), p.2))
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' a _ := funext fun _ => by simp [mul_left_comm]

theorem sbarOp_apply (u : SField I) (p) :
    sbarOp u p = sbarSign p.1 * conj (u (sbarIdx p.1, p.2)) := rfl

theorem barOp_apply (u : CField I) (p) :
    barOp u p = sbarSign p.1.2 * conj (u ((-p.1.1, sbarIdx p.1.2), p.2)) := rfl

@[simp] theorem fiber_barOp (k : ℤ) (u : CField I) :
    fiber k (barOp u) = sbarOp (fiber (-k) u) := rfl

attribute [irreducible] sbarOp barOp

@[simp] theorem deg_sbarIdx (l : S3.Freq) : S3.deg (sbarIdx l) = S3.deg l := rfl
@[simp] theorem deg_smirrorIdx (l : S3.Freq) : S3.deg (smirrorIdx l) = S3.deg l := rfl

@[simp] theorem sbarIdx_sbarIdx (l : S3.Freq) : sbarIdx (sbarIdx l) = l := by
  simp [sbarIdx]

@[simp] theorem smirrorIdx_smirrorIdx (l : S3.Freq) : smirrorIdx (smirrorIdx l) = l := by
  simp [smirrorIdx]

theorem sbarIdx_smirrorIdx (l : S3.Freq) :
    sbarIdx (smirrorIdx l) = smirrorIdx (sbarIdx l) := rfl

private theorem parity {n m : ℕ} (h : n % 2 = m % 2) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
  rw [← Nat.mod_add_div n 2, ← Nat.mod_add_div m 2,
    pow_add, pow_add, pow_mul, pow_mul, h, neg_one_sq, one_pow, one_pow]

@[simp] theorem sbarSign_sbarIdx (l : S3.Freq) : sbarSign (sbarIdx l) = sbarSign l := by
  apply parity
  simp only [sbarIdx, Fin.val_rev]
  omega

@[simp] theorem sbarSign_smirrorIdx (l : S3.Freq) :
    sbarSign (smirrorIdx l) = sbarSign l := by
  apply parity
  simp only [smirrorIdx, Fin.val_rev]
  omega

@[simp] theorem smirrorSign_sbarIdx (l : S3.Freq) :
    smirrorSign (sbarIdx l) = smirrorSign l := by simp [smirrorSign]

@[simp] theorem smirrorSign_smirrorIdx (l : S3.Freq) :
    smirrorSign (smirrorIdx l) = smirrorSign l := by simp [smirrorSign]

@[simp] theorem conj_sbarSign (l : S3.Freq) : conj (sbarSign l) = sbarSign l := by
  simp [sbarSign]

@[simp] theorem conj_smirrorSign (l : S3.Freq) :
    conj (smirrorSign l) = smirrorSign l := by simp [smirrorSign]

@[simp] theorem norm_sbarSign (l : S3.Freq) : ‖sbarSign l‖ = 1 := by simp [sbarSign]
@[simp] theorem norm_smirrorSign (l : S3.Freq) : ‖smirrorSign l‖ = 1 := by simp [smirrorSign]

theorem minusOne_pow_sqr (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

@[simp] theorem sbarSign_mul_self (l : S3.Freq) : sbarSign l * sbarSign l = 1 := minusOne_pow_sqr _

@[simp] theorem smirrorSign_mul_self (l : S3.Freq) : smirrorSign l * smirrorSign l = 1 := by
  rw [smirrorSign, mul_mul_mul_comm, minusOne_pow_sqr, sbarSign_mul_self, one_mul]

@[simp] theorem sbarOp_sbarOp (u : SField I) : sbarOp (sbarOp u) = u :=
  funext fun ⟨_, _⟩ => by simp [sbarOp_apply, ← mul_assoc]

@[simp] theorem barOp_barOp (u : CField I) : barOp (barOp u) = u :=
  fiber_ext fun _ => by simp

/-! ## Time frequencies -/

variable [Period]

/-- Periodicity of cylinder data. -/
def Per {E : Type*} (f : ESU → E) : Prop :=
  ∀ p, f (ESU.shift Period.len p) = f p

namespace Per

variable {E F G : Type*} {f : ESU → E}

theorem map (hf : Per f) (g : E → F) : Per (fun p => g (f p)) :=
  fun p => congrArg _ (hf p)

theorem map₂ (hf : Per f) {g : ESU → F} (hg : Per g) (a : E → F → G) :
    Per (fun p => a (f p) (g p)) :=
  fun p => congr (congrArg _ (hf p)) (hg p)

theorem const (a : E) : Per (fun _ => a) := fun _ => rfl

theorem zero [Zero E] : Per (0 : ESU → E) := const _

theorem add [Add E] (hf : Per f) {g : ESU → E} (hg : Per g) : Per (f + g) :=
  hf.map₂ hg (· + ·)

theorem neg [Neg E] (hf : Per f) : Per (-f) := hf.map Neg.neg

theorem sub [Sub E] (hf : Per f) {g : ESU → E} (hg : Per g) : Per (f - g) :=
  hf.map₂ hg (· - ·)

theorem const_smul [SMul F E] (hf : Per f) (c : F) : Per (c • f) :=
  hf.map (c • ·)

theorem periodic (hf : Per f) (q : S3) :
    Function.Periodic (fun t : ℝ => f (t,q)) Period.len := fun t => hf (t,q)

theorem zshift (hf : Per f) (n : ℤ) (p : ESU) :
    f (ESU.shift (n • Period.len) p) = f p :=
  (hf.periodic p.2).zsmul n p.1

end Per

/-- Temporal character (unnormalized). -/
def tchar (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (tau k) * t)

/-- Normalized temporal mode. -/
def tmode (k : ℤ) (t : ℝ) : ℂ :=
  tchar k t / (Real.sqrt Period.len : ℝ)

/-- Normalized spacetime mode. -/
def cmode (k : CIdx) (p : ESU) : ℂ :=
  tmode k.1 p.1 * S3.psi k.2 p.2

theorem tchar_add (k : ℤ) (s t : ℝ) :
    tchar k (s+t) = tchar k s * tchar k t := by
  unfold tchar
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem tchar_freq_add (k l : ℤ) (t : ℝ) :
    tchar (k+l) t = tchar k t * tchar l t := by
  unfold tchar
  rw [tau_add, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

@[simp] theorem tchar_zero (k : ℤ) : tchar k 0 = 1 := by simp [tchar]

@[simp] theorem tchar_freq_zero (t : ℝ) : tchar 0 t = 1 := by simp [tchar]

@[simp] theorem norm_tchar (k : ℤ) (t : ℝ) : ‖tchar k t‖ = 1 := by
  simp [tchar, Complex.norm_exp]

@[simp] theorem conj_tchar (k : ℤ) (t : ℝ) : conj (tchar k t) = tchar (-k) t := by
  simp [tchar, ← Complex.exp_conj]

theorem tchar_neg (k : ℤ) (t : ℝ) : tchar k (-t) = tchar (-k) t := by simp [tchar]

@[simp] theorem tchar_len (k : ℤ) : tchar k Period.len = 1 := by
  rw [tchar, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  have hr : (Period.rad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Period.rad_pos.ne'
  unfold Period.len tau
  push_cast
  field_simp

theorem periodic_tchar (k : ℤ) : Function.Periodic (tchar k) Period.len :=
  fun _ => by rw [tchar_add, tchar_len, mul_one]

@[simp] theorem conj_tmode (k : ℤ) (t : ℝ) : conj (tmode k t) = tmode (-k) t := by
  simp [tmode]

theorem tmode_add (k : ℤ) (s t : ℝ) : tmode k (s+t) = tmode k s * tchar k t := by
  simp only [tmode, tchar_add, div_mul_eq_mul_div]

theorem periodic_tmode (k : ℤ) : Function.Periodic (tmode k) Period.len :=
  fun _ => by rw [tmode_add, tchar_len, mul_one]

theorem cmode_shift (k : CIdx) (s : ℝ) (p : ESU) :
    cmode k (ESU.shift s p) = cmode k p * tchar k.1 s := by
  simp only [cmode, ESU.shift, tmode_add]
  exact mul_right_comm ..

theorem cmode_per (k : CIdx) : Per (cmode k) :=
  fun _ => by rw [cmode_shift, tchar_len, mul_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
