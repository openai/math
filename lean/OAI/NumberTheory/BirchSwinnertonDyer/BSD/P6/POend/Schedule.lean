module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Macro schedule for POend

Use even positive digit parameter m → ∞ along an ultrafilter, dyadic k = 2^m.
Then normalization by log k sends a wire carrying m bits to unit length.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Filter Topology

structure Schedule where
  u : Ultrafilter ℕ
  m : ℕ → ℕ
  pos : ∀ n, 0 < m n
  even : ∀ n, Even (m n)
  large : Tendsto m u atTop

namespace Schedule

instance : Nonempty Schedule :=
  ⟨⟨Ultrafilter.of atTop, fun n => 2 * (n+1), fun _ => by positivity, fun _ => even_two_mul _,
    tendsto_atTop_mono (f := fun x => x) (fun _ => by omega)
      (tendsto_id.mono_left (Ultrafilter.of_le _))⟩⟩

variable (s : Schedule)

def k (n : ℕ) : ℝ := 2 ^ s.m n
def p (q : ℝ) (n : ℕ) : ℝ := s.k n ^ q

lemma m_pos (n : ℕ) : (0:ℝ) < s.m n := Nat.cast_pos.mpr (s.pos n)

lemma m_top : Tendsto (fun n => (s.m n : ℝ)) s.u atTop :=
  tendsto_natCast_atTop_atTop.comp s.large

lemma one_lt_k (n : ℕ) : 1 < s.k n := one_lt_pow₀ (by norm_num) (s.pos n).ne'

lemma k_pos (n : ℕ) : 0 < s.k n := (s.one_lt_k n).trans' zero_lt_one

lemma k_top : Tendsto s.k s.u atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp s.large

lemma p_pos (q n) : 0 < s.p q n := Real.rpow_pos_of_pos (s.k_pos _) _

lemma p_top {q} (hq : 0 < q) : Tendsto (s.p q) s.u atTop :=
  (tendsto_rpow_atTop hq).comp s.k_top

lemma p_mono {x y} (h : x ≤ y) (n) : s.p x n ≤ s.p y n :=
  Real.rpow_le_rpow_of_exponent_le (s.one_lt_k n).le h

lemma p_zero (n) : s.p 0 n = 1 := Real.rpow_zero _

lemma p_one (n) : s.p 1 n = s.k n := Real.rpow_one _

lemma p_add (x y n) : s.p (x + y) n = s.p x n * s.p y n :=
  Real.rpow_add (s.k_pos _) _ _

lemma p_neg (x n) : s.p (-x) n = (s.p x n)⁻¹ :=
  Real.rpow_neg (s.k_pos _).le _

lemma p_nat (x : ℕ) (n) : s.p x n = 2 ^ (x * s.m n) := by
  rw [p, Real.rpow_natCast, k, mul_comm x, pow_mul]

lemma p_int (x : ℤ) (n) : s.p x n = 2 ^ (x * (s.m n : ℤ)) := by
  rw [p, Real.rpow_intCast, k, mul_comm x, zpow_mul, zpow_natCast]

lemma log_k (n) : Real.log (s.k n) = s.m n * Real.log 2 := Real.log_pow ..

lemma log_p (q n) : Real.log (s.p q n) = q * Real.log (s.k n) :=
  Real.log_rpow (s.k_pos _) q

lemma log_k_pos (n) : 0 < Real.log (s.k n) := Real.log_pos (s.one_lt_k _)

lemma log_k_top : Tendsto (fun n => Real.log (s.k n)) s.u atTop :=
  Real.tendsto_log_atTop.comp s.k_top

lemma p_exp (q n) : s.p q n = Real.exp (q * Real.log (s.k n)) := by
  rw [← log_p, Real.exp_log (s.p_pos ..)]

/-! Asymptotic bookkeeping. `Grade q` means O(k^q) along schedule.
`Mist r` means O(k^q · r) for all q, i.e. negligible even after polynomial
losses relative to reference sequence r. We use r=2^d for flag lifts,
r=2^d exp(-C k) for their errors. -/

open Asymptotics

variable {E F G : Type*} [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  {x z : ℕ → E} {y : ℕ → F} {v : ℕ → G} {r : ℕ → ℝ} {q q' : ℝ}

def Grade (q : ℝ) (x : ℕ → E) : Prop :=
  x =O[s.u] s.p q

def Mist (r : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ q : ℝ, x =O[s.u] (fun n => s.p q n * r n)

variable {s}

namespace Grade

lemma big (h : s.Grade q x) : x =O[s.u] s.p q := h

lemma bound (h : s.Grade q x) : ∃ C > 0, ∀ᶠ n in s.u, ‖x n‖ ≤ C * s.p q n := by
  obtain ⟨C,hC,h⟩ := h.big.exists_pos
  refine ⟨C,hC,h.bound.mono fun n hn => ?_⟩
  rwa [Real.norm_of_nonneg (s.p_pos ..).le] at hn

lemma of_le (C : ℝ) (h : ∀ᶠ n in s.u, ‖x n‖ ≤ C * s.p q n) : s.Grade q x :=
  IsBigO.of_bound C (h.mono fun n hn => by rwa [Real.norm_of_nonneg (s.p_pos ..).le])

lemma of_le' (h : ∀ᶠ n in s.u, ‖x n‖ ≤ s.p q n) : s.Grade q x :=
  IsBigO.of_norm_eventuallyLE h

lemma mono (h : s.Grade q x) (hle : q ≤ q') : s.Grade q' x :=
  h.big.trans <| IsBigO.of_norm_le fun n =>
    (Real.norm_of_nonneg (s.p_pos ..).le).trans_le (s.p_mono hle n)

lemma eq (h : s.Grade q x) (e : q = q') : s.Grade q' x := e ▸ h

lemma congr (h : s.Grade q x) (he : x =ᶠ[s.u] z) : s.Grade q z :=
  h.big.congr' he .rfl

lemma const (a : E) : s.Grade 0 (fun _ => a) :=
  of_le ‖a‖ (Eventually.of_forall fun _ => by rw [p_zero, mul_one])

lemma refl (s : Schedule) (q : ℝ) : s.Grade q (s.p q) := isBigO_refl _ _

lemma pull (h : s.Grade q x) (he : y =O[s.u] x) : s.Grade q y :=
  he.trans h.big

lemma norm (h : s.Grade q x) : s.Grade q (fun n => ‖x n‖) :=
  isBigO_norm_left.mpr h

lemma add (h : s.Grade q x) (h' : s.Grade q z) :
    s.Grade q (fun n => x n + z n) := h.big.add h'

lemma sub (h : s.Grade q x) (h' : s.Grade q z) :
    s.Grade q (fun n => x n - z n) := h.big.sub h'

lemma zero : s.Grade q (fun _ => (0:E)) := isBigO_zero _ _

lemma pair (h : s.Grade q x) (h' : s.Grade q' y)
    (he : v =O[s.u] (fun n => ‖x n‖ * ‖y n‖)) :
    s.Grade (q + q') v :=
  (he.trans (h.norm.big.mul h'.norm.big)).congr_right fun _ => (s.p_add ..).symm

lemma pair_le (h : s.Grade q x) (h' : s.Grade q' y)
    (he : ∀ᶠ n in s.u, ‖v n‖ ≤ ‖x n‖ * ‖y n‖) :
    s.Grade (q + q') v :=
  h.pair h' (IsBigO.of_norm_eventuallyLE he)

lemma mul {R : Type*} [SeminormedRing R] {x y : ℕ → R}
    (h : s.Grade q x) (h' : s.Grade q' y) :
    s.Grade (q + q') (fun n => x n * y n) :=
  h.pair_le h' (Eventually.of_forall fun _ => norm_mul_le ..)

lemma smul {R : Type*} [NormedRing R] [Module R F] [IsBoundedSMul R F]
    {x : ℕ → R} (h : s.Grade q x) (h' : s.Grade q' y) :
    s.Grade (q + q') (fun n => x n • y n) :=
  h.pair_le h' (Eventually.of_forall fun _ => norm_smul_le ..)

lemma bounded (h : s.Grade 0 x) : ∃ C, ∀ᶠ n in s.u, ‖x n‖ ≤ C := by
  obtain ⟨C,-,h⟩ := h.bound
  exact ⟨C, by simpa only [p_zero,mul_one] using h⟩

end Grade

namespace Mist

lemma congr (h : s.Mist r x) (he : x =ᶠ[s.u] z) : s.Mist r z :=
  fun q => (h q).congr' he .rfl

lemma pull (h : s.Mist r x) (he : y =O[s.u] x) : s.Mist r y :=
  fun q => he.trans (h q)

lemma norm (h : s.Mist r x) : s.Mist r (fun n => ‖x n‖) :=
  fun q => isBigO_norm_left.mpr (h q)

lemma zero : s.Mist r (fun _ => (0:E)) := fun _ => isBigO_zero _ _

lemma add (h : s.Mist r x) (h' : s.Mist r z) :
    s.Mist r (fun n => x n + z n) := fun q => (h q).add (h' q)

lemma sub (h : s.Mist r x) (h' : s.Mist r z) :
    s.Mist r (fun n => x n - z n) := fun q => (h q).sub (h' q)

lemma pair (h : s.Mist r x) (h' : s.Grade q y)
    (he : v =O[s.u] (fun n => ‖x n‖ * ‖y n‖)) : s.Mist r v := by
  intro a
  apply (he.trans ((h.norm (a-q)).mul h'.norm.big)).congr_right
  intro n
  rw [mul_right_comm, ← p_add, sub_add_cancel]

lemma pair_le (h : s.Mist r x) (h' : s.Grade q y)
    (he : ∀ᶠ n in s.u, ‖v n‖ ≤ ‖x n‖ * ‖y n‖) :
    s.Mist r v :=
  h.pair h' (IsBigO.of_norm_eventuallyLE he)

lemma smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    {y : ℕ → R} (h : s.Mist r x) (h' : s.Grade q y) :
    s.Mist r (fun n => y n • x n) :=
  h.pair_le h' (Eventually.of_forall fun _ => (norm_smul_le ..).trans_eq (mul_comm ..))

lemma big (h : s.Mist r x) : x =O[s.u] r :=
  (h 0).congr_right fun n => by rw [p_zero,one_mul]

end Mist

end Schedule

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
