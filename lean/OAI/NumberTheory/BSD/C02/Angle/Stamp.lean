module
public import OAI.NumberTheory.BSD.C02.Courier.Forms
public import OAI.NumberTheory.BSD.C02.Angle.Orthogonal
public import OAI.NumberTheory.BSD.C02.Entropy.Target
public import OAI.NumberTheory.BSD.C02.Packet.Input
public import OAI.NumberTheory.BSD.C02.Tent.Flare
public import OAI.NumberTheory.BSD.C02.Time
public import OAI.NumberTheory.BSD.C02.Wall

import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Angle

open RankCircuits Momentum MeasureTheory Filter Topology
open scoped NumberField

/-- Changes of frame for a comparison; `R` sends model axes/sites
to actual ones, `R.symm` sends actual frequencies to model coordinates. -/
abbrev Turn := Plane ≃ₗᵢ[ℝ] Plane

def eps (J : ℝ) := 1 / (8 * J)
def kappa (J : ℝ) := eps J ^ 2 / 2

lemma eps_pos {J : ℝ} (h : 0 < J) : 0 < eps J := by unfold eps; positivity
lemma kappa_pos {J : ℝ} (h : 0 < J) : 0 < kappa J := by
  have := eps_pos h; unfold kappa; positivity

/-- Horizontal separation, in prices before normalization. -/
def D (g : Grid) (s : Scale) (n : ℕ+) (J L lam : ℝ) : ℝ :=
  feed g s n / lam * (J * L)

/-- Reference point. -/
def origin (R : Turn) (J D : ℝ) : Plane := R (wall (-(eps J * D)))

/-- Box site, `k = 1` or `k = kappa J`. -/
def site (R : Turn) (J D k : ℝ) : Plane :=
  origin R J D + R (wall (k * D))

structure Stamp (K : NF) (s : Scale) where
  t : Target K s
  emb : t.F →+* K
  basis : Packet.Basis t.F
  N : Modulus
  order : ℕ+ → ℕ
  xi : ℝ

namespace Stamp
variable {K : NF} {s : Scale} (P : Stamp K s)

structure Good (S : Finset K.Pl) : Prop where
  pos : 0 < P.xi
  tendsto : Tendsto (fun n => (P.order n : ℝ) / n) divF (𝓝 P.t.B.h)
  dvd : ∀ v ∈ S, ∀ᶠ n in divF, (v.1 : ℕ)^P.order n ∣ P.N.val n

/-- Expense main coefficient as J→∞. -/
def fee (C : ℝ) := P.xi * P.t.price C P.N.w

/-- Vertical length before dividing by d. -/
def T (n : ℕ+) (L lam : ℝ) := (n : ℝ) / lam * (L * P.xi)

abbrev Occ (g : Grid) (n : ℕ+) : Type := g.rep n × P.t.X n

abbrev d {g : Grid} {n : ℕ+} (i : P.Occ g n) : ℕ+ := (g n).d i.1.2.1

def lo := P.t.B.band.upper⁻¹

def hi := P.t.B.band.lower⁻¹

def color (v : K.Pl) : FinEmb P.t.F v.1 := v.2.comp P.emb

variable {g : Grid} {n : ℕ+} (i : P.Occ g n)

/-- Test profile at coefficient A. -/
def profile (R : Turn) (A : ℝ) (q : Plane) :=
  A * flare P.lo P.hi n ((R.symm q).fst / P.d i)

/-- Frequency shell. -/
def shellSet (R : Turn) (p : Nat.Primes) :=
  R.symm ⁻¹' shell p (P.lo * P.d i)

/-- Endpoint test and holding. -/
def mark (R : Turn) (J L lam k : ℝ) : Mail :=
  .mark (site R J (D g s n J L lam) k) (P.profile i R (k * P.T n L lam))

def baseline (R : Turn) (J L lam k : ℝ) (p : Nat.Primes) :=
  (P.mark i R J L lam k).billAt (origin R J (D g s n J L lam))
    (P.shellSet i R p)
    (boxWeight p P.t.F.deg (P.N.val n) (P.order n))
    (P.order n)

lemma lo_pos : 0 < P.lo := inv_pos.mpr P.t.B.band.upper_pos

lemma lo_lt_hi : P.lo < P.hi := by
  simpa [lo, hi] using one_div_lt_one_div_of_lt P.t.B.band.lower_pos P.t.B.band.lower_lt_upper

lemma hi_lt : P.hi < 2 * P.lo := by
  let U := P.t.B.band
  have h : U.upper / U.lower < 2 := by
    rw [← U.exp_ell, ← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    exact U.ell_le.trans_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  change U.lower⁻¹ < 2 * U.upper⁻¹
  cash only [h, U.upper_pos, U.lower_pos]

lemma shellSet_shell (R : Turn) (p : Nat.Primes) :
    Shell p (P.shellSet i R p) :=
  (Shell.of_shell (mul_pos P.lo_pos (Nat.cast_pos.mpr (P.d i).pos))).rotate _

lemma profile_zero (R : Turn) (p : Nat.Primes) (A : ℝ)
    {q} (hq : q ∉ P.shellSet i R p) : P.profile i R A q = 0 := by
  rw [profile, flare_eq_zero, mul_zero]
  rintro ⟨lo, hi⟩
  apply hq
  change P.lo * P.d i < |(R.symm q).fst| ∧
    |(R.symm q).fst| < p.val * (P.lo * P.d i)
  have d : (0:ℝ) < P.d i := Nat.cast_pos.mpr (P.d i).pos
  have p : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  constructor <;> cash only [P.lo_pos, P.hi_lt, lo, hi, p, d]

lemma profile_integrable (R : Turn) (A : ℝ) :
    Integrable (P.profile i R A) (Λ Plane) := by
  have h := ((flare_isTent P.lo P.hi n).comp_div
    (Nat.cast_pos.mpr (P.d i).pos)).integrable_fst
  rw [← Plane.lambda_map_orthogonal R.symm] at h
  exact (h.comp_measurable R.symm.continuous.measurable).const_mul _

lemma mark_on (R : Turn) (J L lam k : ℝ) (p : Nat.Primes) :
    (P.mark i R J L lam k).On (P.shellSet i R p) :=
  ⟨fun _ h => (P.profile_zero _ _ _ _ h).le, (P.profile_integrable ..).pos_part⟩

end Stamp
end OAI.NumberTheory.BSD.C02.Angle
