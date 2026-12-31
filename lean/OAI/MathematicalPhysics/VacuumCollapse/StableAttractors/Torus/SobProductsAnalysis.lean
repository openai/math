module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub.SobProductsBands
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsConv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Analysis, synthesis, and multiplication of bands

Write `p=2^n`. A **band** localized at `p` here means it has
Hˢ norm ≤ `p^s` times a common bound for `s` in some interval.

* `Stub.analysis` (also `atBand`): analyzing Hˢ data gives bands
  (`a.ana n`) to any accuracy, common bound `p^(-s) * e n` with
  `e` square summable.
* `synthesis`: such estimates just strictly above and below `s`
  imply the sum bounded in Hˢ, even after taking absolute values
  of Fourier coefficients.
* `scaled_pos`: Hˢ bound for a product at scale `p`, `0 ≤ s ≤ k`,
  factors Cᵏ and Hᵏ with derivatives at scale `p`.
* `Stub.solid_mul_band`: analysis – multiplication – synthesis.
  Multiply Hˢ analysis bands by Cᵏ factors bounded by `p^(s-t)`,
  derivatives at scale `p^θ`, `0 ≤ θ ≤ 1`. Can synthesize in
  Hᵗ if `-(1-θ)k < t < k`. This covers ordinary low-high interactions
  (`θ=1`, `t>0`), and also our paradifferential gap (`θ=0.8`,
  scale separation allowing output even at negative order).
* Polynomial losses in inverse cone aperture; also bookkeeping
  (`Tab`, `Bill`) for such losses.

Tools both for universal extension and for paraproducts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

section

open DyadicEnvelope

variable {d : ℕ} {s A : ℝ} {u : D d}

theorem bd_profile (h : SqEnvelope (profile s u) A) : (tor d).Bd s u A :=
  bd_tor_iff.mpr ⟨h.nonneg, h.bound⟩

/-! ## Analysis

Each band is controlled at all levels in an interval
by a square envelope after inserting the natural powers of 2^n. -/

theorem weight_analysis {x p z s t : ℝ} {m : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hz : 0 < z)
    (h₁ : z ≤ x/p) (h₂ : z ≤ p/x) (hz1 : z ≤ 1)
    (hst : |t-s| + 1 ≤ m) :
    x^t * z^m ≤ p^(t-s) * z * x^s := by
  price +logs

theorem Stub.analysis (d m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) ⦃s u A⦄, (tor d).Bd s u A →
      ∃ e, SqEnvelope e (C / a.r ^ m * A) ∧
        ∀ (n : ℕ) (t : ℝ), |t-s| + 1 ≤ m →
          (tor d).Bd t (a.ana n u) (((2:ℝ)^n)^(t-s) * e n) := by
  obtain ⟨B, hB, HB⟩ := anaSym_val_decay d m
  obtain ⟨D, hD, HD⟩ := envelope_near (δ := 1) zero_lt_one
  simp only [Real.rpow_one] at HD
  refine ⟨B*D, mul_pos hB hD, ?_⟩
  intro a s u A hu
  let H := B / a.r ^ m
  have hH : 0 < H := div_pos hB (pow_pos a.pos m)
  obtain ⟨e, he, he'⟩ := ((profile_sq hu).mul_const hD.le).swap
    (fun k n => profile s u k * near n (wt k))
    (fun k => (HD _ (wt_pos k)).const_mul (profile_nonneg ..))
  rw [mul_div_right_comm, mul_assoc, mul_comm D A]
  refine ⟨_, he.const_mul hH.le, ?_⟩
  intro n t hst
  apply bd_profile
  refine (((he' n).const_mul hH.le).const_mul (by positivity)).major
    (profile_nonneg _ _) ?_
  intro k
  have hw := weight_analysis (wt_pos k) (show 0 < (2:ℝ)^n by positivity)
    (near_pos (wt_pos k) n) (min_le_left ..) (min_le_right ..)
    (near_le_one (wt_pos k) n) hst
  unfold profile
  rw [ana, norm_mul]
  calc
    _ ≤ wt k ^ t * ((H * near n (wt k)^m) * ‖u k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (HB a n _) (norm_nonneg _))
        (by positivity)
    _ = H * (wt k ^ t * near n (wt k)^m) * ‖u k‖ := by ac_rfl
    _ ≤ H * ((((2:ℝ)^n)^(t-s)) * near n (wt k) * wt k ^ s) * ‖u k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hH.le) (norm_nonneg _)
    _ = _ := by ac_rfl

/-! ## Synthesis

We retain an absolute profile envelope, useful for
exchanging sums when pairing with other distributions. -/

/-- Bound on absolute synthesis of a series of distributions at level s. -/
def Solid (s : ℝ) (v : ℕ → D d) (A : ℝ) : Prop :=
  ∃ f, SqEnvelope f A ∧ ∀ k, SumBd (fun n => v n k) (wt k ^ (-s) * f k)

variable {v : ℕ → D d}

theorem Solid.summable (h : Solid s v A) (k : Z d) : Summable fun n => v n k :=
  h.elim fun _ hf => (hf.2 k).summable

theorem Solid.bd (h : Solid s v A) :
    (tor d).Bd s (fun k => ∑' n, v n k) A := by
  obtain ⟨_, hf, hf'⟩ := h
  refine bd_profile (hf.major (profile_nonneg _ _) fun k => ?_)
  unfold profile
  refine (mul_le_mul_of_nonneg_left (hf' k).le (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add (wt_pos k), add_neg_cancel, Real.rpow_zero, one_mul]

theorem Solid.pair (h : Solid s v A) (hu : (tor d).Has (-s) u) :
    Torus.pair (fun k => ∑' n, v n k) u = ∑' n, Torus.pair (v n) u := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hu⟩ := hu
  have hs : Summable (fun p : Z d × ℕ => v p.2 p.1 * u (-p.1)) := by
    refine ((hf.sumBd_mul (profile_sq hu.tor_reflect)).bind ?_).summable
    intro k
    rw [Real.norm_of_nonneg (mul_nonneg (hf.ge _) (profile_nonneg ..))]
    unfold profile
    rw [← mul_assoc, mul_comm, mul_comm _ (wt k ^ _)]
    exact (hf' k).scale (norm_nonneg _) fun _ => by rw [norm_mul, mul_comm]
  unfold Torus.pair
  simp_rw [← tsum_mul_right]
  symm
  exact Summable.tsum_comm (f := fun k n => v n k * u (-k)) hs

/-- Cauchy-Schwarz for a square array of weighted profiles `F`,
with localizing gains `g` square summable in the band index. -/
theorem solid_of_rows {e : ℕ → ℝ} {C : ℝ} {F : ℕ → Z d → ℝ} {g : Z d → ℕ → ℝ}
    (he : SqEnvelope e A) (hg : ∀ k, SqEnvelope (g k) C)
    (hF : ∀ n, SqEnvelope (F n) (e n))
    (h : ∀ n k, profile s (v n) k ≤ g k n * F n k) :
    Solid s v (C * A) := by
  obtain ⟨f, hf, col⟩ := he.swap F hF
  refine ⟨_, hf.const_mul (hg 0).nonneg, fun k => ?_⟩
  refine ((hg k).sumBd_mul (col k)).scale (by positivity) fun n => ?_
  rw [Real.norm_of_nonneg (mul_nonneg ((hg k).ge _) ((col k).ge _)),
    Real.rpow_neg (wt_nonneg k), le_inv_mul_iff₀ (Real.rpow_pos_of_pos (wt_pos k) _)]
  exact h n k

private theorem weight_synthesis {x p s a b δ : ℝ}
    (hx : 0 < x) (hp : 0 < p)
    (ha : δ ≤ s - a) (hb : δ ≤ b - s) :
    x ^ s ≤ (min (x/p) (p/x)) ^ δ * (p^(s-a)*x^a + p^(s-b)*x^b) := by
  rw [mul_add]
  rcases le_total x p with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [min_eq_left (((div_le_one hp).mpr h).trans ((one_le_div hx).mpr h))]
    price +logs only [hx, hp, h, ha]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [min_eq_right (((div_le_one hx).mpr h).trans ((one_le_div hp).mpr h))]
    price +logs only [hx, hp, h, hb]

private theorem rescale_profile {B p δ : ℝ} (hp : 0 < p)
    (h : (tor d).Bd s u (p^(-δ) * B)) :
    SqEnvelope (fun k => p^δ * profile s u k) B := by
  have h' := (profile_sq h).const_mul (Real.rpow_nonneg hp.le δ)
  rwa [← mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul] at h'

theorem synthesis (d : ℕ) (s a b : ℝ) (ha : a < s) (hb : s < b) :
    ∃ C > (0 : ℝ), ∀ ⦃e A⦄, SqEnvelope e A → ∀ v : ℕ → D d,
      (∀ n, (tor d).Bd a (v n) (((2:ℝ)^n)^(a-s) * e n)) →
      (∀ n, (tor d).Bd b (v n) (((2:ℝ)^n)^(b-s) * e n)) →
      Solid s v (C * A) := by
  let δ := min (s-a) (b-s)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨D, hD, HD⟩ := envelope_near hδ
  refine ⟨D+D, add_pos hD hD, ?_⟩
  intro e A he v hlo hhi
  let F (n : ℕ) (k : Z d) :=
    ((2:ℝ)^n)^(s-a) * profile a (v n) k + ((2:ℝ)^n)^(s-b) * profile b (v n) k
  rw [add_mul, ← mul_add]
  refine solid_of_rows (F := F) (he.add he) (fun k => HD _ (wt_pos k)) ?_ ?_
  · intro n
    refine (rescale_profile (by positivity) ?_).add (rescale_profile (by positivity) ?_)
    · rw [neg_sub]; exact hlo n
    · rw [neg_sub]; exact hhi n
  intro n k
  have hw := weight_synthesis (wt_pos k) (show 0 < (2:ℝ)^n by positivity)
    (show δ ≤ s-a from min_le_left ..) (show δ ≤ b-s from min_le_right ..)
  unfold F profile near
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul, mul_assoc _ _ ‖v n k‖, mul_assoc _ _ ‖v n k‖]

theorem synthesis_geo (d : ℕ) (s δ : ℝ) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ ⦃e A⦄, SqEnvelope e A → ∀ v : ℕ → D d,
      (∀ n, (tor d).Bd s (v n) (((2:ℝ)^n)^(-δ) * e n)) →
      Solid s v (C * A) := by
  obtain ⟨C, hC, HC⟩ := envelope_near hδ
  refine ⟨C, hC, ?_⟩
  intro e A he v hv
  refine solid_of_rows he (fun _ => HC 1 zero_lt_one)
    (fun n => rescale_profile (by positivity) (hv n)) ?_
  intro n k
  unfold near
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  rw [div_one, one_div, min_eq_left ((inv_le_one_of_one_le₀ hp).trans hp),
    Real.inv_rpow (by positivity), inv_mul_cancel_left₀ (by positivity)]

/-! ## Products adapted to frequency scales -/

/-- C^j bounds through k with frequency rate p. -/
def ScaledC (k : ℕ) (p : ℝ) (f : D d) (A : ℝ) : Prop :=
  ∀ j ≤ k, CBdD j f (p^j * A)

/-- Hʲ bounds through k with frequency rate p. -/
def ScaledH (k : ℕ) (p : ℝ) (u : D d) (B : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ k → (tor d).Bd j u (p^j * B)

variable {k : ℕ} {p B : ℝ} {f : D d}

theorem ScaledC.zero (h : ScaledC k p f A) : CBdD 0 f A := by
  simpa only [pow_zero, one_mul] using h 0 k.zero_le

theorem ScaledH.zero (h : ScaledH k p u B) : (tor d).Bd 0 u B := by
  simpa only [pow_zero, one_mul, Nat.cast_zero] using h 0 k.zero_le

theorem ScaledC.dp (h : ScaledC (k+1) p f A) (i) :
    ScaledC k p (dp i f) (p * A) :=
  fun j hj => by rw [← mul_assoc, ← pow_succ]; exact (h _ (Nat.succ_le_succ hj)).dp i

theorem ScaledH.dp (h : ScaledH (k+1) p u B) (i) :
    ScaledH k p (dp i u) (p * B) := by
  intro j hj
  simpa only [pow_succ, mul_assoc, Nat.cast_succ, add_sub_cancel_right]
    using (h _ (Nat.succ_le_succ hj)).dp i

private theorem scaled_nat (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ⦃p⦄, 1 ≤ p → ∀ ⦃f u A B⦄, ScaledC k p f A → ScaledH k p u B →
      (tor d).Bd k (mulD f u) (p^k * (C * (A*B))) := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro p _ f u A B hf hu
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hf.zero.op_zero.bd hu.zero
  | succ k ih =>
    obtain ⟨C, hC, H⟩ := ih
    refine ⟨(d+1 : ℝ)^1 * (C+C), by positivity, ?_⟩
    intro p hp f u A B hf hu
    have hf' : ScaledC k p f A := fun j hj => hf _ (Nat.le_succ_of_le hj)
    have hu' : ScaledH k p u B := fun j hj => hu _ (Nat.le_succ_of_le hj)
    rw [Nat.cast_add, mul_assoc ((d+1:ℝ)^_), mul_left_comm (p^_)]
    apply bd_of_dps
    rintro (_|⟨i, _|⟨j, w⟩⟩) hw
    · apply (H hp hf' hu').mono
      have hab := mul_nonneg hf.zero.nonneg hu.zero.nonneg
      exact mul_le_mul (pow_le_pow_right₀ hp (Nat.le_succ _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) hab)
        (mul_nonneg hC.le hab) (by positivity)
    · change (tor d).Bd _ (dp i (mulD f u)) _
      rw [dp_mulD i ((hf.dp i).zero.bd_zero.has.compat hu.zero.has (by norm_num))
        (hf.zero.bd_zero.has.compat (hu.dp i).zero.has (by norm_num))]
      apply ((H hp (hf.dp i) hu').add (H hp hf' (hu.dp i))).mono
      rw [pow_succ]
      exact le_of_eq (by ring)
    · simp at hw

theorem scaled_pos (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ⦃p⦄, 1 ≤ p → ∀ ⦃f u A B⦄, ScaledC k p f A → ScaledH k p u B →
      ∀ ⦃s : ℝ⦄, 0 ≤ s → s ≤ k → (tor d).Bd s (mulD f u) (p^s * (C * A * B)) := by
  obtain ⟨C, hC, H⟩ := scaled_nat d k
  refine ⟨1+C, by positivity, ?_⟩
  intro p hp f u A B hf hu s hs hk
  have hp' := zero_lt_one.trans_le hp
  have hl := profile_sq (hf.zero.op_zero.bd hu.zero)
  have hh := profile_sq (H hp hf hu)
  have hm := (hl.const_mul (Real.rpow_nonneg hp'.le s)).add
    (hh.const_mul (show 0 ≤ p^s / p^k by positivity))
  rw [← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_pos hp' k).ne', ← mul_add] at hm
  rw [mul_assoc (1+C), add_mul, one_mul]
  refine bd_profile (hm.major (profile_nonneg _ _) fun i => ?_)
  unfold profile
  simp only [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hw := weight_synthesis (wt_pos i) hp' (sub_nonneg.mpr hs) (sub_nonneg.mpr hk)
  rwa [Real.rpow_zero, one_mul, sub_zero, Real.rpow_sub hp', Real.rpow_natCast] at hw

end

/-! ## Bookkeeping polynomial costs -/

/-- Resource sizes indexed e.g. by number of derivatives. -/
structure Tab where
  val : ℕ → ℝ
  one_le (n) : 1 ≤ val n
  mono : Monotone val

instance : CoeFun Tab (fun _ => ℕ → ℝ) := ⟨Tab.val⟩

theorem Tab.pos (t : Tab) (n : ℕ) : 0 < t n := zero_lt_one.trans_le (t.one_le n)

theorem Tab.pow_le (t : Tab) {m n : ℕ} (h : m ≤ n) : t m ^ m ≤ t n ^ n :=
  (pow_le_pow_left₀ (t.pos m).le (t.mono h) _).trans (pow_le_pow_right₀ (t.one_le n) h)

/-- Positive cost polynomial in the `Tab`: uniformly bounded
by `C * t(N)^N` for `N, C` independent of the `t`. Bills add,
multiply, take powers, `charge` a constant or levy a `fee` reading
one tab entry. -/
structure Bill where
  val : Tab → ℝ
  pos (t) : 0 < val t
  poly : ∃ N C, 0 < C ∧ ∀ t, val t ≤ C * t N ^ N

namespace Bill

instance : CoeFun Bill (fun _ => Tab → ℝ) := ⟨val⟩

theorem nonneg (B : Bill) (t : Tab) : 0 ≤ B t := (B.pos t).le

def charge {C : ℝ} (hC : 0 < C) : Bill where
  val _ := C
  pos _ := hC
  poly := ⟨0, C, hC, fun _ => (by rw [pow_zero, mul_one])⟩

def fee (k : ℕ) : Bill where
  val t := t k
  pos t := t.pos k
  poly := by
    refine ⟨k+1, 1, zero_lt_one, ?_⟩
    intro t
    rw [one_mul]
    exact (t.mono (Nat.le_succ k)).trans (le_self_pow₀ (t.one_le _) (Nat.succ_ne_zero _))

instance : One Bill := ⟨charge zero_lt_one⟩

instance : Add Bill where
  add A B := {
    val t := A t + B t
    pos t := add_pos (A.pos t) (B.pos t)
    poly := by
      obtain ⟨n, C, hC, HC⟩ := A.poly
      obtain ⟨m, D, hD, HD⟩ := B.poly
      refine ⟨max n m, C+D, add_pos hC hD, fun t => ?_⟩
      rw [add_mul]
      apply (add_le_add (HC t) (HD t)).trans
      exact add_le_add (mul_le_mul_of_nonneg_left (t.pow_le (le_max_left ..)) hC.le)
        (mul_le_mul_of_nonneg_left (t.pow_le (le_max_right ..)) hD.le) }

instance : Mul Bill where
  mul A B := {
    val t := A t * B t
    pos t := mul_pos (A.pos t) (B.pos t)
    poly := by
      obtain ⟨n, C, hC, HC⟩ := A.poly
      obtain ⟨m, D, hD, HD⟩ := B.poly
      refine ⟨n+m, C*D, mul_pos hC hD, fun t => ?_⟩
      apply (mul_le_mul (HC t) (HD t) (B.nonneg t) ((A.nonneg t).trans (HC t))).trans
      rw [mul_mul_mul_comm, pow_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hD.le)
      exact mul_le_mul
        (pow_le_pow_left₀ (t.pos n).le (t.mono (Nat.le_add_right ..)) _)
        (pow_le_pow_left₀ (t.pos m).le (t.mono (Nat.le_add_left ..)) _)
        (pow_nonneg (t.pos _).le _) (pow_nonneg (t.pos _).le _) }

instance : Pow Bill ℕ where
  pow A n := {
    val t := (A t)^n
    pos t := pow_pos (A.pos t) n
    poly := by
      induction n with
      | zero => simp only [pow_zero]; exact (1 : Bill).poly
      | succ n ih =>
        let B : Bill := ⟨fun t => A t ^ n, fun t => pow_pos (A.pos t) _, ih⟩
        simp only [pow_succ]
        exact (B * A).poly }

variable (A B : Bill) (n : ℕ) (t : Tab)

@[simp] theorem charge_apply {C : ℝ} (hC : 0 < C) : charge hC t = C := rfl
@[simp] theorem fee_apply : fee n t = t n := rfl
@[simp] theorem one_apply : (1 : Bill) t = 1 := rfl
@[simp] theorem add_apply : (A+B) t = A t + B t := rfl
@[simp] theorem mul_apply : (A*B) t = A t * B t := rfl
@[simp] theorem pow_apply : (A^n) t = A t ^ n := rfl

end Bill
open Bill

/-! ## Product with bands -/

variable {d : ℕ}

/-- Band localization: Hˢ norm of `u` ≤ `w^s * B` for all `|s| ≤ r`. -/
def AtBand (w : ℝ) (u : D d) (B r : ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄, |s| ≤ r → (tor d).Bd s u (w^s * B)

theorem Stub.atBand (d : ℕ) (s r : ℝ) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 → ∀ ⦃u A⦄, (tor d).Bd s u A →
      ∃ e, SqEnvelope e (C t * A) ∧ ∀ n : ℕ,
        AtBand (2^n) (a.ana n u) (((2:ℝ)^n)^(-s) * e n) r := by
  obtain ⟨m, hm⟩ := exists_nat_ge (r + |s| + 1)
  obtain ⟨B, hB, H⟩ := Stub.analysis d m
  refine ⟨charge hB * fee 0 ^ m, ?_⟩
  intro t a ha u A hu
  obtain ⟨e, he, he'⟩ := H a hu
  refine ⟨e, he.mono (mul_le_mul_of_nonneg_right ?_ hu.nonneg), ?_⟩
  · rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr a.pos.le) ha m) hB.le
  intro n v hv
  rw [← mul_assoc, ← Real.rpow_add (by positivity)]
  apply he'
  exact le_trans (add_le_add ((abs_sub ..).trans (add_le_add hv le_rfl)) le_rfl) hm

variable {p B : ℝ} {k : ℕ} {u : D d}

theorem AtBand.toScaledH (h : AtBand p u B k) : ScaledH k p u B := by
  intro j hj
  rw [← Real.rpow_natCast]
  exact h (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj)

theorem ScaledH.raise {q : ℝ} (h : ScaledH k p u B) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ScaledH k q u B :=
  fun j hj => (h j hj).mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hpq _) h.zero.nonneg)

theorem ScaledC.raise {q : ℝ} (h : ScaledC k p u B) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ScaledC k q u B :=
  fun j hj => (h j hj).mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hpq _) h.zero.nonneg)

variable {θ : ℝ}

private theorem dual_low_price {x p : ℝ} {j : ℕ}
    (hx : 1 ≤ x) (h : x ≤ p) (hj : j ≤ k) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ (p ^ θ) ^ j * x ^ ((1-θ)*k - j) := by
  calc
    1 ≤ (x ^ θ) ^ j * x ^ ((1-θ)*k - j) := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hx),
        ← Real.rpow_add (zero_lt_one.trans_le hx)]
      exact Real.one_le_rpow hx (by price only [hj, hθ.2])
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) h hθ.1) _)
      (by positivity)

private theorem dual_split (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hu : (tor d).Bd ((1-θ)*k) u 1) (hp : 1 ≤ p) :
    ∃ l h, u = l + h ∧ ScaledH k (p^θ) l 1 ∧
      (tor d).Bd 0 h (p ^ (-((1-θ)*k))) := by
  have hp' := zero_lt_one.trans_le hp
  refine ⟨fun i => if wt i ≤ p then u i else 0, fun i => if wt i ≤ p then 0 else u i, ?_, ?_, ?_⟩
  · ext i : 1; rw [Pi.add_apply]; split <;> simp
  · intro j hj
    apply hu.tor_shift (by positivity)
    intro i
    split
    next hi =>
      exact le_mul_of_one_le_left (norm_nonneg _) (dual_low_price (one_le_wt i) hi hj hθ)
    · rw [norm_zero]; positivity
  · rw [← mul_one (p^_)]
    apply hu.tor_shift (by positivity)
    intro i
    split
    · rw [norm_zero]; positivity
    next hi =>
      rw [sub_zero]
      apply le_mul_of_one_le_left (norm_nonneg _)
      rw [Real.rpow_neg hp'.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp' _), mul_one]
      exact Real.rpow_le_rpow hp'.le (le_of_not_ge hi)
        (mul_nonneg (sub_nonneg.mpr hθ.2) (by positivity))

/-- Endpoint bounds. The negative endpoint captures the gain
from slower coefficient variation: naturally `-(1-θ)*k`.

Proof: the positive endpoint by `scaled_nat`. For the negative
endpoint, pair against an H^((1-θ)k) test and split the test at p.
Put its high-frequency part in L². The low-frequency part
itself satisfies scaled derivative bounds at p^θ (`dual_split`),
so its product with the coefficient has Hᵏ bound ~ (p^θ)^k by
the same `scaled_nat`; use this against H^(-k) of the band. -/
private theorem both (d k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ ⦃p⦄, 1 ≤ p → ∀ ⦃f u A B⦄, ScaledC k (p^θ) f A →
      AtBand p u B k → ∀ v : ℝ, v = k ∨ v = -((1-θ)*k) →
      (tor d).Bd v (mulD f u) (p^v * (C * A * B)) := by
  obtain ⟨C, hC, H⟩ := scaled_nat d k
  refine ⟨C+1, by positivity, ?_⟩
  intro p hp f u A B hf hu v hv
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hu' := hu (s := -(k:ℝ)) (by rw [abs_neg, abs_of_nonneg (by positivity)])
  replace hu := hu.toScaledH
  obtain rfl | rfl := hv
  · have hf' := hf.raise (by positivity) (Real.rpow_le_rpow_of_exponent_le hp hθ.2 |>.trans
      (Real.rpow_one _).le)
    rw [Real.rpow_natCast, mul_assoc (C+1)]
    apply (H hp hf' hu).mono
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp'.le _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hf.zero.nonneg hu.zero.nonneg)
  -- Negative endpoint.
  replace hu := hu.zero
  apply bd_of_pair
  intro v _ hv
  rw [neg_neg] at hv
  obtain ⟨l, h, rfl, hl, hh⟩ := dual_split hθ hv hp
  have hz := hf.zero.op_zero.bd hu
  have hlo := H (Real.one_le_rpow hp hθ.1) hf hl
  rw [pair_add (hz.has.compat hl.zero.has (by norm_num)) (hz.has.compat hh.has (by norm_num))]
  rw [add_mul, add_mul, one_mul, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [mulD_comm, pair_mulD_cBd hu.has hf.zero (by rw [neg_zero]; exact hl.zero.has) (by norm_num)]
    apply (hu'.tor_pair_le (by rw [neg_neg]; exact hlo)).trans
    have he : p ^ (-((1-θ)*k)) = p ^ (-(k:ℝ)) * (p ^ θ) ^ k := by
      rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_add hp']
      congr 1
      ring
    rw [he, mul_one]
    exact le_of_eq (by ring)
  · rw [mul_comm (p^_)]
    exact hz.tor_pair_le (by rw [neg_zero]; exact hh)

theorem Stub.solid_mul_band (d k : ℕ) (s t θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hlt : -((1-θ)*k) < t) (htk : t < k) :
    ∃ C : Bill, ∀ (x : Tab) (a : Stub d), a.r⁻¹ ≤ x 0 →
      ∀ ⦃f : ℕ → D d⦄ ⦃u A B⦄, 0 ≤ A →
      (∀ n, ScaledC k (((2:ℝ)^n)^θ) (f n) (((2:ℝ)^n)^(s-t) * A)) →
      (tor d).Bd s u B →
      Solid t (fun n => mulD (f n) (a.ana n u)) (C x * A * B) := by
  obtain ⟨P, hP, HP⟩ := both d k hθ
  obtain ⟨Q, HQ⟩ := atBand d s k
  obtain ⟨R, hR, HR⟩ := synthesis d t _ _ hlt htk
  refine ⟨charge hR * (charge hP * Q), ?_⟩
  intro x a ha f u A B hA hf hu
  obtain ⟨e, he, he'⟩ := HQ x a ha hu
  have H (v : ℝ) (hv : v = k ∨ v = -((1-θ)*k)) (n : ℕ) :
      (tor d).Bd v (mulD (f n) (a.ana n u)) (((2:ℝ)^n)^(v-t) * ((P*A)*e n)) := by
    have heq : ((2:ℝ)^n)^(v-t) = ((2:ℝ)^n)^v * ((2:ℝ)^n)^(s-t) * ((2:ℝ)^n)^(-s) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [heq]
    exact (HP (one_le_pow₀ one_le_two) (hf n) (he' n) v hv).mono (le_of_eq (by ring))
  simp only [Bill.mul_apply, charge_apply, mul_assoc]
  rw [mul_left_comm (Q.val x) A, ← mul_assoc P A]
  exact HR (he.const_mul (mul_nonneg hP.le hA)) _ (H _ (.inr rfl)) (H _ (.inl rfl))

/-- Uniformize constants in finitely many bounds. -/
theorem uniform_const {ι : Type*} [Finite ι] {p : ι → ℝ → Prop}
    (h : ∀ i, ∃ C > (0 : ℝ), p i C) :
    ∃ C > (0 : ℝ), ∀ i, ∃ D > (0 : ℝ), D ≤ C ∧ p i D := by
  choose f hf H using h
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    fun i => ⟨_, hf i, (hC (Set.mem_range_self i)).trans (le_max_left ..), H i⟩⟩

theorem uniform_const_le {m : ℕ} {p : ℕ → ℝ → Prop}
    (h : ∀ j ≤ m, ∃ C > (0 : ℝ), p j C) :
    ∃ C > (0 : ℝ), ∀ j ≤ m, ∃ D > (0 : ℝ), D ≤ C ∧ p j D := by
  obtain ⟨C, hC, H⟩ := uniform_const fun j : Fin (m+1) => h j (Nat.le_of_lt_succ j.isLt)
  exact ⟨C, hC, fun j hj => H ⟨j, Nat.lt_succ_of_le hj⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
