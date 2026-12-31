module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Kiln.HarmonicExtensionForCapProfiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Pattern
public import OAI.Analysis.AsymptoticField.FlatAt
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.CapPlate

/-! # The positive cap shape

Here we assemble the profile in stream form and prove positivity,
growth and order. We select and fix the tuning amplitude.
We then put together the velocity field and check its consistency with the profile.
Finally we verify the realization, assuming a stencil of total fluxes.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap.Kiln
open Analysis.AsymptoticField Set

section
open Mix
open scoped FastCol

variable [Scale] {q : Chart} {f g : Profile} {M r : ℕ} {z : 𝓡}

/-- Unit ball of directions. -/
abbrev directions := {v : Chart | ‖v‖ ≤ 1}

theorem axial_add (h : RegularAt f q) (h' : RegularAt g q) :
    axial (fun p => f p + g p) q = axial f q + axial g q := by
  unfold axial da
  rw [((h.cdat _).add (h'.cdat _)).2]
  ring

theorem axial_mul (f : Profile) (c : 𝓡) :
    axial (fun p => c * f p) = fun q => c * axial f q := by
  funext q
  unfold axial da
  rw [show dirDerivWithin univ (1, 0)
    (fun p => c * f p) q = c * da f q from dirDerivWithin_smul_post ..]
  unfold da; ring

theorem weight_axial (h : Weight .core M f) : Weight .core M (axial f) :=
  h.add ((Weight.fst.mul (h.der .a)).mono (show M ≤ 2 + (M - 2) from by omega))

/-! ## Transverse compensation

The steady term alone may fall short away from the axis.
We estimate the cost, to be paid by the rotary contribution.
-/

def clip (q : Chart) := min (size q) 1

theorem clip_nn (q : Chart) : 0 ≤ clip q :=
  le_min (size_nonneg _) zero_le_one

private theorem size_of_one (hq : q ∈ face) (hl : 1 ≤ size q) :
    size q = |q.2| := by
  rcases max_choice (csqrt q.1) |q.2| with e | e
  · have l := one_le_pow₀ (hl.trans e.le) (n := 2)
    rw [sq_csqrt hq.2] at l
    exact ((lt_one_strip hq.1).not_ge l).elim
  · exact e

private theorem absorb (r : ℕ) {x a C : 𝓡} (ha : 0 ≤ a) (hc : 0 ≤ C) :
    (C * x ^ (2 * r)) * a ≤ x ^ (2 * (r + 1)) + C ^ (r + 1) * a ^ (r + 1) := by
  rw [pow_mul, pow_mul, ← mul_pow, mul_right_comm]
  rcases le_total (C * a) (x ^ 2) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [pow_succ' _ r]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [pow_succ' _ r]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) h _) (mul_nonneg hc ha)

private theorem clip_axis (r : ℕ) (hq : q ∈ face) (hz : ‖q.2‖ ≤ 1) :
    3 * clip q ^ (2 * (r + 1)) ≤ deep r (0, q.2) + 3 * q.1 ^ (r + 1) := by
  rw [deep_axis r hz]
  have h : 3 * (min |q.2| 1) ^ (2 * (r + 1)) ≤ axis r q.2 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (axis_lower ..)
  by_cases e : size q = |q.2|
  · rw [clip, e]
    exact h.trans (le_add_of_nonneg_right (by have := hq.2; positivity))
  have l : size q < 1 := lt_of_not_ge (fun hl => e (size_of_one hq hl))
  have v : size q = csqrt q.1 := (max_choice ..).resolve_right e
  rw [clip, min_eq_left l.le, v, pow_mul, sq_csqrt hq.2]
  exact le_add_of_nonneg_left (le_trans (by positivity) h)

private theorem compensate (r : ℕ) :
    ∃ L : 𝓡, 1 ≤ L ∧ L ≼ₐ 1 ∧ ∀ q ∈ face, ‖q.2‖ ≤ 1 →
      clip q ^ (2 * (r + 1)) ≤ min (deep r q) (axial (deep r) q) + L * q.1 ^ (r + 1) := by
  have hd := (deep_weight r).der .a
  rw [show 2 * (r + 1) - Axis.a.wt = 2 * r by simp [Nat.mul_add, Axis.wt]] at hd
  obtain ⟨A, n, a, b⟩ := hd.bound
  obtain ⟨B, m, a', b'⟩ := deep_da r
  let D := (A + B) ^ (r + 1)
  have dn : 0 ≤ D := pow_nonneg (add_nonneg n m) _
  have dc : D ≼ₐ 1 := Arch.pow_unit (Arch.add a a') _
  have three : (3 : 𝓡) ≼ₐ 1 := by simpa using Arch.natCast 3
  refine ⟨3 + D + D, by linarith only [dn], Arch.add (Arch.add three dc) dc, fun q hq hz => ?_⟩
  -- Cost of moving from the axis and cost of the axial correction
  -- are both bounded using one transverse derivative.
  let loss := clip q ^ (2 * (r + 1)) + D * q.1 ^ (r + 1)
  have err (p) (hp : p ∈ face) (e : p.2 = q.2) (s : size p ≤ size q) :
      - da (deep r) p * q.1 ≤ loss := by
    refine le_trans (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ?_) hq.2)
      (absorb r hq.2 (add_nonneg n m))
    rcases le_total (size q) 1 with l | l
    · rw [clip, min_eq_left l]
      refine (b p ⟨hp, s.trans l⟩).trans ?_
      exact mul_le_mul (le_add_of_nonneg_right m) (pow_le_pow_left₀ (size_nonneg p) s _)
        (pow_nonneg (size_nonneg p) _) (add_nonneg n m)
    · rw [clip, min_eq_right l, one_pow, mul_one]
      exact (b' p hp (by rwa [e])).trans (le_add_of_nonneg_left n)
  have v := clip_axis r hq hz
  obtain ⟨p, hp, e, s, u⟩ := from_axis (reg_deep r) hq
  have c := err p hp e s
  have d := err q hq rfl le_rfl
  have dn' : 0 ≤ loss :=
    add_nonneg (pow_nonneg (clip_nn q) _) (mul_nonneg dn (pow_nonneg hq.2 _))
  unfold loss at dn' c d
  rw [← sub_le_iff_le_add, axial]
  refine le_min ?_ ?_
  · linear_combination v - u + c + dn'
  · linear_combination v - u + c + d

/-! ## Positive profiles -/

/-- Speed scale: growing profile with an order-`M` factor near zero. -/
def gauge (M : ℕ) (z : 𝓡) :=
  min ‖z‖ 1 ^ M * scale z

def pace (M : ℕ) (z : 𝓡) := ‖base‖ * gauge M z

theorem pace_mono (M : ℕ) : MonotoneOn (pace M) (Ici 0) := by
  intro y hy z hz l
  have := norm_mono hy l
  have h := scale_mono (show |y| ≤ |z| by rwa [abs_of_nonneg hy, abs_of_nonneg hz])
  have : 0 ≤ scale y := zero_le_one.trans (scale_one y)
  unfold pace gauge
  gcongr

theorem gauge_small (M : ℕ) (hz : ‖z‖ ≤ 1) : gauge M z = ‖z‖ ^ M := by
  rw [gauge, min_eq_left hz, scale_small hz, mul_one]

theorem gauge_far (M : ℕ) (hq : q ∈ face) (l : 1 ≤ size q) :
    gauge M (size q) = scale q.2 := by
  have t : 1 ≤ ‖size q‖ := by simpa using norm_mono zero_le_one l
  rw [gauge, min_eq_right t, one_pow, one_mul, size_of_one hq l]
  exact le_antisymm (scale_mono (abs_abs _).le) (scale_mono (abs_abs _).ge)

theorem roof_mul : ‖base‖ * ‖roof‖ = ‖outer‖ := by
  rw [roof, ← norm_mul, mul_div_cancel₀ _ base_pos.ne']

theorem pace_bound (M : ℕ) (z : 𝓡) : pace M z ≤ ‖outer‖ := by
  rw [pace, gauge, ← roof_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (scale_le z)) (norm_nonneg _)
  exact mul_le_of_le_one_left (zero_le_one.trans (scale_one _))
    (pow_le_one₀ (by positivity) (min_le_right ..))

private theorem lead2 (r : ℕ) (z : 𝓡) : ‖2 * lead r z‖ = scale z := by
  simp [lead_norm]

def Error (r : ℕ) (f : Profile) (q : Chart) :=
  JetBound directions (fun p => f p - 2 * lead r q.2) q (slack q.2)

theorem Error.jet (h : Error r f q) :
    JetBound directions f q (scale q.2) := by
  refine ((JetBound.add h (JetBound.const (2 * lead r q.2))).mono ?_).congr ?_
  · rw [lead2]
    exact max_le (slack_le _) le_rfl
  · exact Filter.Eventually.of_forall fun p => (sub_add_cancel ..).symm

theorem Error.axial_val (h : Error r f q) (hq : q ∈ page) :
    ‖axial f q - 2 * lead r q.2‖ ≤ slack q.2 := by
  rw [axial, add_sub_right_comm]
  have h0 := JetBound.norm h
  refine um_add h0 (um_mul_left (norm_strip hq.1) ?_)
  have d := (JetBound.cd h (by simp [directions, Prod.norm_def] : ((1, 0) : Chart) ∈ directions)).norm
  rwa [((h.jet.reg.cdat _).sub (HasRegularDerivAlongAt.const _)).2, sub_zero] at d

private theorem success (hq : q ∈ face) (hw : Weight .core M f)
    (h : ‖f q - 2 * lead r q.2‖ ≤ slack q.2)
    (hl : ‖q.2‖ ≤ 1 → clip q ^ M ≤ f q) :
    clip q ^ M ≤ f q ∧ ‖f q‖ = gauge M (size q) := by
  rcases le_or_gt (size q) 1 with hs | hs
  · have low := hl (core_center ⟨hq, hs⟩).2
    refine ⟨low, ?_⟩
    have u : ‖size q‖ ≤ 1 := by simpa using norm_mono (size_nonneg q) hs
    rw [gauge_small _ u, ← norm_pow]
    rw [clip, min_eq_left hs] at low
    exact le_antisymm (Arch.norm_le (hw.growth ⟨hq, hs⟩))
      (norm_mono (pow_nonneg (size_nonneg _) _) low)
  rw [gauge_far _ hq hs.le]
  rw [clip, min_eq_right hs.le, one_pow] at hl ⊢
  rcases le_or_gt ‖q.2‖ 1 with z | z
  · refine ⟨hl z, le_antisymm (um_pass (h.trans (slack_le _)) (lead2 ..).le) ?_⟩
    simpa [scale_small z] using norm_mono zero_le_one (hl z)
  · have l := h.trans_lt (slack_strict z)
    have e := um_eq (lead2 ..) l
    have dn : 0 ≤ 2 * lead r q.2 := mul_nonneg zero_le_two (lead_nn ..)
    rw [← lead2 r] at l
    have nn : 0 ≤ f q := by simpa using (col_lt dn (um_symm_lt l)).le
    exact ⟨(col_lt nn (by rw [e, norm_one]; exact (one_slack _).trans_lt (slack_strict z))).le, e⟩

theorem positive (hw : Weight .core M f)
    (h : ∀ q ∈ page, ‖f q - 2 * lead r q.2‖ ≤ slack q.2)
    (hl : ∀ q ∈ face, ‖q.2‖ ≤ 1 → clip q ^ M ≤ f q) :
    Positive M (pace M) (scaled f) := by
  constructor <;> intro q hq <;> rw [scaled] <;>
    obtain ⟨p, n⟩ := success hq hw (h q (face_page hq)) (hl q hq)
  · exact mul_nonneg base_pos.le ((pow_nonneg (clip_nn _) _).trans p)
  · rw [norm_mul, n, pace]
  · exact Arch.mul (Arch.refl _) (Arch.of_le (pow_nonneg (clip_nn _) _) p)

theorem far (M : ℕ) (hq : q ∈ face) (l : 1 ≤ size q)
    (h : JetBound directions f q (scale q.2)) (i j : ℕ) :
    ‖(da^[i] (dz^[j] (scaled f))) q‖ ≤ pace M (size q) := by
  rw [mixed, pace, gauge_far M hq l]
  exact ((JetBound.const base).mul h).bound _ (by
    intro w hw
    rcases List.mem_append.mp hw with e | e <;>
      rw [(List.mem_replicate.mp e).2] <;> simp [directions, Prod.norm_def])

/-! ### Tuned profile -/

def surge (r : ℕ) (k : 𝓡) := Rotor.F (r + 1) (tapered (r + 1) k)
def whirl (r : ℕ) (k : 𝓡) := Rotor.spin (r + 1) (tapered (r + 1) k)

/-- Effective F before scaling. -/
def combined (r : ℕ) (k a : 𝓡) (q : Chart) :=
  deep r q + a ^ 2 * surge r k q

def twirl (r : ℕ) (k a : 𝓡) (q : Chart) :=
  a ^ 2 * whirl r k q

structure Tune (r : ℕ) (k a : 𝓡) : Prop where
  k_lim : k ≼ₐ 1
  k_norm : ‖k‖ = 1
  amp : a ≼ₐ 1
  high : ∀ q ∈ face, ‖q.2‖ ≤ 1 →
    clip q ^ (2 * (r + 1)) ≤ combined r k a q ∧
    clip q ^ (2 * (r + 1)) ≤ axial (combined r k a) q

variable {k a : 𝓡}

theorem surge_reg (r : ℕ) (k : 𝓡) : RegularOn (surge r k) page :=
  (Rotor.regular _ (reg_tapered _ _)).1

theorem combined_axial (r : ℕ) (k a : 𝓡) (hq : q ∈ page) :
    axial (combined r k a) q = axial (deep r) q + a ^ 2 * axial (surge r k) q := by
  have ns := op_page.mem_nhds hq
  have hd := (reg_deep r).regAt ns
  have h := (surge_reg r k).regAt ns
  unfold combined
  rw [axial_add hd ((RegularAt.const _).mul h), axial_mul]

theorem tune (r : ℕ) (hk : k ≼ₐ 1) (pk : 1 ≤ k) : ∃ a, Tune r k a := by
  have nk : ‖k‖ = 1 := by simpa using le_antisymm (Arch.norm_le hk) (norm_mono zero_le_one pk)
  obtain ⟨L, p, lim, low⟩ := compensate r
  let a := L * guard k
  refine ⟨a, hk, nk, Arch.mul_unit lim (guard_limited hk), fun q hq h => ?_⟩
  have hq' : q ∈ center := ⟨face_page hq, h⟩
  have u := low q hq h
  have v : L * q.1 ^ (r + 1) ≤
      a ^ 2 * min (surge r k q) (axial (surge r k) q) := by
    unfold a
    rw [mul_pow, mul_assoc]
    exact mul_le_mul (le_self_pow₀ p (by decide))
      (Rotor.lower hk pk (tapered_center _ nk) hq' hq.2) (pow_nonneg hq.2 _) (sq_nonneg _)
  rw [combined_axial _ _ _ hq'.1, combined]
  exact ⟨u.trans (add_le_add (min_le_left ..) (v.trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)))),
    u.trans (add_le_add (min_le_right ..) (v.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _))))⟩

namespace Tune

theorem unit (h : Tune r k a) : ‖a‖ ≤ 1 := by simpa using Arch.norm_le h.amp

theorem weights (h : Tune r k a) :
    Weight .core (2 * (r + 1)) (combined r k a) ∧ Weight .core (2 * (r + 1) - 2) (twirl r k a) := by
  obtain ⟨u, v⟩ := Rotor.weight_profiles h.k_lim (reg_tapered _ _) (tapered_center (r + 1) h.k_norm)
  have w := Weight.const (S := .core) (Arch.pow_unit h.amp 2)
  exact ⟨(deep_weight r).add (w.mul₀ u), w.mul₀ v⟩

theorem jets (h : Tune r k a) (hq : q ∈ page) :
    Error r (combined r k a) q ∧ JetBound directions (twirl r k a) q 1 := by
  obtain ⟨u, v⟩ := Rotor.jet_profiles (r + 1) hq (jet_tapered _ h.k_norm hq)
  have w : ‖a ^ 2‖ * 1 ≤ 1 := by
    rw [mul_one, norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.unit
  refine ⟨?_, ((JetBound.const _).mul v).mono w⟩
  refine (((deep_freeze r hq).add ((JetBound.const _).mul u)).mono
    (max_le le_rfl (w.trans (one_slack _)))).congr ?_
  exact Filter.Eventually.of_forall fun p => add_sub_right_comm ..

/-- Averaged shape for the tuned cap. -/
def shape (h : Tune r k a) : Shape (2 * (r + 1)) where
  F := scaled (combined r k a)
  spin := scaled (twirl r k a)
  reg_F := (RegularOn.const _).mul h.weights.1.reg
  reg_spin := (RegularOn.const _).mul h.weights.2.reg
  speed := pace (2 * (r + 1))
  speed_mono := pace_mono _
  speed_small _ _ hz := by rw [pace, gauge_small _ hz]
  speed_bound _ _ := pace_bound _ _
  positive := positive (r := r) h.weights.1
    (fun _ hq => (JetBound.norm (h.jets hq).1 :))
    (fun _ hq z => (h.high _ hq z).1)
  axial := by
    unfold scaled
    rw [axial_mul]
    exact positive (weight_axial h.weights.1)
      (fun _ hq => (h.jets hq).1.axial_val hq) (fun _ hq z => (h.high _ hq z).2)
  core := h.weights.1.order
  core_euler := h.weights.1.order_euler
  core_spin := h.weights.2.order
  far _ hq l := far _ hq l (h.jets (face_page hq)).1.jet
  far_spin _ hq l := far _ hq l ((h.jets (face_page hq)).2.mono (scale_one _))

end Tune
end

/-! ## Crown from the positive profile

Including high-order vanishing in Cartesian variables.
-/

section
open Filter Topology Bore
open scoped FastCol

variable [Scale] {x : AsymptoticVector3} {k a : 𝓡} {r : ℕ}

abbrev unitDir := {v : AsymptoticVector3 | ‖v‖ ≤ 1}

private theorem rz_zero : rz 0 = (0 : Chart) := by simp [rz, area]

private theorem coord_flat (i) : FlatAt 1 (fun x : AsymptoticVector3 => x i) 0 :=
  FlatAt.one (RegularAt.id.apply i) rfl

/-- Weighted order in the chart gives ordinary order in the bore. -/
private theorem cart_flat {n} {f : Profile} (h : Weight .core n f) :
    FlatAt n (fun x => f (rz x)) 0 := by
  have nb := op_bore.mem_nhds zero_in_bore
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    refine ⟨(h.at_page (rz_page zero_in_bore)).comp (reg_rz.regAt nb), fun ds l => ?_⟩
    induction ds using List.reverseRecOn with
    | nil =>
      rw [cds_nil, rz_zero]
      exact h.meets.zero l
    | append_singleton ds v =>
      rw [List.length_append, List.length_singleton] at l
      have e : dirDerivWithin univ v (fun x => f (rz x)) =ᶠ[𝓝 0]
          fun x => dArea x v * da f (rz x) + v 2 * dz f (rz x) := by
        filter_upwards [nb] with x hx
        exact (rz_chain f (h.at_page (rz_page hx)) v).eqn
      rw [cds_append, cds_singleton, cds_congr_nhds e]
      have ha : FlatAt 1 (fun x => dArea x v) 0 := .one (by unfold dArea; fun_prop) (by simp [dArea])
      have a' := ha.mul (ih (n - 2) (by omega) (h.der .a))
      have z' := (ih (n - 1) (by omega) (h.der .z)).left_mul (.const (v 2))
      exact ((a'.mono (by omega)).add z').van ds (by omega)

/-- A rotary factor, algebraically. -/
private theorem flat_potential (n : ℕ) {f : AsymptoticVector3 → 𝓒} (h : RegularAt f 0) :
    FlatAt n (fun x => Rotor.w x ^ n * f x) 0 := by
  induction n generalizing f with
  | zero => simpa using FlatAt.zero h
  | succ n ih =>
    rw [Nat.add_comm n]
    refine (((coord_flat 0).smul (ih h)).add
      ((coord_flat 1).smul (ih ((RegularAt.const cI).mul h)))).congr ?_
    filter_upwards with x
    rw [Algebra.smul_def, Algebra.smul_def, pow_add, pow_one]
    unfold Rotor.w
    ring

/-! ### Meridional velocity -/

def rise (r : ℕ) (x : AsymptoticVector3) :=
  (-2⁻¹ : 𝓡) * dz (deep r) (rz x)

def pour (r : ℕ) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![rise r x * x 0, rise r x * x 1, axial (deep r) (rz x)]

theorem pour_eq (r : ℕ) (x : AsymptoticVector3) : pour r x = vel (deep r) (fun _ => 0) x := by
  simp [pour, vel, polarVec, rise, div_eq_mul_inv, mul_comm]

theorem pour_reg (r : ℕ) : RegularOn (pour r) bore := by
  have hu := deep_weight r
  have hr : RegularOn (rise r) bore := (RegularOn.const _).mul
    ((hu.der .z).reg.comp reg_rz (fun _ => rz_page))
  refine RegularOn.pi fun i => ?_
  fin_cases i
  · exact hr.mul (RegularOn.id.apply 0)
  · exact hr.mul (RegularOn.id.apply 1)
  · exact (weight_axial hu).reg.comp reg_rz (fun _ => rz_page)

theorem pour_jet (r : ℕ) (hx : x ∈ bore) :
    JetBound unitDir (pour r) x ‖roof‖ := by
  have hd := (Error.jet (deep_freeze r (rz_page hx))).mono (scale_le _)
  have u := jetMap_rz hx
  have hr : JetBound unitDir (rise r) x ‖roof‖ :=
    ((JetBound.const _).mul ((hd.cd (by simp [directions, Prod.norm_def])).comp u)).mono (by simp)
  refine JetBound.pi (norm_nonneg _) fun i => ?_
  fin_cases i
  · exact (hr.mul (jet_coord (i := 0) hx (by decide))).mono (by simp)
  · exact (hr.mul (jet_coord (i := 1) hx (by decide))).mono (by simp)
  · have : (1, 0) ∈ directions := by simp [directions, Prod.norm_def]
    exact ((hd.comp u).add ((jet_area hx).mul ((hd.cd this).comp u))).mono (by simp)

theorem pour_flat (r : ℕ) : FlatAt (2 * (r + 1)) (pour r) 0 := by
  have h : FlatAt (2 * (r + 1) - 1) (rise r) 0 :=
    (cart_flat ((deep_weight r).der .z)).left_mul (.const _)
  refine .pi fun i => ?_
  fin_cases i
  · exact (h.mul (coord_flat 0)).mono (by omega)
  · exact (h.mul (coord_flat 1)).mono (by omega)
  · exact cart_flat (weight_axial (deep_weight r))

theorem pour_exterior (r : ℕ) (hx : x ∈ bore) (l : ‖W‖ < ‖x 2‖) :
    base • pour r x = (2 * outer) • asymptoticUnitVec 2 := by
  have z : ‖W‖ < ‖(rz x).2‖ := l
  have e : deep r =ᶠ[𝓝 (rz x)] (fun _ => 2 * roof) := by
    filter_upwards [op_page.mem_nhds (rz_page hx),
      (isOpen_lt continuous_const continuous_snd.norm).mem_nhds z] with q hq h
    exact deep_exterior r hq h
  have t (v : Chart) : dirDerivWithin univ v (deep r) (rz x) = 0 :=
    (cds_congr_nhds e [v]).trans (HasRegularDerivAlongAt.const _).2
  have v : base * (2 * roof) = 2 * outer := by
    rw [mul_left_comm, roof, mul_div_cancel₀ _ base_pos.ne']
  funext i
  fin_cases i <;>
    simp [pour, axial, da, rise, dz, t, e.eq_of_nhds, asymptoticUnitVec, v]

/-! ### Rotary velocity -/

def wheel (r : ℕ) (k : 𝓡) : AsymptoticVector3 → CV :=
  Rotor.velocity (r + 1) (tapered (r + 1) k)

theorem wheel_reg (r : ℕ) (k : 𝓡) : RegularOn (wheel r k) bore :=
  Rotor.reg_velocity _ (reg_tapered _ _)

theorem wheel_jet (r : ℕ) (hk : ‖k‖ = 1) (hx : x ∈ bore) :
    JetBound unitDir (wheel r k) x 1 :=
  Rotor.jet_velocity _ hx (jet_tapered _ hk (rz_page hx))

theorem wheel_exterior (r : ℕ) (k : 𝓡) (hx : x ∈ bore) (l : ‖W‖ < ‖x 2‖) :
    wheel r k x = 0 := by
  have e : Rotor.potential (r + 1) (tapered (r + 1) k) =ᶠ[𝓝 x] (fun _ => 0) := by
    have hc : Continuous (fun y : AsymptoticVector3 => y 2) := continuous_apply _
    filter_upwards [op_bore.mem_nhds hx,
      (isOpen_lt continuous_const hc.norm).mem_nhds l]
      with y hy h
    rw [Rotor.potential, tapered_exterior _ _ (rz_page hy) h, mul_zero]
  funext i
  exact (cds_congr_nhds e [asymptoticUnitVec i]).trans (HasRegularDerivAlongAt.const 0).2

theorem wheel_flat (r : ℕ) (k : 𝓡) : FlatAt (r + 1) (wheel r k) 0 := by
  have h := (reg_tapered (r + 1) k).comp reg_rz (fun _ => rz_page)
  have p := flat_potential (r + 1 + 1) (h.regAt (op_bore.mem_nhds zero_in_bore))
  exact .pi fun i => p.lower (asymptoticUnitVec i)

/-! ### Crown -/

def rotaryScale (a : 𝓡) := cpowN (0.9 * Ex.g) * a

theorem rotary_sq (a : 𝓡) :
    ν⁻¹ * rotaryScale a ^ 2 = base * a ^ 2 := by
  rw [rotaryScale, mul_pow, ← mul_assoc]
  congr 1
  rw [sq, ← cpowN_add, ← cpowN_neg, ← cpowN_add]
  unfold base
  congr 1
  ring

theorem drift_mul {v : AsymptoticVector3 → CV} (b : 𝓡) :
    drift (fun y => b • v y) x = b ^ 2 • drift v x := by
  have u (i) : dirDerivWithin univ (asymptoticUnitVec i)
    (fun y => b • v y) x = b • dirDerivWithin univ (asymptoticUnitVec i) v x :=
    dirDerivWithin_smul_post ..
  have d : der (fun y => b • v y) x (star (b • v x)) =
      b ^ 2 • der v x (star (v x)) := by
    unfold der
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [u, Pi.star_apply, Pi.smul_apply, star_smul, star_trivial,
      smul_assoc, smul_comm _ b, sq, mul_smul]
    rfl
  funext i
  simp only [drift, d, Pi.smul_apply]
  rw [mul_smul_comm, map_smul, mul_smul_comm]

theorem vel_mix {f g : Profile} (spin : Profile) (hf : RegularAt f (rz x)) (hg : RegularAt g (rz x))
    (c d : 𝓡) :
    c • vel f (fun _ => 0) x + (c * d) • vel g spin x =
      vel (fun q => c * (f q + d * g q)) (fun q => c * (d * spin q)) x := by
  have h := (RegularAt.const d).mul hg
  unfold vel dz
  rw [axial_mul]
  dsimp only
  rw [axial_add hf h, axial_mul, (((hf.cdat _).add ((hg.cdat _).const_mul _)).const_mul _).2]
  funext i
  fin_cases i <;> simp [polarVec] <;> ring

/-- Rotary velocity is divergence free on the bore. -/
def Divergence (r : ℕ) (k : 𝓡) := ∀ x ∈ bore, cdiv univ (wheel r k) x = 0

theorem average (h : Tune r k a) (hd : Divergence r k) (hx : x ∈ bore) :
    base • pour r x +
      ν⁻¹ • drift (fun y => rotaryScale a • wheel r k y) x =
        vel h.shape.F h.shape.spin x := by
  have d : drift (wheel r k) x = vel (surge r k) (whirl r k) x :=
    Rotor.drift_eq _ (reg_tapered _ _) hx (hd x hx)
  have p := op_page.mem_nhds (rz_page hx)
  rw [drift_mul, d,
    ← mul_smul, rotary_sq, pour_eq]
  exact vel_mix _ ((reg_deep _).regAt p) ((surge_reg _ _).regAt p) _ _

/-- Cap velocity and profile. `hd` verified using harmonic extension. -/
def poured (h : Tune r k a) (hd : Divergence r k) : Crown (r + 1) where
  steady x := base • pour r x
  rotary x := rotaryScale a • wheel r k x
  reg_steady := (RegularOn.const _).smul (pour_reg _)
  reg_rotary := (RegularOn.const _).smul (wheel_reg _ _)
  jet_steady _ hx := ((JetBound.const _).smul (pour_jet r hx)).mono roof_mul.le
  jet_rotary _ hx := ((JetBound.const _).smul (wheel_jet r h.k_norm hx)).mono (by
    rw [mul_one, rotaryScale, norm_mul, norm_cpowN]
    exact mul_le_of_le_one_right (by positivity) h.unit)
  zero_steady := ((pour_flat r).left_smul (.const _)).van
  zero_rotary := ((wheel_flat r k).left_smul (.const _)).van
  exterior _ hx l := ⟨pour_exterior r hx l, by rw [wheel_exterior r k hx l, smul_zero]⟩
  shape := h.shape
  average _ := average h hd

end

/-! ## Velocity of the cap pattern

Here we suppose the packet pattern has two pieces, one in angular
mode zero and one in the rotary mode (plus conjugate), with
flux totals given respectively by our tapered steady flux
and pulse.
-/

open Filter Topology Bore PhysicalExtension
open scoped FastPack

section
variable [Scale] [Modulation]

def dash (t : 𝓡) := Modulation.f (emissionTimescale⁻¹ * t)
def spun (a t : 𝓡) : 𝓒 :=
  wave (-ν * (emissionTimescale⁻¹ * t)) * (rotaryScale a * csqrt (dash t) : 𝓡)

def InMode (m : ℤ) (p : Skt) := Rectification.On (fun i => Label.m i = m) p

def Stencil (r : ℕ) (k a : 𝓡) (p : Skt) : Prop :=
  ∃ g h : Skt, InMode 0 g ∧ InMode (Rotor.mode (r + 1)) h ∧ p = g + Rectification.both h ∧
    ∀ x ∈ slab.dom,
      Pack.total g x = (↑(dash x.1 * base * flush r x.2) : 𝓒) ∧
      Pack.total h x = spun a x.1 * pulse (r + 1) k x.2

end

/-! ### Velocity of a packet in a single angular mode -/

section
wvariable PlatformLaw
omit [Params]

omit [Meters] [Operator] [Platform] [PlatformLaw] in
private theorem combine_add (u v : VecPkt timeTile) (x : BX) (j) :
    combine (u + v) x j = combine u x j + combine v x j := by
  rw [combine, Pi.add_apply, Pack.total_add, TrigonometricField.add_apply]
  rfl

omit [Meters] [Operator] [Platform] [PlatformLaw] in
theorem combine_star (u : VecPkt timeTile) (x : BX) (j) :
    combine (star u) x j = star (combine u x j) := by
  rw [combine, Pi.star_apply, Pack.total_star, TrigonometricField.star_apply]
  rfl

private def dzIf (m : ℤ) : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  if m = 0 then ContinuousLinearMap.id _ _ else TrigonometricField.dz

private theorem lane (f : Skt) (i : Label) (j) :
    Vel (Packet.gz f) j i =
      bulkSpeed (Label.m i) j (dzIf (Label.m i) (f i)) := by
  refine TrigonometricField.ext fun x _ => ?_
  change strand (Vel (Packet.gz f)) i x j = _
  rw [PlatformLaw.strand_vel,
    Packet.relax_apply, Packet.gz_apply, dzIf]
  split
  · rw [inv_smul_smul₀ (Label.cr_ne _)]
    rfl
  · rename_i h
    rw [show Label.cr i = 1 from by simp [Label.cr, h], inv_one, one_smul]

private theorem vel {f : Skt} {m} (hf : InMode m f) (x : BX) (j) :
    combine (Vel (Packet.gz f)) x j =
      bulkSpeed m j (dzIf m (Pack.total f)) x := by
  let L := (bulkSpeed m j).comp (dzIf m)
  have e : Vel (Packet.gz f) j = Pack.map L f := by
    refine Pack.ext fun i => ?_
    rw [lane, Pack.map_apply]
    rcases eq_or_ne (Label.m i) m with h | h
    · rw [h]
      rfl
    · rw [hf i h, map_zero, map_zero, map_zero]
  rw [combine, e, Pack.total_map]
  rfl

end

section
variable [Scale] {m : ℤ} {f : Skt} {t k : 𝓡}

private theorem dzIf_pulse {r : ℕ} (hm : m ≠ 0) (ht : t ∈ timeTile.dom)
    {f : TrigonometricField slab} {c : 𝓒}
    (e : ∀ z, f (t, z) = c * pulse (r + 1) k z) (z : 𝓡) :
    dzIf m f (t, z) = c * dirDerivWithin univ 1 (pulse (r + 1) k) z := by
  have h : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  rw [dzIf, ite_eq_right hm, TrigonometricField.dz, TrigonometricField.pd_apply _ _ h]
  change dirDerivWithin univ (0, 1) (⇑f) (t, z) = _
  rw [← (f.reg.regAt (slab.isOpen.mem_nhds h)).dirDerivWithin_right, funext e]
  exact (((pulse_regular (r + 1) k).regAt univ_mem).cdr.cds_const_mul c [1])

private theorem start_mode (hf : InMode m f) :
    InMode m (Rectification.startFactor * f) :=
  (Rectification.On.dc (p := (· = 0)) rfl _).mul hf (by rintro _ j rfl h; rwa [zero_add])

private theorem start_total (ht : t ∈ timeTile.dom) (f : Skt) (z : 𝓡) :
    Pack.total (Rectification.startFactor * f) (t, z) =
      ↑(cre (Time.alpha t) ^ 2) * Pack.total f (t, z) := by
  have h : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  rw [Pack.total_mul, Rectification.startFactor, Rectification.dc, Pack.total_single,
    TrigonometricField.mul_apply, TrigonometricField.pow_apply,
      TrigonometricField.fst_apply _ h, map_pow, Time.alpha_apply ht, cre_ofReal]

end

/-! ### Velocity of a single piece -/

section
wvariable Laws
omit [Params]
variable {t k : 𝓡} {x : AsymptoticVector3} {f : TrigonometricField slab}

private theorem rotary (r : ℕ) (ht : t ∈ timeTile.dom) (hx : x ∈ bore)
    (c : 𝓒) (e : ∀ z, f (t, z) = c * pulse (r + 1) k z) (j) :
    bulkSpeed (Rotor.mode (r + 1)) j (dzIf (Rotor.mode (r + 1)) f) (t, x) =
      c * wheel r k x j := by
  let m := Rotor.mode (r + 1)
  have hm : 0 < m := mode_pos _
  let g := dirDerivWithin univ 1 (pulse (r + 1) k)
  have hr : Regular g := (pulse_regular (r + 1) k).cd uniqueDiffOn_univ _
  let H := Rotor.potential (r + 1) (tapered (r + 1) k)
  rw [speed_shape _ _ _ ht hx, funext (dzIf_pulse hm.ne' ht e),
    shapeVel, ite_eq_right hm.ne']
  let v (y : AsymptoticVector3) := spin m y * response m (fun z => c * g z) (rz y)
  change dirDerivWithin univ (asymptoticUnitVec j) v x =
    c * dirDerivWithin univ (asymptoticUnitVec j) H x
  have p := op_bore.mem_nhds hx
  have d : RegularAt H x := (Rotor.reg_potential _ (reg_tapered _ _)).regAt p
  have h : v =ᶠ[𝓝 x] (fun y => c * H y) := by
    filter_upwards [p] with y hy
    dsimp only [v]
    rw [response_scale m hr c (rz_page hy), spin, spinBase, ite_eq_left hm.le, mul_left_comm,
      show m.natAbs = r + 1 + 1 by unfold m Rotor.mode; omega]
    rfl
  exact (cds_congr_nhds h [asymptoticUnitVec j]).trans (d.cdr.cds_const_mul c _)

theorem divergence (r : ℕ) (hk : ‖k‖ = 1) : Divergence r k := by
  obtain ⟨f, hf⟩ := from_box (pulse_regular (r + 1) k) (pulse_jet _ hk)
  have e (z) : (TrigonometricField.snd f : TrigonometricField slab)
    (0, z) = 1 * pulse (r + 1) k z := by
    rw [TrigonometricField.snd_apply _
      (show (0, z) ∈ slab.dom from ⟨Time.zero_mem, trivial⟩), one_mul, hf]
  intro x hx
  refine cdiv_speed (Rotor.mode (r + 1))
    (dzIf (Rotor.mode (r + 1)) (TrigonometricField.snd f)) Time.zero_mem _ ?_ hx
  intro y hy j
  rw [rotary _ Time.zero_mem hy 1 e, one_mul]

private theorem steady (r : ℕ) (ht : t ∈ timeTile.dom) (hx : x ∈ bore)
    (c : 𝓡) (e : ∀ z, f (t, z) = c * (flush r z : 𝓒)) (j) :
    bulkSpeed 0 j (dzIf 0 f) (t, x) = (↑(c * pour r x j) : 𝓒) := by
  let g z : 𝓒 := flush r z
  have hr : Regular g := (regular_flush r).ofReal
  have h {q} (hq : q ∈ page) : response 0 g q = (deep r q : 𝓒) :=
    response_zero (regular_flush r) hq
  let p := (x 2, area x)
  have px : p.swap ∈ page := rz_page hx
  let v (z : Chart) := response 0 (fun y => c * g y) z.swap
  have u : v =ᶠ[𝓝 p] (fun z => (↑(c * deep r z.swap) : 𝓒)) := by
    filter_upwards [continuous_swap.continuousAt.eventually (op_page.mem_nhds px)] with z hz
    dsimp only [v]
    rw [response_scale _ hr _ hz, h hz, map_mul]
  have d (w : Chart) : dirDerivWithin univ w v p =
    ↑(c * dirDerivWithin univ w.swap (deep r) p.swap) := by
    have d := ((reg_deep r).regAt (op_page.mem_nhds px)).cdat w.swap
    have s : HasRegularDerivAlongAt p w Prod.swap w.swap :=
      HasRegularDerivAlongAt.id.snd.prod HasRegularDerivAlongAt.id.fst
    exact (cds_congr_nhds u [w]).trans (((d.comp s).const_mul c).ofReal.2)
  rw [dzIf, ite_eq_left rfl, ContinuousLinearMap.id_apply, speed_shape _ _ _ ht hx, funext e]
  change shapeVel 0 v x j = _
  rw [shapeVel, ite_eq_left rfl]
  rw [u.eq_of_nhds, d, d]
  have hor (y : 𝓡) :
      -↑(c * dz (deep r) (rz x)) / 2 * (y : 𝓒) = ↑(c * (rise r x * y)) := by
    simp only [rise, map_mul, map_neg, map_inv₀, map_ofNat]
    ring
  fin_cases j
  · exact hor _
  · exact hor _
  · simp [p, pour, axial, da, rz]
    ring

end

/-! ### Realization -/

wvariable Modulation Laws PlatformLaw
omit [Params]

theorem Stencil.realize {r : ℕ} {k a s : 𝓡} {p : Skt} {x : AsymptoticVector3}
    (hp : Stencil r k a p) (h : Tune r k a) (hd : Divergence r k)
    (hs : s ∈ slow) (hx : x ∈ bore) :
    combR (Vel (Packet.gz (Rectification.startFactor * p))) (emissionTimescale * s, x) =
      (cre (Time.alpha (emissionTimescale * s))) ^ 2 • (poured h hd).velocity s x := by
  obtain ⟨g, b, hg, hb, rfl, e⟩ := hp
  let t := emissionTimescale * s
  let l := (cre (Time.alpha t)) ^ 2
  have ht : t ∈ timeTile.dom := hs
  have sg (z) :
      Pack.total (Rectification.startFactor * g) (t, z) =
        ↑(l * dash t * base) * (flush r z : 𝓒) := by
    rw [start_total ht, (e (t, z) ⟨ht, trivial⟩).1, ← map_mul, ← map_mul]
    simp only [l, mul_assoc]
  have sb (z) :
      Pack.total (Rectification.startFactor * b) (t, z) = l * spun a t * pulse (r + 1) k z := by
    rw [start_total ht, (e (t, z) ⟨ht, trivial⟩).2, mul_assoc]
  have lt : emissionTimescale⁻¹ * t = s := inv_mul_cancel_left₀ (cpowN_pos _).ne' _
  funext j
  rw [mul_add, Rectification.mul_both _ _ Rectification.start_real, Rectification.both,
    map_add, map_add, map_add, Packet.gz_star, map_add, PlatformLaw.vel_star,
    combR, combine_add, combine_add, combine_star,
    vel (start_mode hg), steady r ht hx _ sg,
    vel (start_mode hb), rotary r ht hx _ sb,
    map_add, cre_ofReal, map_add, cre_star]
  simp only [Crown.velocity, poured, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    spun, dash, lt]
  have alg (w v : 𝓒) (a b : 𝓡) :
      ↑l * (w * ↑(a * b)) * v = l • b • (w * (a • v)) := by
    simp only [map_mul, Algebra.smul_def]
    ring
  rw [alg, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold l t
  ring

end HarmonicTransfer.Cap.Kiln

end

end OAI.MathematicalPhysics.NavierStokes
