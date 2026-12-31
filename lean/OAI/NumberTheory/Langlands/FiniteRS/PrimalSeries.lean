module

public import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds
public import OAI.Combinatorics.Langlands.Orthant.Basic
public import OAI.NumberTheory.Langlands.FiniteRS.PivotMatrix
public import OAI.NumberTheory.Langlands.LocalSB
import OAI.Combinatorics.Langlands.Orthant.Mer
import OAI.NumberTheory.Langlands.FiniteRS.PivotSupport
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # Cone series and bounds -/

/-!
## Summing the cone

A recurrence on each axis gives convergence on the right and rationality.
For a family of tests a **uniform** root set gives regularity far to
the left, uniformly.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open Combinatorics.Langlands.Orthant Filter

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}
local notation "q" => resCard K

lemma deg_step (r : Grid n) (i : Fin n) : deg (r + step i) = deg r + cut i := by
  rw [deg_add, step_eq_single, deg_single, mul_one]

omit [LocalFld K] in
lemma Q_step (s : ℂ) (i : Fin n) (r : Grid n) :
    Q q s ^ deg (r + step i) = Q q s ^ cut i * Q q s ^ deg r := by
  rw [deg_step, zpow_add₀ (Q_ne_zero q s), zpow_natCast, mul_comm]

private lemma norm_root (i : Fin n) {b : ℝ} {s : ℂ} (hs : b < s.re) {a : ℂ}
    (ha : ‖a‖ ≤ (q : ℝ) ^ (cut i * b)) :
    ‖a * Q q s ^ cut i‖ < 1 := by
  rw [norm_mul, norm_pow, norm_Q, ← Real.rpow_mul_natCast (q_pos K).le]
  refine (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (q_pos K).le _)).trans_lt ?_
  rw [← Real.rpow_add (q_pos K), Real.rpow_lt_one_iff_of_pos (q_pos K)]
  left
  constructor
  · exact q_gt K

  · rw [mul_comm (-_), ← mul_add]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast cut_pos i) (by linarith)

/-- Absolutely summable on any orthant. -/
lemma cone_summable {f : Grid n → ℂ} {b : ℝ}
    (hf : ∀ i, Rec i {a | ‖a‖ ≤ (q : ℝ) ^ (cut i * b)} f)
    {s : ℂ} (hs : b < s.re) (z : Grid n) :
    Summable (fun r : Set.Ici z => f r * Q q s ^ deg r.val) := by
  refine summable_Ici (f := f * fun r => Q q s ^ deg r) (fun _ => {a | ‖a‖ < 1})
    (fun i => (hf i).mul (S := {Q q s ^ cut i}) ?_ ?_) (fun _ _ h => h) z
  · exact rec_of_step (R := {Q q s ^ cut i}) rfl (Q_step K s i)
  · rintro a ha _ rfl
    exact norm_root K i hs ha

private lemma left_safe (i : Fin n) (a : ℂ) :
    ∀ᶠ s in comap Complex.re atBot, a * Q q s ^ cut i ≠ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have ht : Tendsto (fun s => ‖Q q s‖) (comap Complex.re atBot) atTop := by
    simp_rw [norm_Q]
    exact (tendsto_rpow_atTop_of_base_gt_one _ (q_gt K)).comp
      (tendsto_neg_atBot_atTop.comp tendsto_comap)

  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_gt_atTop (1 / ‖a‖))] with s h1 h2 he
  have : 1 < ‖a * Q q s ^ cut i‖ := by
    rw [norm_mul, norm_pow, ← div_lt_iff₀' (norm_pos_iff.mpr ha)]
    exact h2.trans_le (le_self_pow₀ h1 (cut_pos i).ne')
  rw [he, norm_one] at this
  exact lt_irrefl _ this

lemma cone_sum (R : Fin n → Set ℂ) {b : ℝ} (hR : ∀ i, (R i).Finite)
    (hb : ∀ i, ∀ a ∈ R i, ‖a‖ ≤ (q : ℝ) ^ (cut i * b)) :
    ∃ L : ℝ, ∀ (f : Grid n → ℂ), Lower f → (∀ i, Rec i (R i) f) →
      ∃ z ∈ rational q, (∀ s : ℂ, s.re ≤ L → z ∈ Mer.Reg s) ∧
        (∀ s : ℂ, b < s.re → z ∈ Mer.Reg s ∧ HasSum (fun r => f r * Q q s ^ deg r) (z s)) := by
  have ht : ∀ᶠ s in comap Complex.re atBot,
      ∀ i, ∀ a ∈ R i, a * (Q q ^ cut i) s ≠ 1 := by
    simp_rw [Mer.pow_apply]
    exact eventually_all.mpr fun i => (hR i).eventually_all.mpr fun a _ => left_safe K i a
  obtain ⟨L,hL⟩ := eventually_atBot.mp (eventually_comap.mp ht)
  refine ⟨L, fun f hl hr => ?_⟩
  obtain ⟨z,mz,hz⟩ := sum_mer R hl hr (rational q)
    (fun r => Q q ^ deg r) (fun i => Q q ^ cut i)
    (fun _ => zpow_mem (Q_mem_rational q) _)
    (fun _ => pow_mem (Q_mem_rational q) _)
    (fun _ _ => Mer.mem_Reg_of_ne_zero (by
      rw [Mer.zpow_apply]; exact zpow_ne_zero _ (Q_ne_zero _ _)))
    (fun _ _ => pow_mem (Q_mem_Reg _ _) _)
    (by intros; simp only [Mer.zpow_apply, Mer.pow_apply]; exact Q_step ..)

  refine ⟨z,mz,fun s hs => (hz s (hL _ hs s rfl)).1, fun s hs => ?_⟩
  have h : ∀ i, ∀ a ∈ R i, ‖a * (Q q ^ cut i) s‖ < 1 := by
    simp_rw [Mer.pow_apply]
    exact fun i a ha => norm_root K i hs (hb i a ha)
  obtain ⟨hz,hz'⟩ := hz s (fun i a ha e => by
    have := h i a ha; rw [e, norm_one] at this; exact lt_irrefl _ this)
  exact ⟨hz, by simpa only [Mer.zpow_apply] using hz' h⟩

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Whittaker bound

With bounded last row, a fixed determinant-power damping makes the function bounded.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open Combinatorics.Langlands

open BZ MGL Filter

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {π : SmRep (MGL n K)} {b s : ℝ} {ψ : AddCharacter K} {W : MGL n K → ℂ}

local notation "q" => resCard K

private lemma tor_bound (hb : Growth π n b) (hw : W ∈ Whittaker ψ π)
    (hs : b < s) (z : Grid n) :
    ∀ᶠ C in atTop, ∀ r, z ≤ r → ‖W (tor K r)‖ * detNorm (tor K r) ^ s ≤ C := by
  have hr (i : Fin n) :
      Orthant.Rec i {a | ‖a‖ ≤ (q : ℝ) ^ (cut i * b)} (normalized W) := by
    obtain ⟨_,_,h,h'⟩ := hb i (cut_le i)
    exact (h' ψ W hw).mono (fun _ => h _)
  let F (r : Grid n) := normalized W r * Q q s ^ deg r
  have hsum : Summable (fun r : Set.Ici z => ‖F r‖) :=
    (cone_summable K hr (show b < (s : ℂ).re by exact hs) z).norm

  filter_upwards [eventually_ge_atTop (half K z * ∑' r : Set.Ici z, ‖F r‖)]
    with C hc r hz
  have he : ‖W (tor K r)‖ * detNorm (tor K r) ^ s = half K r * ‖F r‖ := by
    have hq := nu_dg (s : ℂ) (tor K r)
    rw [dg_tor] at hq
    unfold F
    rw [normalized, ← hq, norm_mul, norm_nu, Complex.ofReal_re, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (half_pos K r).le, mul_assoc (_⁻¹),
      mul_inv_cancel_left₀ (half_pos K r).ne']
  rw [he]
  exact le_trans (mul_le_mul (half_anti K hz)
    (hsum.le_tsum ⟨r,hz⟩ (fun _ _ => norm_nonneg _))
    (norm_nonneg _) (half_pos K z).le) hc

lemma Growth.bound (hb : Growth π n b) (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π)
    (hs : b < s) (M : ℝ) :
    ∃ C, ∀ g, ‖lastRow g‖ ≤ M → ‖W g‖ * detNorm g ^ s ≤ C := by
  obtain ⟨z,hz⟩ := row_iwasawa hψ hw M
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_range
    (right_range_finite (X := maxK n K) hw continuous_subtype_val)
    (fun V C => ∀ r, z ≤ r → ‖V (tor K r)‖ * detNorm (tor K r) ^ s ≤ C)
    (fun k => tor_bound hb (Whittaker_right hw _) hs z))).exists

  refine ⟨C, fun g hg => ?_⟩
  by_cases hn : W g = 0
  · rw [hn, norm_zero, zero_mul]; exact hC
  obtain ⟨u,r,k,rfl,hr⟩ := hz g hn hg
  have e : dg (u.val * (tor K r * k.val)) = dg (tor K r) := by
    rw [dg_mul, dg_unip u.property, dg_mul, dg_maxK k.property, zero_add, add_zero]
  rw [(Whittaker_isWhittaker hw).norm u, detNorm_dg, e, ← detNorm_dg]
  exact h k r hr

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Primal cone series
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open BZ MGL Combinatorics.Langlands.Orthant Filter Topology

variable {m d : ℕ}

private lemma rec_pad (i : Fin m) {R : Set ℂ} {f : Grid (m+d) → ℂ}
    (h : Rec (i.castAdd d) R f) : Rec i R (f ∘ pad d) := by
  induction h with
  | tail ht =>
    obtain ⟨N,hN⟩ := ht
    exact .tail ⟨N, fun _ hx => hN _ (by rwa [pad_apply])⟩
  | @step a g ha _ ih =>
    apply Rec.step ha
    have : diff i a (g ∘ pad d) = (diff (i.castAdd d) a g) ∘ pad d := by
      funext r
      simp only [diff, Function.comp, pad_add, step_eq_single, pad_single]
    rwa [this]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "q" => resCard K

variable {Φ : (Fin m → K) → ℂ}

private lemma row_end (hp : IsLocalSB Φ) (i : Fin m) (hi : cut i = m) :
    ∃ N, ∀ r : Grid m, N ≤ r i → Φ (lastRow (tor K r)) = Φ 0 := by
  have ht : Tendsto (fun z => Pi.single i (upow K z) : ℤ → Fin m → K) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases h : j = i
    · subst j; simpa using upow_lim K
    · simp only [Pi.single_eq_of_ne h, Pi.zero_apply]
      exact tendsto_const_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp
      (isLocalSB_iff_of_totallyDisconnected.mp hp).1 0))
  exact ⟨N, fun r hr => by rw [row_tor _ _ hi]; exact hN _ hr⟩

private lemma rec_row (hp : IsLocalSB Φ) (i : Fin m) :
    Rec i {1} (fun r => Φ (lastRow (tor K r))) := by
  by_cases h : cut i = m
  · obtain ⟨N,hN⟩ := row_end hp i h
    exact rec_of_eventually (a := 1) rfl N fun r hr => by
      rw [hN r hr, one_mul, hN _ (by rw [Pi.add_apply, step_self]; omega)]
  · let j : Fin m := ⟨m-1, by have := i.pos; omega⟩
    have hj : cut j = m := Nat.sub_add_cancel i.pos
    have hne : j ≠ i := fun he => h (he ▸ hj)
    exact rec_of_step (a := 1) rfl fun r => by
      rw [row_tor _ _ hj, row_tor r _ hj, Pi.add_apply, step_other hne, add_zero, one_mul]

omit [LocalFld K] in
lemma sb_bound (hp : IsLocalSB Φ) : ∃ C, ∀ x, Φ x ≠ 0 → ‖x‖ ≤ C := by
  have h := (isLocalSB_iff_of_totallyDisconnected.mp hp).2
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport Φ) from h).exists_bound_of_continuousOn
    continuousOn_id
  exact ⟨C,fun x hx => hC _ (subset_tsupport Φ hx)⟩

variable {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)} {ψ : AddCharacter K}

private def coeff (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ)
    (Φ : (Fin m → K) → ℂ) : Grid m → ℂ :=
  ((normalized W) ∘ pad d) * (normalized W') * (fun r => Φ (lastRow (tor K r)))

private lemma coeff_eq (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ)
    (s : ℂ) (r : Grid m) :
    coeff W W' Φ r * Q q s ^ deg r =
      (borelDelta (avec K r) : ℂ)⁻¹ * primal W W' Φ s (tor K r) := by
  have hn : nu (s - d/2) (tor K r) =
      Q q s ^ deg r * (((detNorm (tor K r) ^ ((d:ℝ) / 2) : ℝ) : ℂ))⁻¹ := by
    rw [sub_eq_add_neg, nu_add, nu_neg, nu_dg s, dg_tor, nu_apply,
      Complex.ofReal_cpow (detNorm_pos _).le]
    push_cast
    rfl
  rw [primal, hn, ← half_sq, Complex.ofReal_pow]
  simp only [coeff, Pi.mul_apply, Function.comp_apply, normalized, tor_pad, ← ul_eq,
    half_pad, Complex.ofReal_mul, mul_inv, ul]
  ring

private lemma coeff_lower (hψ : ψ ≠ 1) {W} (hw : W ∈ Whittaker ψ π)
    (W' : MGL m K → ℂ) (hp : IsLocalSB Φ) : Lower (coeff W W' Φ) := by
  obtain ⟨C,hC⟩ := sb_bound hp
  obtain ⟨a,ha⟩ := cone_primal hψ hw C
  refine fun i => ⟨a i - 1, fun r hr => ?_⟩
  by_contra hn
  have hp' : Φ (lastRow (tor K r)) ≠ 0 := right_ne_zero_of_mul hn
  have hw' : normalized W (pad d r) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  rw [normalized, tor_pad, ← ul_eq] at hw'
  specialize ha r 1
  rw [Subgroup.coe_one, mul_one] at ha
  have hh : a i ≤ r i := ha (right_ne_zero_of_mul hw') (fun _ => hC _ hp') i
  omega

variable {k : ℕ} {b c : ℝ}

private lemma coeff_roots (hb : Growth π k b) (hc : Growth τ m c) (i : Fin m) :
    ∃ R : Set ℂ, R.Finite ∧ (∀ a ∈ R, ‖a‖ ≤ (q : ℝ) ^ (cut i * (b+c))) ∧
      ∀ W ∈ Whittaker ψ π, ∀ W' ∈ Whittaker ψ⁻¹ τ, ∀ Φ, IsLocalSB Φ →
        (m ≤ k ∨ (m ≤ k+1 ∧ Φ 0 = 0)) → Rec i R (coeff W W' Φ) := by
  by_cases hi : cut i ≤ k
  · obtain ⟨S,hS,h1,hs⟩ := hb (i.castAdd d) hi
    obtain ⟨T,hT,h2,ht⟩ := hc i (cut_le i)

    let R := Set.image2 (· * ·) S T
    refine ⟨R,hS.image2 _ hT, ?_, ?_⟩
    · rintro _ ⟨a,ha,z,hz,rfl⟩
      rw [norm_mul, mul_add, Real.rpow_add (q_pos K)]
      exact mul_le_mul (h1 _ ha) (h2 _ hz) (norm_nonneg _) (Real.rpow_nonneg (q_pos K).le _)
    · intro W hw W' hw' Φ hp _
      exact ((rec_pad i (hs _ _ hw)).mul (T := R) (ht _ _ hw')
        (fun _ hx _ hy => ⟨_,hx,_,hy,rfl⟩)).mul (rec_row hp i)
          (by rintro _ hx _ rfl; rwa [mul_one])
  · refine ⟨∅, Set.finite_empty, by simp, fun _ _ _ _ Φ hp hk => ?_⟩
    have hle := cut_le i
    obtain ⟨hk,hz⟩ := hk.resolve_left (by omega)
    obtain ⟨N,hN⟩ := row_end hp i (by omega)
    exact .tail ⟨N, fun r hr => by simp only [coeff, Pi.mul_apply, hN r hr, hz, mul_zero]⟩

/-- Series after stripping Iwasawa modulus. -/
lemma primal_series (hψ : ψ ≠ 1) (hb : Growth π k b) (hc : Growth τ m c) :
    ∃ L : ℝ, ∀ W ∈ Whittaker ψ π, ∀ W' ∈ Whittaker ψ⁻¹ τ, ∀ Φ, IsLocalSB Φ →
      (m ≤ k ∨ (m ≤ k+1 ∧ Φ 0 = 0)) →
      ∃ z ∈ rational q, (∀ s : ℂ, s.re ≤ L → z ∈ Mer.Reg s) ∧
        (∀ s : ℂ, b + c < s.re → z ∈ Mer.Reg s ∧
          HasSum (fun l : Fin m → ℤ => let a := fun i => uniformizer K ^ l i
            (borelDelta a : ℂ)⁻¹ * primal W W' Φ s (diag a)) (z s)) := by
  choose R hR hsize hr using coeff_roots (ψ := ψ) hb hc
  obtain ⟨L,hL⟩ := cone_sum K R hR hsize
  refine ⟨L, fun W hw W' hw' Φ hp hk => ?_⟩
  obtain ⟨z,hz,hl,hs⟩ := hL _ (coeff_lower hψ hw W' hp)
    (fun i => hr i _ hw _ hw' _ hp hk)
  refine ⟨z,hz,hl,fun s h => ⟨(hs s h).1, ?_⟩⟩
  apply (Equiv.ofBijective vals vals_bijective).hasSum_iff.mp
  exact (hs s h).2.congr_fun fun _ => (coeff_eq ..).symm

end OAI.NumberTheory.Langlands.FiniteRS
