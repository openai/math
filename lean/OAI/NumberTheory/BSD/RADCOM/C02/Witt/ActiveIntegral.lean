module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

namespace Folding
open Tape Filter Topology Set MeasureTheory
open scoped Classical

variable (p : Nat.Primes) (I : Band)
local notation "Q" => (p.val : ℝ)

def shell : Set ℝ := Ico 1 Q

def target : Set ℝ := Ico I.nuHi⁻¹ I.nuLo⁻¹

lemma target_order : I.nuHi⁻¹ ≤ I.nuLo⁻¹ :=
  (inv_strictAnti₀ I.nuLo_pos I.nuLo_lt_nuHi).le

/-- Transfer a function on target to shell using the active shift,
with scaling appropriate to dx/x². -/
def density (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ j, Active p I x j then Q^(-h.choose) * f (Q^h.choose * x)
  else 0

def source (j : ℤ) : Set ℝ := shell p ∩ {x | Active p I x j}

def dest (j : ℤ) : Set ℝ := target I ∩ Ico (Q^j) (Q^(j+1))

variable {p I} {x : ℝ} {j : ℤ}

lemma pos_shell (hx : x ∈ shell p) : 0 < x := one_pos.trans_le hx.1

lemma pos_target (hx : x ∈ target I) : 0 < x :=
  (inv_pos.mpr I.nuHi_pos).trans_le hx.1

lemma active (f : ℝ → ℝ) (hx : 0 < x) (h : Active p I x j) :
    density p I f x = Q^(-j) * f (Q^j*x) := by
  have e : ∃ j, Active p I x j := ⟨_,h⟩
  rw [density, dite_eq_left e, e.choose_spec.eq hx h]

lemma inactive (f : ℝ → ℝ) (h : ¬ ∃ j, Active p I x j) :
    density p I f x = 0 := by rw [density, dite_eq_right h]

lemma shift_shell (h : Active p I x j) (hx : x ∈ shell p) :
    j ∈ shifts p I :=
  h.mem_shifts (Ico_subset_Icc_self hx)

lemma mem_dest :
    Q^j*x ∈ dest p I j ↔ x ∈ source p I j := by
  have hj := zpow_pos (prime_pos p) j
  have he : Q^j*x ∈ Ico (Q^j) (Q^(j+1)) ↔ x ∈ shell p := by
    rw [zpow_add₀ (prime_pos p).ne', zpow_one, mem_Ico, shell, mem_Ico,
      mul_lt_mul_iff_of_pos_left hj]
    congr! 1
    conv_rhs => rw [← mul_le_mul_iff_right₀ hj, mul_one]
  rw [dest, mem_inter_iff, he, and_comm]
  exact and_congr_right fun hx => (active_iff (pos_shell hx)).symm

variable (p I)

lemma image_source (j : ℤ) : (Q^j * ·) '' source p I j = dest p I j := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mem_dest.mpr hx
  · intro hy
    have he : Q^j * (y/Q^j) = y := mul_div_cancel₀ y (zpow_pos (prime_pos p) j).ne'
    exact ⟨_, mem_dest.mp (by rwa [he]), he⟩

lemma q_gt : 1 < Q := by exact_mod_cast p.property.one_lt

lemma meas_dest (j : ℤ) : MeasurableSet (dest p I j) :=
  measurableSet_Ico.inter measurableSet_Ico

lemma meas_source (j : ℤ) : MeasurableSet (source p I j) := by
  rw [show source p I j = (Q^j * ·) ⁻¹' (dest p I j) from Set.ext fun x => mem_dest.symm]
  exact (meas_dest p I j).preimage (by fun_prop)

lemma union_dest : ⋃ j ∈ shifts p I, dest p I j = target I := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left) ?_
  intro y hy
  obtain ⟨j,hj⟩ := exists_mem_Ico_zpow (pos_target hy) (q_gt p)
  have hd : y ∈ dest p I j := ⟨hy,hj⟩
  rw [← image_source] at hd
  obtain ⟨x,hx,rfl⟩ := hd
  exact mem_iUnion₂_of_mem (shift_shell hx.2 hx.1) ⟨hy,hj⟩

lemma disj_dest : Pairwise (Function.onFun Disjoint (dest p I)) := by
  have aux {i j : ℤ} (h : i < j) : Disjoint (dest p I i) (dest p I j) := by
    have he : Q^(i+1) ≤ Q^j := zpow_le_zpow_right₀ (q_gt p).le (by omega)
    exact Set.disjoint_left.mpr fun _ hi hj => (hi.2.2.trans_le he).not_ge hj.2.1
  exact fun _ _ hn => (lt_or_gt_of_ne hn).elim aux (fun h => (aux h).symm)

lemma disj_source : Pairwise (Function.onFun Disjoint (source p I)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.eq (pos_shell hi.1) hj.2)

/-- Shell integral unfolds to the target integral. -/
lemma integral_density {f : ℝ → ℝ}
    (h : IntegrableOn (fun x => f x / x^2) (target I)) :
    (∫ x in shell p, density p I f x / x^2) = ∫ x in target I, f x / x^2 := by
  have hd (j : ℤ) : IntegrableOn (fun x => f x / x^2) (dest p I j) :=
    h.mono_set inter_subset_left
  have each (j : ℤ) :
      IntegrableOn (fun x => density p I f x / x^2) (source p I j) ∧
      (∫ x in source p I j, density p I f x / x^2) = ∫ x in dest p I j, f x / x^2 := by
    have hp := zpow_pos (prime_pos p) j
    have hder : ∀ x ∈ source p I j, HasDerivWithinAt (Q^j * ·) (Q^j) (source p I j) x :=
      fun x _ => (by simpa using (hasDerivAt_id' x).const_mul (Q^j) :
        HasDerivAt _ _ _).hasDerivWithinAt
    have hi : InjOn (Q^j * ·) (source p I j) :=
      fun _ _ _ _ => mul_left_cancel₀ hp.ne'
    have he : Set.EqOn (fun x => |Q^j| • (f (Q^j*x) / (Q^j*x)^2))
        (fun x => density p I f x / x^2) (source p I j) := by
      intro x hx
      have hx0 := pos_shell hx.1
      dsimp only
      rw [active f hx0 hx.2, zpow_neg, abs_of_pos hp, smul_eq_mul]
      field_simp
    have hs := meas_source p I j
    constructor
    · have hj := hd j
      rw [← image_source, integrableOn_image_iff_integrableOn_abs_deriv_smul hs
        (f' := fun _ => Q^j) hder hi] at hj
      exact hj.congr_fun he hs
    · rw [← image_source, integral_image_eq_integral_abs_deriv_smul hs
        (f' := fun _ => Q^j) hder hi]
      exact setIntegral_congr_fun hs he.symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := ⋃ j ∈ shifts p I, source p I j) (show MeasurableSet (shell p) from measurableSet_Ico)
      (iUnion₂_subset fun _ _ => inter_subset_left) ?_,
    integral_biUnion_finset _ (fun j _ => meas_source p I j)
      (fun _ _ _ _ hn => disj_source p I hn) (fun j _ => (each j).1),
    ← union_dest p I,
    integral_biUnion_finset _ (fun j _ => meas_dest p I j)
      (fun _ _ _ _ hn => disj_dest p I hn) (fun j _ => hd j)]
  · exact Finset.sum_congr rfl fun j _ => (each j).2
  · intro x hx
    rw [inactive f, zero_div]
    rintro ⟨j,hj⟩
    exact hx.2 (mem_iUnion₂_of_mem (shift_shell hj hx.1) ⟨hx.1,hj⟩)

lemma tendsto_density {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I f m.r))
      atTop (𝓝 (∫ x in target I, f x / x^2)) := by
  have hc := isCompact_Icc (a := I.nuHi⁻¹) (b := I.nuLo⁻¹)
  have h : IntegrableOn (fun x => f x / x^2) (target I) := by
    apply IntegrableOn.mono_set _ Ico_subset_Icc_self
    refine (hf.continuousOn.div (by fun_prop) ?_).integrableOn_compact hc
    intro x hx
    exact pow_ne_zero _ ((inv_pos.mpr I.nuHi_pos).trans_le hx.1).ne'
  rw [← integral_density p I h]
  apply Mesh.tendsto_avg
  · obtain ⟨B,hB⟩ := (hc.image hf.norm).bddAbove
    refine ⟨max 0 (Q * I.nuHi * B), Eventually.of_forall fun i m => ?_⟩
    by_cases hm : ∃ j, Active p I m.r j
    · obtain ⟨j,hj⟩ := hm
      have ht := (active_iff m.r_pos).mp hj
      have hp := zpow_pos (prime_pos p) j
      rw [active f m.r_pos hj, zpow_neg, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
      refine le_max_of_le_right (mul_le_mul ?_ (hB (mem_image_of_mem _
        (Ico_subset_Icc_self ht))) (norm_nonneg _) (mul_pos (prime_pos p) I.nuHi_pos).le)
      have hl := ht.1.trans (mul_le_mul_of_nonneg_left m.r_lt.le hp.le)
      rw [inv_le_comm₀ hp (mul_pos (prime_pos p) I.nuHi_pos), mul_inv_rev,
        ← div_eq_mul_inv, div_le_iff₀ (prime_pos p)]
      exact hl
    · rw [inactive f hm, norm_zero]
      exact le_max_left _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ico, ae_active_snap p I] with x hx hx'
    by_cases h : ∃ j, Active p I x j
    · obtain ⟨j,hj⟩ := h
      let g := fun y => Q^(-j) * f (Q^j*y)
      have hg : Continuous g := by unfold g; fun_prop
      rw [active f (pos_shell hx) hj]
      apply (hg.continuousAt.tendsto.comp (Mesh.tendsto_snap hx)).congr'
      filter_upwards [hx'] with i hi
      exact (active f (Mesh.r_pos _) ((hi j).mpr hj)).symm
    · rw [inactive f h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hx'] with i hi
      exact (inactive f (by simpa only [hi] using h)).symm

lemma active_id {x : ℝ} {j : ℤ} (hx : 0 < x) (h : Active p I x j) :
    density p I id x = x := by
  rw [active _ hx h, id_eq, zpow_neg, inv_mul_cancel_left₀ (zpow_pos (prime_pos p) j).ne']

lemma tendsto_id :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I id m.r))
      limFilter (𝓝 I.ell) := by
  have h : (∫ x in target I, id x / x^2) = I.ell :=
    calc _ = ∫ x in target I, x⁻¹ := by
            refine setIntegral_congr_fun measurableSet_Ico ?_
            intro x hx
            have hx' := pos_target hx
            simp only [id_eq]
            field_simp
         _ = I.ell := by
            rw [target, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
              (target_order I), integral_inv_of_pos (inv_pos.mpr I.nuHi_pos)
              (inv_pos.mpr I.nuLo_pos), inv_div_inv, Real.log_div I.nuHi_pos.ne'
              I.nuLo_pos.ne', Band.nuHi, Band.nuLo, Real.log_exp, Real.log_exp]
            rfl
  rw [← h]
  exact (tendsto_density p I continuous_id).mono_left limFilter_le

lemma tendsto_one :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I (fun _ => 1) m.r))
      limFilter (𝓝 I.dNu) := by
  have hp (x : ℝ) (hx : x ∈ uIcc I.nuHi⁻¹ I.nuLo⁻¹) : x ≠ 0 := by
    rw [uIcc_of_le (target_order I)] at hx
    exact ((inv_pos.mpr I.nuHi_pos).trans_le hx.1).ne'
  have h : (∫ x in target I, 1 / x^2) = I.dNu := by
    rw [target, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (target_order I), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -x⁻¹) (f' := fun x => 1 / x^2)]
    · simp [Band.dNu, sub_eq_add_neg, add_comm]
    · intro x hx
      simpa [one_div] using! (hasDerivAt_inv (hp x hx)).neg
    · exact (continuousOn_const.div (by fun_prop)
        (fun x hx => pow_ne_zero _ (hp x hx))).intervalIntegrable
  rw [← h]
  exact (tendsto_density p I continuous_const).mono_left limFilter_le

end Folding
end OAI.NumberTheory.BSD.RADCOM.Witt
