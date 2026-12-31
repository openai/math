module

public import OAI.NumberTheory.Langlands.Cyc.CycloBasic
public import OAI.NumberTheory.Langlands.Witt.Primitive
public import OAI.NumberTheory.Langlands.BallField

import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.AG.Power
import Mathlib.RingTheory.WittVector.Domain

/-! Normalizing the cyclotomic divisor. -/

open OAI.ArithmeticGeometry.Langlands

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

variable {p : ℕ} [Fact p.Prime] {z t : K p}

theorem Disk.clip_val (h : Disk z) : (clip z).val = z := by
  have hm : z ∈ O p := h.norm_lt.le
  simp [clip, hm]

theorem Disk.clip_norm (h : Disk z) : ‖clip z‖ = ‖z‖ := congrArg norm h.clip_val

@[simp] theorem clip_zero : clip (0 : K p) = 0 := Subtype.ext disk_zero.clip_val

@[simp] theorem E_zero : E (0 : K p) = 1 := by simp [E]

@[simp] theorem geom_zero : geom (0 : K p) = p := by simp [geom]

theorem geom_coeff (z : K p) : (geom z).coeff 0 = clip z ^ (p-1) := by
  change WittVector.constantCoeff (geom z) = _
  rw [geom, map_sum]
  simp only [map_pow, E]
  change ∑ i ∈ Finset.range p, (1+clip z)^i = _
  obtain hc | hc := eq_or_ne (clip z) 0
  · simp [hc, (nat_psub p).ne']
  · apply mul_right_cancel₀ hc
    rw [← pow_succ, Nat.sub_add_cancel (Nat.Prime.one_lt Fact.out).le]
    simpa [add_pow_char] using geom_sum_mul (1+clip z) p

local notation "ρ" => unitBall.residue (K p)
local notation "R" => WittVector.map ρ

theorem Disk.residue_clip (h : Disk z) : ρ (clip z) = 0 :=
  unitBall.residue_eq_zero.mpr ((h.clip_norm).trans_lt h)

theorem Disk.residue_geom (h : Disk z) : R (geom z) = p := by
  simp [geom, E, h.residue_clip]

private theorem norm_unit {x : O p} (hx : ρ x = 1) : ‖x‖ = 1 :=
  le_antisymm x.prop (le_of_not_gt fun h =>
    one_ne_zero (hx.symm.trans (unitBall.residue_eq_zero.mpr h)))

private theorem isUnit_of_residue {x : AinfC p} (hx : R x = 1) : IsUnit x := by
  refine (WittVector.isUnit_iff_coeff_zero x).mpr
    (unitBall.isUnit_iff.mpr (norm_unit ?_))
  change (R x).coeff 0 = 1
  simp [hx]

private theorem tail_eq_aux (h : Disk z) {x : AinfC p}
    (hx : geom z = WittVector.teichmuller p (clip z ^ (p-1)) + p * x) :
    R x = 1 := by
  have he := h.residue_geom
  rw [hx, map_add, WittVector.map_teichmuller, map_pow, h.residue_clip,
    zero_pow (nat_psub p).ne', WittVector.teichmuller_zero, zero_add, map_mul, map_natCast] at he
  exact mul_left_cancel₀ (WittVector.p_nonzero _ _)
    (he.trans (mul_one _).symm)

theorem Disk.tail_spec (h : Disk z) :
    geom z = WittVector.teichmuller p (clip z ^ (p-1)) + p * (tail z).val := by
  rw [tail]
  split
  next he => exact he.choose_spec
  next he =>
    apply False.elim
    have hd : (p : AinfC p) ∣ geom z - WittVector.teichmuller p (clip z ^ (p-1)) := by
      simpa [WittVector.digit_zero_eq, geom_coeff] using WittVector.dvd_sub_sum (geom z) 1
    obtain ⟨x, hx⟩ := hd
    rw [sub_eq_iff_eq_add'] at hx
    obtain ⟨u, rfl⟩ := isUnit_of_residue (tail_eq_aux h hx)
    exact he ⟨u, hx⟩

theorem Disk.residue_tail (h : Disk z) : R (tail z).val = 1 :=
  tail_eq_aux h h.tail_spec

theorem B_mul (z : K p) : B z * (tail z).val = geom z := by
  simp [B, mul_assoc]

theorem Disk.residue_B (h : Disk z) : R (B z) = p := by
  have he := h.residue_geom
  rw [← B_mul, map_mul, h.residue_tail, mul_one] at he
  exact he

theorem Disk.B_sub (h : Disk z) :
    B z - p = WittVector.teichmuller p (clip z ^ (p-1)) * (tail z)⁻¹.val := by
  simp [B, h.tail_spec, add_mul, mul_assoc]

@[simp] theorem B_zero : B (0 : K p) = p := by
  rw [← sub_eq_zero, disk_zero.B_sub, clip_zero, zero_pow (nat_psub p).ne',
    WittVector.teichmuller_zero, zero_mul]

private theorem primitive_of_residue {x : AinfC p} (hx : R x = p) :
    Witt.Primitive x := by
  constructor
  · apply unitBall.residue_eq_zero.mp
    change (R x).coeff 0 = _
    rw [hx, WittVector.coeff_p_zero]
  · apply norm_unit
    change (R x).coeff 1 = _
    rw [hx, WittVector.coeff_p_one]

theorem Disk.primitive_geom (h : Disk z) : Witt.Primitive (geom z) :=
  primitive_of_residue h.residue_geom

theorem Disk.primitive (h : Disk z) : Witt.Primitive (B z) :=
  primitive_of_residue h.residue_B

theorem Disk.coeff_norm (h : Disk z) : ‖(B z).coeff 0‖ = ‖z‖ ^ (p-1) := by
  have hu : ‖WittVector.constantCoeff (tail z).val‖ = 1 :=
    unitBall.isUnit_iff.mp ((tail z).isUnit.map _)
  have he := congrArg WittVector.constantCoeff (B_mul z)
  rw [map_mul, WittVector.constantCoeff_apply (geom z), geom_coeff] at he
  have hn := congrArg norm he
  rwa [norm_pow_eq, h.clip_norm, norm_mul, hu, mul_one] at hn

theorem ideal_anti {a b : ℝ} (h : a ≤ b) : ideal p b ≤ ideal p a :=
  Witt.bracket_anti (div_le_div_of_nonneg_right h (logpos p).le)

theorem teich_mem {q : ℝ} {x : O p} :
    WittVector.teichmuller p x ∈ ideal p q ↔ ‖x‖ ≤ Real.exp (-q) := by
  rw [ideal, Witt.teichmuller_mem_bracket, Deep, pRad_log]

theorem Good.tall (h : Good z) : B z - p ∈ ideal p (v z) := by
  rw [h.disk.B_sub]
  apply Ideal.mul_mem_right
  rw [teich_mem, h.exp, norm_pow_eq, h.disk.clip_norm]

open AG

theorem Disk.clip_step (h : Disk z) (n : ℤ) :
    clip (Cyc.step n z) = (pfrobEquiv (O p) p ^ n) (clip z) := by
  apply Subtype.ext
  rw [(h.step n).clip_val]
  exact (congrArg (Cyc.step n) h.clip_val.symm).trans
    (map_pfrobPow p n (O p).subtype (clip z)).symm

theorem Disk.E_step (h : Disk z) (n : ℤ) : E (Cyc.step n z) = (Witt.frob^n) (E z) := by
  rw [E, E, Witt.frob_zpow_teichmuller, h.clip_step,
    map_add (pfrobEquiv (O p) p ^ n), map_one]

theorem Disk.geom_step (h : Disk z) (n : ℤ) :
    geom (Cyc.step n z) = (Witt.frob^n) (geom z) := by
  simp only [geom, h.E_step, map_sum, map_pow]

theorem Disk.tail_step (h : Disk z) (n : ℤ) :
    (tail (Cyc.step n z)).val = (Witt.frob^n) (tail z).val := by
  have he := h.geom_step n
  rw [(h.step n).tail_spec, h.tail_spec, map_add, map_mul, map_natCast,
    Witt.frob_zpow_teichmuller, map_pow (pfrobEquiv (O p) p ^ n), h.clip_step] at he
  exact mul_left_cancel₀ (WittVector.p_nonzero _ _) (add_left_cancel he)

theorem Disk.B_step (h : Disk z) (n : ℤ) : B (Cyc.step n z) = (Witt.frob^n) (B z) := by
  apply (tail (Cyc.step n z)).isUnit.mul_left_inj.mp
  rw [B_mul, h.tail_step, ← map_mul, B_mul, h.geom_step]

variable (p)

theorem E_base_zero : E (base p 0) = WittVector.teichmuller p (Tilt.epsRoot p) := by
  rw [E]
  apply congrArg
  apply Subtype.ext
  change 1 + (clip _).val = _
  rw [(good_base p 0).disk.clip_val, base, step_zero, add_sub_cancel]

theorem geom_base (k : ℤ) : geom (base p k) = (Witt.frob ^ k) (Ainf.xi p) := by
  have he := (good_base p 0).disk.geom_step k
  rw [step_base, add_zero] at he
  rw [he, geom, E_base_zero]
  rfl

end OAI.NumberTheory.Langlands.Cyc
end
end

/-! Contact is an ultrametric. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

variable {p : ℕ} [Fact p.Prime] {z t w : K p} {q r : ℝ}

theorem Contact.of_sub (h : B z - B t ∈ ideal p q) : Contact q z t :=
  ⟨1, by simpa using h⟩

theorem Contact.refl (q : ℝ) (z : K p) : Contact q z z := .of_sub (by simp)

theorem Contact.mono (h : Contact q z t) (hr : r ≤ q) : Contact r z t :=
  h.imp (fun _ hu => ideal_anti hr hu)

theorem Contact.trans (h : Contact q z t) (h' : Contact q t w) : Contact q z w := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨u*v, ?_⟩
  rw [Units.val_mul, mul_assoc, ← sub_add_sub_cancel (B z) (u.val * B t), ← mul_sub]
  exact Ideal.add_mem _ hu (Ideal.mul_mem_left _ _ hv)

theorem Contact.symm (h : Contact q z t) : Contact q t z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  simpa [mul_sub] using Ideal.mul_mem_left (ideal p q) u⁻¹.val
    ((sub_mem_comm_iff ..).mp hu)

/-- Depth threshold. -/
def Tall (q : ℝ) (z : K p) : Prop := B z - p ∈ ideal p q

theorem Tall.mono (h : Tall q z) (hr : r ≤ q) : Tall r z := ideal_anti hr h

theorem Tall.zero : Tall q (0 : K p) := by simp [Tall]

theorem Good.tall_v (h : Good z) : Tall (v z) z := h.tall

theorem Tall.sub (h : Tall q z) (h' : Tall q t) : B z - B t ∈ ideal p q := by
  simpa only [sub_sub_sub_cancel_right] using Ideal.sub_mem (ideal p q) h h'

theorem Tall.contact (h : Tall q z) (h' : Tall q t) : Contact q z t :=
  .of_sub (h.sub h')

theorem Tall.center (h : Tall q z) : Contact q z 0 := h.contact .zero

theorem Good.contact (hz : Good z) (ht : Good t) : Contact (min (v z) (v t)) z t :=
  (hz.tall_v.mono (min_le_left ..)).contact (ht.tall_v.mono (min_le_right ..))

theorem Disk.exists_tall (h : Disk z) : ∃ q > 0, Tall q z := by
  obtain rfl | hn := eq_or_ne z 0
  · exact ⟨_, zero_lt_one, .zero⟩
  · have hg : Good z := ⟨h, hn⟩
    exact ⟨_, hg.vpos, hg.tall_v⟩

theorem Contact.le_v_center (h : Contact q z 0) (hz : Good z) : q ≤ v z := by
  obtain ⟨u, hu⟩ := h
  have hc := Witt.mem_bracket.mp hu 0
  rw [WittVector.digit_zero_eq, Deep, pRad_log] at hc
  change ‖WittVector.constantCoeff (B z - u.val * B 0)‖ ≤ _ at hc
  rw [map_sub, map_mul, B_zero, map_natCast, CharP.cast_eq_zero, mul_zero,
    sub_zero, WittVector.constantCoeff_apply, hz.disk.coeff_norm,
    ← hz.exp, Real.exp_le_exp, neg_le_neg_iff] at hc
  exact hc

theorem Contact.tall_center (h : Contact q z 0) (hz : Disk z) : Tall q z := by
  obtain rfl | hn := eq_or_ne z 0
  · exact .zero
  · have hg : Good z := ⟨hz, hn⟩
    exact hg.tall_v.mono (h.le_v_center hg)

theorem Contact.tall (h : Contact q z t) (hz : Disk z) (ht : Tall q t) :
    Tall q z := (h.trans ht.center).tall_center hz

theorem Contact.le_v (h : Contact q z t) (hz : Good z) (ht : Tall q t) :
    q ≤ v z := (h.trans ht.center).le_v_center hz

theorem Good.tall_iff (h : Good z) : Tall q z ↔ q ≤ v z :=
  ⟨fun hd => hd.center.le_v_center h, fun hq => h.tall_v.mono hq⟩

theorem Contact.v_le (h : Contact q z t) (hz : Good z) (ht : Good t) :
    min q (v t) ≤ v z :=
  (h.mono (min_le_left ..)).le_v hz (ht.tall_v.mono (min_le_right ..))

theorem Contact.match (h : Contact q z t) (hz : Good z) (ht : Disk t)
    (hq : v z < q) : Good t ∧ v z = v t := by
  obtain rfl | hn := eq_or_ne t 0
  · exact (hq.not_ge (h.le_v_center hz)).elim
  · have hg : Good t := ⟨ht, hn⟩
    refine ⟨hg, le_antisymm ?_ ?_⟩
    · simpa only [min_eq_right hq.le] using h.symm.v_le hg hz
    · exact (min_le_iff.mp (h.v_le hz hg)).resolve_left hq.not_ge

private theorem coeff_close (hz : Tall q z) (ht : Tall q t)
    {u : AinfC p} (hu : B z - u * B t ∈ ideal p q) : u - 1 ∈ ideal p q := by
  apply Witt.p_mul_mem_bracket.mp
  rw [mul_comm, sub_mul, one_mul, ← sub_sub_sub_cancel_right (u*p) p (u*B t), ← mul_sub]
  refine Ideal.sub_mem _ (Ideal.mul_mem_left _ _
    ((sub_mem_comm_iff ..).mp ht)) ?_
  rw [← sub_add_sub_cancel (p : AinfC p) (B z)]
  exact Ideal.add_mem _ ((sub_mem_comm_iff ..).mp hz) hu

theorem Contact.unit (h : Contact q z t) (hz : Tall r z) (ht : Tall r t) :
    ∃ u : (AinfC p)ˣ, B z - u.val * B t ∈ ideal p q ∧ u.val - 1 ∈ ideal p r := by
  rcases le_total r q with hq | hq
  · obtain ⟨u, hu⟩ := h
    exact ⟨u, hu, coeff_close hz ht (ideal_anti hq hu)⟩
  · refine ⟨1, ?_, by simp⟩
    simpa using ideal_anti hq (hz.sub ht)

theorem Contact.of_mod (hz : Disk z) (ht : Disk t) {u : AinfC p}
    (hu : B z - u * B t ∈ ideal p q) : Contact q z t := by
  obtain ⟨a, ha, hz'⟩ := hz.exists_tall
  obtain ⟨b, hb, ht'⟩ := ht.exists_tall
  let d := min a b
  have hz'' : Tall d z := hz'.mono (min_le_left ..)
  have ht'' : Tall d t := ht'.mono (min_le_right ..)
  rcases le_total q d with hq | hq
  · exact (hz''.contact ht'').mono hq
  have hm := Witt.mem_bracket.mp (coeff_close hz'' ht'' (ideal_anti hq hu)) 0
  rw [WittVector.digit_zero_eq, Deep, pRad_log] at hm
  have hc : ‖(u.coeff 0 - 1)‖ < 1 := by
    have he := congrArg norm (map_sub WittVector.constantCoeff u 1)
    rw [map_one] at he
    exact (he.symm.trans_le hm).trans_lt (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (lt_min ha hb)))
  have he := unitBall.residue_eq_zero.mpr hc
  rw [map_sub, map_one, sub_eq_zero] at he
  have hunit := (WittVector.isUnit_iff_coeff_zero u).mpr
    (unitBall.isUnit_iff.mpr (norm_unit he))
  exact ⟨hunit.unit, hu⟩

end OAI.NumberTheory.Langlands.Cyc
