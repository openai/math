module

public import OAI.NumberTheory.Langlands.AinfMap

import OAI.ArithmeticGeometry.Langlands.PadicAlg.PadicBall
import OAI.NumberTheory.Langlands.Tilt.Promotion
import OAI.NumberTheory.Langlands.Witt.Adic
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# The theta ideal

A kernel generator can be recognized modulo p, and remains one after base change,
even in the absence of perfectoidness.
-/

namespace OAI.NumberTheory.Langlands.Ainf

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ_[p] B]
  [IsUltrametricDist B] [NormOneClass B] [NormPowClass B] [CompleteSpace B]

@[expose] public section

lemma norm_theta_sub_le (x : Ainf p A) :
    ‖theta p A x - Tilt.sharpInt (x.coeff 0)‖ ≤ (p : ℝ)⁻¹ := by
  apply (PadicAlg.p_dvd _).mp
  simpa [WittVector.digit_zero_eq] using map_dvd (theta p A) (WittVector.dvd_sub_sum x 1)

lemma norm_coeff_le_of_theta_eq_zero {x : Ainf p A} (h : theta p A x = 0) :
    ‖x.coeff 0‖ ≤ (p : ℝ)⁻¹ := by
  have t := norm_theta_sub_le x
  rw [h, zero_sub, norm_neg] at t
  exact (Tilt.norm_sharp _).symm.le.trans t

lemma norm_theta_lt_one_iff (x : Ainf p A) :
    ‖theta p A x‖ < 1 ↔ ‖x.coeff 0‖ < 1 := by
  have h : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have t := (norm_theta_sub_le x).trans_lt h
  rw [← show ‖Tilt.sharpInt (x.coeff 0)‖ = ‖x.coeff 0‖ from Tilt.norm_sharp (x.coeff 0).val]
  constructor
  · intro hx
    rw [← sub_add_cancel (Tilt.sharpInt (x.coeff 0)) (theta p A x)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_sub_rev]) hx)
  · intro hx
    rw [← sub_add_cancel (theta p A x) (Tilt.sharpInt (x.coeff 0))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt t hx)

/-- In the kernel and generating it to the expected extent modulo p. -/
def Generator (ξ : Ainf p A) : Prop :=
  theta p A ξ = 0 ∧
    ∃ b : Tilt p A, (ξ.coeff 0).val * b = 1 ∧ ‖b‖ ≤ p

lemma Generator.map {ξ : Ainf p A} (hξ : Generator ξ) (f : A →+* B) (hf) :
    Generator (Ainf.map p f hf ξ) := by
  have hc : Continuous f := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simpa [dist_eq_norm] using hf (x-y)
  obtain ⟨h,b,hb,hb'⟩ := hξ
  refine ⟨by rw [theta_map, h, map_zero], Tilt.map p f hc b, ?_, ?_⟩
  · change Tilt.map p f hc (ξ.coeff 0).val * _ = 1
    rw [← map_mul, hb, map_one]
  · rw [← Tilt.norm_sharp, Tilt.sharp_map]
    exact (hf _).trans (by simpa using hb')

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

lemma Generator.map_algebra [NormedAlgebra K A] {ξ : Ainf p K} (hξ : Generator ξ) :
    Generator (algebraMap _ (Ainf p A) ξ) :=
  hξ.map (algebraMap K A) (fun _ => by rw [norm_algebraMap, norm_one, mul_one])

lemma generator_of_norm {ξ : Ainf p K}
    (h : theta p K ξ = 0) (h0 : ‖ξ.coeff 0‖ = (p : ℝ)⁻¹) : Generator ξ := by
  change ‖(ξ.coeff 0).val‖ = _ at h0
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨h, _, mul_inv_cancel₀ (norm_pos_iff.mp ?_), ?_⟩
  · rw [h0]; positivity
  · rw [norm_inv, h0, inv_inv]

variable {ξ : Ainf p A}

lemma Generator.coeff_dvd (hξ : Generator ξ) (x : unitBall (Tilt p A)) :
    ξ.coeff 0 ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) y.prop).trans
      (norm_coeff_le_of_theta_eq_zero hξ.1))
  · intro hx
    obtain ⟨_,b,hb,hb'⟩ := hξ
    have h : ‖b * x.val‖ ≤ 1 := by
      have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      exact (norm_mul_le _ _).trans ((mul_le_mul hb' hx (norm_nonneg _) hp.le).trans_eq
        (mul_inv_cancel₀ hp.ne'))
    exact ⟨⟨_, h⟩, Subtype.ext (show x.val = _ * (b * x.val) by rw [← mul_assoc, hb, one_mul])⟩

lemma Generator.regular_coeff (hξ : Generator ξ) : IsRegular (ξ.coeff 0) := by
  obtain ⟨_,b,hb,-⟩ := hξ
  have hu : IsUnit (ξ.coeff 0).val := isUnit_iff_dvd_one.mpr ⟨b,hb.symm⟩
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  exact fun _ _ h => Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val h))

lemma Generator.regular (hξ : Generator ξ) : IsRegular ξ :=
  Witt.regular_of_coeff hξ.regular_coeff

lemma Generator.theta_eq_zero (hξ : Generator ξ) (x : Ainf p A) :
    theta p A x = 0 ↔ ξ ∣ x := by
  apply Witt.map_eq_zero_of_coeff _ hξ.1 hξ.regular_coeff
  · rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
    have hu : IsUnit (p : A) := PadicAlg.p_isUnit
    exact fun _ _ h => Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val h))
  · exact fun _ h => (hξ.coeff_dvd _).mpr (norm_coeff_le_of_theta_eq_zero h)

lemma Generator.ker (hξ : Generator ξ) :
    RingHom.ker (theta p A) = Ideal.span {ξ} :=
  Ideal.ext fun x => (hξ.theta_eq_zero x).trans Ideal.mem_span_singleton.symm

lemma Generator.regular_of (hξ : Generator ξ) : IsRegular (Witt.Laurent.of ξ) := by
  rw [Commute.isRegular_iff (fun _ => mul_comm ..), isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  obtain ⟨n,-,y,e⟩ := x.exists_clear 0
  have hy : ξ * y = 0 :=
    Witt.Laurent.of_injective (by rw [map_mul, map_zero, ← e, ← mul_assoc, hx, zero_mul])
  rw [isLeftRegular_iff_right_eq_zero_of_mul.mp hξ.regular.left y hy, map_zero] at e
  exact (Witt.Laurent.isUnit_p.pow n).mul_left_eq_zero.mp e

lemma Generator.thetaQ_eq_zero (hξ : Generator ξ) (x : AinfQ p A) :
    thetaQ p A x = 0 ↔ Witt.Laurent.of ξ ∣ x := by
  constructor
  · intro hx
    obtain ⟨n,-,y,e⟩ := x.exists_clear 0
    have hy : theta p A y = 0 := by
      apply Subtype.ext
      rw [← thetaQ_of, ← e, map_mul, hx, zero_mul]
      rfl
    apply (Witt.Laurent.isUnit_p.pow n).dvd_mul_right.mp
    rw [e]
    exact map_dvd _ ((hξ.theta_eq_zero y).mp hy)
  · rintro ⟨y,rfl⟩
    rw [map_mul, thetaQ_of, hξ.1, Subring.coe_zero, zero_mul]

variable (p A) [Perfectoid p A]

lemma theta_surjective : Function.Surjective (theta p A) := by
  let I := Ideal.span {(p : Ainf p A)}
  have e : I.map (theta p A) = Ideal.span {(p : unitBall A)} := by
    rw [show I = Ideal.span {_} from rfl, Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsAdicComplete (I.map (theta p A)) (unitBall A) := by
    rw [e]
    exact PadicAlg.isAdicComplete_ball p A
  apply surjective_of_mk_map_comp_surjective (I := I)
  rw [e]
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,hy⟩ := Tilt.exists_sharp_approx p x
  exact ⟨WittVector.teichmuller p y, by
    rw [RingHom.comp_apply, theta_teichmuller, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      PadicAlg.p_dvd]; exact hy⟩

lemma thetaQ_surjective : Function.Surjective (thetaQ p A) := by
  intro x
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  have hx : ‖(p : A)^n * x‖ ≤ 1 := by
    rw [PadicAlg.norm_pow_mul, inv_pow]
    exact (inv_mul_le_one₀ (pow_pos (zero_lt_one.trans hp) _)).mpr hn.le
  obtain ⟨y,hy⟩ := theta_surjective p A ⟨_,hx⟩
  obtain ⟨z,hz⟩ : (p : AinfQ p A)^n ∣ Witt.Laurent.of y :=
    (Witt.Laurent.isUnit_p.pow n).dvd
  refine ⟨z, ((PadicAlg.p_isUnit (p := p)).pow n).mul_right_inj.mp ?_⟩
  rw [← map_natCast (thetaQ p A), ← map_pow, ← map_mul, ← hz, thetaQ_of, hy,
    map_pow, map_natCast]

lemma exists_generator : ∃ ξ : Ainf p A, Generator ξ := by
  obtain ⟨t,ht,ht'⟩ := Perfectoid.deep (p := p) (A := A)
  let a : unitBall (Tilt p A) := ⟨t, ht.trans_le (PadicAlg.pinv_lt_one p).le⟩
  have : (p : unitBall A) ∣ Tilt.sharpInt a :=
    (PadicAlg.p_dvd _).mpr ((Tilt.norm_sharp a.val).trans_le ht.le)
  obtain ⟨x,hx⟩ := this
  obtain ⟨y,rfl⟩ := theta_surjective p A x
  refine ⟨WittVector.teichmuller p a - p * y, ?_, ↑(t⁻¹), ?_, ht'.le⟩
  · rw [map_sub, theta_teichmuller, map_mul, map_natCast, hx, sub_self]
  · change (WittVector.constantCoeff (_ - _ * y)).val * _ = _
    rw [map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_zero,
      show WittVector.constantCoeff (WittVector.teichmuller p a) = a from
        WittVector.teichmuller_coeff_zero p a]
    exact t.mul_inv

end
end OAI.NumberTheory.Langlands.Ainf
