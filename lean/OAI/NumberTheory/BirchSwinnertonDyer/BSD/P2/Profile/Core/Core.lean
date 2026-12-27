module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inflate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DivArray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult

/-!
# Proofs for the core spectral energy API
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Core

open P1 Common
open scoped Matrix Matrix.Norms.Frobenius

variable {p q : Profile} {F K : Level}

/-! ### Change of level -/

private def term (p : Profile) (F : Level) (r : Irr F.G) (y : ℝ) : ℝ :=
  (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2

private def infl (h : F ≤ K) : Irr F.G → Irr K.G :=
  Irr.inflate (Level.restr h) (Level.surjective_restr h)

private lemma signal_infl (hp : p.AtLevel F) (h : F ≤ K) :
    p.signalDown K = p.signalDown F ∘ (Level.restr h) := by
  funext g t
  exact congrArg _ (hp.down_restrTime h ⟨t,g⟩).symm

private lemma term_infl (hp : p.AtLevel F) (h : F ≤ K) (r : Irr F.G) (y : ℝ) :
    term p K (infl h r) y = term p F r y := by
  rw [term, term, infl, mult_inflate _ _ (Level.incl h) (Level.incl_restr h),
    matrix_norm_sq, matrix_norm_sq, Profile.fourier, Profile.fourier, signal_infl hp h]
  let f := fun g ↦ laplace (fun t ↦ p.signalDown F g t) (center y - 1/2)
  exact congrArg (fun x : ℂ ↦ (mult r y : ℝ) * x.re)
    (Irr.pairing_inflate _ (Level.surjective_restr h) r f f)

private lemma term_new (hp : p.AtLevel F) (h : F ≤ K) {r : Irr K.G}
    (hr : r ∉ Set.range (infl h)) (y : ℝ) :
    term p K r y = 0 := by
  let f := fun g ↦ laplace (fun t ↦ p.signalDown F g t) (center y - 1/2)
  rw [term, Profile.fourier, signal_infl hp h]
  change _ * ‖r.fourier (f ∘ Level.restr h)‖ ^ 2 = 0
  simp [Irr.fourier_new _ _ f hr]

private lemma spectralEnergy_infl (hp : p.AtLevel F) (h : F ≤ K) :
    spectralEnergy F (p.signalDown F) = spectralEnergy K (p.signalDown K) := by
  change (∑ r, ∑' y, term p F r y) / 2 = (∑ r, ∑' y, term p K r y) / 2
  congr 1
  apply Fintype.sum_of_injective (infl h) (Irr.inflate_injective _ _)
  · intro r hr
    simp [term_new hp h hr]
  · intro r
    simp [term_infl hp h]

private lemma null_infl (hp : p.AtLevel F) (h : F ≤ K) :
    (∀ r y, term p F r y = 0) ↔ (∀ r y, term p K r y = 0) := by
  constructor
  · intro t r y
    by_cases hr : r ∈ Set.range (infl h)
    · obtain ⟨s,rfl⟩ := hr
      rw [term_infl hp h, t]
    · exact term_new hp h hr y
  · intro t r y
    rw [← term_infl hp h, t]

lemma energy_eq_spectral (hp : p.AtLevel F) :
    p.energy = spectralEnergy F (p.signalDown F) := by
  rw [energy_def]
  exact (spectralEnergy_infl p.level.choose_spec le_sup_left).trans
    (spectralEnergy_infl hp le_sup_right).symm

private lemma term_eq_zero (r : Irr F.G) (y : ℝ) :
    term p F r y = 0 ↔ (mult r y ≠ 0 → p.fourier F r y = 0) := by
  simp [term, imp_iff_not_or]

lemma isNull_iff (hp : p.AtLevel F) :
    p.IsNull ↔ ∀ r y, mult r y ≠ 0 → p.fourier F r y = 0 := by
  simp only [isNull_def, ← term_eq_zero]
  exact (null_infl p.level.choose_spec le_sup_left).trans (null_infl hp le_sup_right).symm

/-! ### Fourier and symmetry -/

lemma fourier_add (p q : Profile) (F : Level) (r : Irr F.G) (y : ℝ) :
    (p+q).fourier F r y = p.fourier F r y + q.fourier F r y := by
  rw [Profile.fourier, signalDown_add]
  exact fourier_add_center r (p.integrable_balDown_slice F) (q.integrable_balDown_slice F) y

lemma fourier_smul (p : Profile) (F : Level) (r : Irr F.G) (y : ℝ) (a : ℝ) :
    (a • p).fourier F r y = a • p.fourier F r y := by
  rw [Profile.fourier, Profile.fourier, signalDown_smul, P1.fourier_smul]

lemma fourier_transpose (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) :
    p.transpose.fourier F r y = (p.fourier F r y)ᴴ := by
  have he : p.transpose.signalDown F = (fun g x ↦ p.signalDown F g⁻¹ (-x)) := by
    funext g x
    exact hp.balDown_transpose ⟨x, g⟩
  rw [Profile.fourier, Profile.fourier, he, P1.fourier_reflect]
  simp

private lemma shift_eq (r : Irr F.G) (f : F.G → ℝ → ℝ) (t : ℝ) (s : ℂ) :
    P1.fourier r (Real.exp (t / 2) • fun g x ↦ f g (x - t)) s =
      Complex.exp (s * t) • P1.fourier r f s := by
  rw [P1.fourier_smul, P1.fourier_shift, ← Complex.coe_smul, smul_smul,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf

lemma fourier_left (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) (z : TimeAxis) :
    (p.left z).fourier F r y =
      Complex.exp (center y * z.t) • (p.fourier F r y * r.matrix ((F.res z.g)⁻¹)) := by
  rw [Profile.fourier, Profile.fourier, ← P1.fourier_left, ← shift_eq]
  congr 1
  funext g x
  rw [Pi.smul_apply, Pi.smul_apply, sub_eq_add_neg, add_comm x]
  exact hp.balDown_left z ⟨x,g⟩

lemma fourier_right (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) (z : TimeAxis) :
    (p.right z).fourier F r y =
      Complex.exp (center y * z.t) • (r.matrix ((F.res z.g)⁻¹) * p.fourier F r y) := by
  rw [Profile.fourier, Profile.fourier, ← P1.fourier_right, ← shift_eq]
  congr 1
  funext g x
  rw [Pi.smul_apply, Pi.smul_apply, sub_eq_add_neg]
  exact hp.balDown_right z ⟨x,g⟩

/-! ### Packets and cross -/

private lemma signal_bv (hp : p.BV) (F : Level) : BVSignal (p.signalDown F) :=
  ⟨p.integrable_balDown_slice F, hp.balDown F⟩

lemma fourier_summable (hp : p.BV) (F : Level) (r : Irr F.G) :
    Summable (fun y : ℝ => (mult r y : ℝ) * ‖p.fourier F r y‖ ^ 2) := by
  simpa [DivIndex.coeff, signedOrder_center, Profile.fourier] using
    ((signal_bv hp F).packet_hasSum_norm.summable.prod_factor r).mul_right 2

private lemma energy_norm (hp : p.BV) (hpF : p.AtLevel F) :
    p.energy = ‖packet F (p.signalDown F)‖ ^ 2 := by
  rw [energy_eq_spectral hpF, (signal_bv hp F).packet_norm_of_mult]
  exact fun r y ↦ (signedOrder_center r y).symm

private lemma cross_inner (hp : p.BV) (hq : q.BV) (hpF : p.AtLevel F) (hqF : q.AtLevel F) :
    p.cross q = 2 * inner ℝ (packet F (p.signalDown F)) (packet F (q.signalDown F)) := by
  change (p+q).energy - p.energy - q.energy = _
  rw [energy_norm (hp.add hq) (hpF.add hqF), energy_norm hp hpF, energy_norm hq hqF,
    signalDown_add, (signal_bv hp F).packet_add (signal_bv hq F), norm_add_sq_real]
  ring

lemma cross_add_left {s : Profile} (hp : p.BV) (hq : q.BV) (hs : s.BV) :
    (p + q).cross s = p.cross s + q.cross s := by
  obtain ⟨F,hpF,hqF,hsF⟩ : ∃ F, p.AtLevel F ∧ q.AtLevel F ∧ s.AtLevel F := by
    obtain ⟨L,hpL,hqL⟩ := p.common_level q
    obtain ⟨M,hsM⟩ := s.level
    exact ⟨L ⊔ M,hpL.mono le_sup_left,hqL.mono le_sup_left,hsM.mono le_sup_right⟩
  rw [cross_inner (hp.add hq) hs (hpF.add hqF) hsF,
    cross_inner hp hs hpF hsF, cross_inner hq hs hqF hsF,
    signalDown_add, (signal_bv hp F).packet_add (signal_bv hq F), inner_add_left, mul_add]

lemma cross_smul_left (hp : p.BV) (hq : q.BV) (a : ℝ) :
    (a • p).cross q = a * p.cross q := by
  obtain ⟨F,hpF,hqF⟩ := p.common_level q
  rw [cross_inner (hp.smul a) hq (hpF.smul a) hqF, cross_inner hp hq hpF hqF,
    signalDown_smul, (signal_bv hp F).packet_smul, real_inner_smul_left, mul_left_comm]

lemma abs_cross_le (hp : p.BV) (hq : q.BV) :
    |p.cross q| ≤ 2 * √(p.energy) * √(q.energy) := by
  obtain ⟨F,hpF,hqF⟩ := p.common_level q
  rw [cross_inner hp hq hpF hqF, energy_norm hp hpF, energy_norm hq hqF,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Core
