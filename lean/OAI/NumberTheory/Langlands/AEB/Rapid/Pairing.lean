module

public import OAI.NumberTheory.Langlands.AEB.API
public import OAI.NumberTheory.Langlands.AutVolume
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.LieTheory.Langlands.Deriv
import OAI.NumberTheory.Langlands.HilbRep.ASlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Pairing moderate functions with spectral cusps

Fix an Entry f and a cuspidal realization r of a centered UCusp. By the
spectral rapid decay estimates the integrand of our pairing is bounded;
the pairing is well-defined and continuous in the test vector on each
level. We give the estimate also for right translates of f, and the
pairing identity under translation. For archimedean differentiation,
if f is smooth and its derivative is an Entry, the pairing with that
derivative is given by applying minus the derivative on the test side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Rapid

open _root_.MeasureTheory Filter Topology MGL
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

variable (π : UCusp F n) (r : CuspRealization π.rep) {f : MGL n (Adele F) → ℂ} (hf : Entry f)
include hf

lemma quotient_bound {d : ℕ} {C : ℝ}
    (hc : 0 < C) (h : ∀ g, ‖f g‖ ≤ C * height g ^ d)
    (g x : G) :
    ‖f (g * x)‖ ≤ C * (qheight (centered g)) ^ d * (height x) ^ d := by
  have he : qheight (centered g) ∈
      closure (Set.range fun γ => height (rat γ * centered g)) :=
    csInf_mem_closure (Set.range_nonempty _) ⟨1, by
      rintro _ ⟨_, rfl⟩; exact one_le_height _⟩
  have cl : IsClosed {t | ‖f (g * x)‖ ≤ C * t ^ d * (height x) ^ d} :=
    isClosed_le continuous_const ((continuous_const.mul
      (continuous_id.pow d)).mul continuous_const)
  refine closure_minimal ?_ cl he
  rintro _ ⟨γ, rfl⟩
  apply Set.mem_ofPred.mpr
  have eq : f ((rat γ * centered g) * x) = f (g * x) := by
    rw [centered_apply, mul_assoc, hf.rational, mul_assoc, hf.split_inv]
  rw [← eq, mul_assoc C, ← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_pos _).le (height_mul_le ..) d) hc.le)

lemma continuous_shift (v : π.rep.ASmooth) (x : G) :
    Continuous (fun g => conj (f (g * x)) * r.form v g) :=
  (Complex.continuous_conj.comp (hf.continuous.comp (continuous_id.mul continuous_const))).mul
    (r.continuous v)

variable [NeZero n]

lemma shift (hc : π.Centered) (x : G) (v : π.rep.ASmooth) :
    pair r (right x f) v = pair r f (π.rep.aρ x⁻¹ v) := by
  have he := (autoMeasure_right (continuous_shift π r hf v x).stronglyMeasurable
    (fun γ g => by rw [mul_assoc, hf.rational, r.rational])
    (fun t g => by rw [mul_assoc, hf.split_inv, r.split_inv hc]) x⁻¹).integral_eq
  simpa only [inv_mul_cancel_right, r.form_mul] using! he.symm

variable [CuspDecay]

lemma uniform {d : ℕ} {C : ℝ} (hc : 0 < C) (h : ∀ g, ‖f g‖ ≤ C * height g ^ d)
    {m : ℕ} (hm : 0 < m) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ v ∈ π.rep.aLevel m, ∀ g x,
      ‖conj (f (g * x)) * r.form v g‖ ≤ B * π.rep.aSemi D v * (height x) ^ d := by
  obtain ⟨D, b, hb, h'⟩ := CuspDecay.rapid _ π.unitary r.cusp d hm
  refine ⟨D, C * b, mul_pos hc hb, fun v hv g x => ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (quotient_bound hf hc h g x) (norm_nonneg _)
    _ = C * (‖r.form v g‖ * (qheight (centered g)) ^ d) * (height x) ^ d := by ring
    _ ≤ _ := by
      rw [mul_assoc C b]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h' v hv g) hc.le)
        (pow_nonneg (height_pos _).le _)

lemma shift_bound {d : ℕ} {C : ℝ} (hc : 0 < C) (h : ∀ g, ‖f g‖ ≤ C * height g ^ d)
    (v : π.rep.ASmooth) :
    ∃ B, ∀ g x, ‖conj (f (g * x)) * r.form v g‖ ≤ B * (height x) ^ d := by
  obtain ⟨m, hm, hv⟩ := π.rep.exists_level v
  obtain ⟨_, _, _, h'⟩ := uniform π r hf hc h hm
  exact ⟨_, h' v hv⟩

variable [HasFiniteVolume]

lemma integrable_shift (v : π.rep.ASmooth) (x : G) :
    Integrable (fun g => conj (f (g * x)) * r.form v g) (autoMeasure n F) := by
  obtain ⟨_, _, hc, h⟩ := hf.growth
  obtain ⟨_, h'⟩ := shift_bound π r hf hc h v
  exact .of_bound (continuous_shift π r hf v x).aestronglyMeasurable _ (.of_forall (h' · x))

lemma integrable_pair (v : π.rep.ASmooth) :
    Integrable (fun g => conj (f g) * r.form v g) (autoMeasure n F) := by
  simpa only [mul_one] using integrable_shift π r hf v 1

lemma at_level {m : ℕ} (hm : 0 < m) :
    ∃ L : π.rep.aLevel m →L[ℂ] ℂ, ∀ v, L v = pair r f v.1 := by
  let p : π.rep.aLevel m →ₗ[ℂ] ℂ :=
    { toFun := fun v => pair r f v.1
      map_add' := fun v w => by
        simp only [pair, Submodule.coe_add, map_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_pair π r hf _) (integrable_pair π r hf _)
      map_smul' := fun a v => by
        simp only [pair, Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply,
          mul_smul_comm, integral_smul, RingHom.id_apply] }
  refine ⟨⟨p, continuous_of_continuousAt_zero p ?_⟩, fun _ => rfl⟩
  obtain ⟨_, _, hc, h⟩ := hf.growth
  obtain ⟨D, B, _, h'⟩ := uniform π r hf hc h hm
  let b (v : π.rep.aLevel m) :=
    B * π.rep.aSemi D v.1 * (autoMeasure n F).real Set.univ
  have cb : Continuous b := (continuous_const.mul
    ((π.rep.continuous_aSemi D).comp continuous_subtype_val)).mul continuous_const
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm (a := b) (fun v => ?_) (by simpa [b] using cb.tendsto 0)
  refine norm_integral_le_of_norm_le_const (.of_forall fun g => ?_)
  simpa using h' v.1 v.2 g 1

open LieAlg

variable (X : LieAlg (ArchGL n F))
local notation "e" => fun t : ℝ => ofArch (exp (t • X))

omit hf [NeZero n] [CuspDecay] [HasFiniteVolume] in
private lemma deriv_shift (hs : ArchSmooth f) (g : G) (t : ℝ) :
    HasDerivAt (fun t => f (g * e t)) (D X f (g * e t)) t := by
  have h := ((hs (g * e t)).isCAt 1).hasDerivAt (by simp) X
  rw [← sub_self t] at h
  simpa only [D, one_mul, mul_assoc, ← map_mul, ← exp_add_smul, add_sub_cancel] using!
    h.comp_sub_const t t

private lemma deriv_pairing (hs : ArchSmooth f) (hd : Entry (D X f)) (v : π.rep.ASmooth) :
    HasDerivAt (fun t => pair r (right (e t) f) v) (pair r (D X f) v) 0 := by
  obtain ⟨d, _, hc, h⟩ := hd.growth
  obtain ⟨B, hB⟩ := shift_bound π r hd hc h v
  have cont : Continuous (fun t => B * height (e t) ^ d) :=
    continuous_const.mul ((continuous_height.comp (continuous_ofArch.comp
      (continuous_exp.comp (continuous_id.smul continuous_const)))).pow d)
  obtain ⟨s, sk, s0⟩ := exists_compact_mem_nhds (0 : ℝ)
  obtain ⟨b, hb⟩ := (sk.image cont).bddAbove
  let f' (t) (g) := conj (D X f (g * e t)) * r.form v g
  rw [show pair r (D X f) v = ∫ g, f' 0 g ∂autoMeasure n F by simp [pair, f']]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t g => conj (f (g * e t)) * r.form v g) (F' := f') s0
    (.of_forall fun _ => (integrable_shift π r hf v _).aestronglyMeasurable)
    (integrable_shift π r hf v _)
    (integrable_shift π r hd v _).aestronglyMeasurable
    (.of_forall fun g t ht => (hB g _).trans (hb ⟨t, ht, rfl⟩))
    (integrable_const b)
    (.of_forall fun g t _ => (deriv_shift X hs g t).star.mul_const _)).2

private lemma deriv_test_level {m : ℕ} (hm : 0 < m) (v : π.rep.aLevel m) :
    HasDerivAt (fun t => pair r f (π.rep.aρ (e t) v.1))
      (pair r f (π.rep.adρ X v.1)) 0 := by
  obtain ⟨L, h⟩ := at_level π r hf hm
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have t := (L.continuous.tendsto _).comp (π.rep.tendsto_adρLevel X v)
  simp_rw [Function.comp_def, L.map_smul_of_tower, map_sub, h,
    HilbRep.val_adρLevel, HilbRep.val_archLevel] at t
  simpa only [zero_add, zero_smul, exp_zero, map_one ofArch, HilbRep.aρ_one] using t

lemma derivative (hc : π.Centered) (hs : ArchSmooth f) (hd : Entry (D X f))
    (v : π.rep.ASmooth) :
    pair r (D X f) v = -pair r f (π.rep.adρ X v) := by
  obtain ⟨_, hm, hv⟩ := π.rep.exists_level v
  apply (deriv_pairing π r hf X hs hd v).unique
  simp_rw [shift π r hf hc]
  have h : HasDerivAt (fun t => pair r f (π.rep.aρ (e t) v))
      (pair r f (π.rep.adρ X v)) (-0) := by
    rw [neg_zero]
    exact deriv_test_level π r hf X hm ⟨v, hv⟩
  simpa only [Function.comp_def, neg_smul, exp_neg, map_inv, one_smul] using
    (h.scomp 0 (hasDerivAt_id' (0 : ℝ)).neg)

end OAI.NumberTheory.Langlands.AEB.Rapid
