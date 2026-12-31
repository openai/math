module

public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rescaling a physical digit lattice

Change the octave radius by a positive factor. Used for ordinary
measurements in different drawers (Paper 1, realization).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Set Real MeasureTheory Filter

section Slide

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {U V : Shell p M} {a b c d t : ℝ}

/-- Move an octave to the right by `t`. -/
def octSlide (t : ℝ) (U : Shell p M) : Shell p M := fun u => U (u - t)

lemma octSlide_delta : octSlide t (delta a U) = delta (exp t * a) (octSlide t U) := by
  funext u
  simp only [octSlide, delta]
  rw [neg_sub, show t-u=t + -u by ring, exp_add]
  ring_nf

lemma octSlide_mem {u : ℝ} : u - t ∈ Ioc a b ↔ u ∈ Ioc (a+t) (b+t) :=
  and_congr (lt_sub_iff_add_lt) (sub_le_iff_le_add)

lemma BetweenOn.octSlide (h : BetweenOn c d U a b) (t : ℝ) :
    BetweenOn (exp t * c) (exp t * d) (octSlide t U) (a+t) (b+t) := by
  intro u hu
  unfold Digit.octSlide
  convert h (octSlide_mem.mpr hu) using 1 <;>
    rw [neg_sub, sub_eq_add_neg, exp_add] <;> ring

private lemma slide_mp :
    MeasurePreserving (· - t) (volume.restrict (Ioc (a+t) (b+t))) (volume.restrict (Ioc a b)) := by
  rw [← show (· - t) ⁻¹' Ioc a b = _ from Set.ext fun _ => octSlide_mem]
  exact (measurePreserving_sub_right volume t).restrict_preimage measurableSet_Ioc

lemma IsShellOn.octSlide (h : IsShellOn U a b) (t : ℝ) :
    IsShellOn (octSlide t U) (a+t) (b+t) where
  bounded := by obtain ⟨_,_,hb⟩ := h.bounded; exact ⟨_,_,hb.octSlide t⟩
  approx := by
    obtain ⟨V,hs,hv,ha⟩ := h.approx
    refine ⟨fun n => Digit.octSlide t (V n), ?_,
      fun n _ hu => hv n _ (octSlide_mem.mpr hu), slide_mp.quasiMeasurePreserving.ae ha⟩
    intro n
    refine (hs n).comp (g := (· - t)) (fun _ hu => octSlide_mem.mpr hu) (fun c => ?_)
    simpa only [sub_le_iff_le_add,mem_Iic] using
      (StepOn.mem_Iic (s := Ioc (a+t) (b+t)) (c+t))

lemma gapOn_octSlide (U V : Shell p M) (a b t : ℝ) :
    gapOn (octSlide t U) (octSlide t V) (a+t) (b+t) = exp t * gapOn U V a b := by
  unfold gapOn
  rw [← (slide_mp (a := a) (b := b) (t := t)).integral_comp, ← integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    change _ = exp t * (exp (u-t) * _)
    simp only [octSlide]
    rw [← mul_assoc, ← exp_add, show t+(u-t)=u by ring]
  · exact (Homeomorph.subRight t).measurableEmbedding

end Slide

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {U V : DShell p D} {a b t u : ℝ}

lemma FPeriodic.octSlide (h : FPeriodic U) (t : ℝ) : FPeriodic (octSlide t U) := by
  intro j u
  simp only [Digit.octSlide, sub_right_comm u _ t]
  exact h _ _

lemma FPeriodic.eq_period (h : FPeriodic U) (a : ℝ) : U = periodize a U := by
  funext u
  rw [periodize,unfoldFrom, ← h, ← self_sub_toIocDiv_zsmul, neg_smul]
  simp

lemma period_eq_of_same (h : EqOn U V (Ioc a (a+logP p))) :
    periodize a U = periodize a V := by
  funext u
  unfold periodize unfoldFrom
  rw [h (toIocMod_mem_Ioc ..)]

lemma FPeriodic.eq_of_same (hU : FPeriodic U) (hV : FPeriodic V)
    (h : EqOn U V (Ioc a (a+logP p))) : U = V := by
  rw [hU.eq_period a, hV.eq_period a]
  exact period_eq_of_same h

/-- Move the lattice data on the standard slit to the slit translated by `t`,
then periodize. -/
def rescale (t : ℝ) (U : DShell p D) : DShell p D :=
  periodize (-logP p + t) (octSlide t U)

omit [Fact p.Prime] in
private lemma slide_slit :
    u - t ∈ slit p ↔ u ∈ Ioc (-logP p + t) (-logP p + t + logP p) := by
  rw [slit,octSlide_mem, show -logP p + t + logP p = 0+t by ring]


lemma rescale_congr (h : EqOn U V (slit p)) : rescale t U = rescale t V :=
  period_eq_of_same (fun _ hu => h (slide_slit.mpr hu))

lemma FPeriodic.rescale (h : FPeriodic U) (t : ℝ) : rescale t U = Digit.octSlide t U :=
  ((h.octSlide t).eq_period _).symm

section

variable [PeriodFacts p D]

lemma fPeriodic_rescale : FPeriodic (rescale t U) :=
  fPeriodic_periodize _ _

lemma rescale_at (hu : u ∈ Ioc (-logP p + t) (-logP p + t + logP p)) :
    rescale t U u = U (u-t) :=
  periodize_eq hu

lemma rescale_periodize :
    rescale t (periodize a U) = periodize (a+t) (octSlide t U) := by
  rw [(fPeriodic_periodize _ _).rescale]
  refine ((fPeriodic_periodize _ _).octSlide t).eq_of_same (a := a+t)
    (fPeriodic_periodize _ _) (fun u hu => ?_)
  rw [periodize_eq hu]
  apply periodize_eq
  rw [octSlide_mem, add_right_comm a (logP p)]
  exact hu

lemma rescale_std : rescale t ((physical p D).std) = (physical p D).std :=
  fPeriodic_std.rescale t

lemma rescale_delta :
    rescale t (delta a U) = delta (exp t * a) (rescale t U) := by
  refine fPeriodic_rescale.eq_of_same (a := -logP p+t)
    (fPeriodic_rescale.delta _) (fun u hu => ?_)
  rw [rescale_at hu]
  unfold delta
  rw [rescale_at hu, neg_sub, sub_eq_add_neg,exp_add]
  ring_nf


lemma BetweenOn.rescale (h : BetweenOn a b U (-logP p) 0) (t : ℝ) :
    BetweenOn (exp t * a) (exp t * b) (rescale t U) (-logP p) 0 := by
  apply BetweenOn.periodize
  rw [show -logP p + t + logP p = 0+t by ring]
  exact h.octSlide t

lemma IsShellOn.rescale (h : IsShell U) (t : ℝ) :
    IsShell (rescale t U) := by
  apply IsShellOn.periodize
  rw [show -logP p + t + logP p = 0+t by ring]
  exact h.octSlide t

local notation "g" => physical p D

lemma gap_rescale (hU : IsShell U) (hV : IsShell V) (t : ℝ) :
    (g).gap (rescale t U) (rescale t V) = exp t * (g).gap U V := by
  have e : -logP p + t + logP p = 0+t := by ring
  calc
    _ = gapOn (octSlide t U) (octSlide t V) (-logP p + t) (-logP p + t + logP p) := by
      apply gap_periodize
      · rw [e]; exact hU.octSlide t
      · rw [e]; exact hV.octSlide t
    _ = _ := by rw [e, gapOn_octSlide]; rfl

end


variable [Finite D] [PPower p D] [PeriodAPI]

local notation "g" => physical p D

lemma cost_rescale (hU : IsShell U) (t : ℝ) :
    (g).cost (rescale t U) = exp t * (g).cost U := by
  have he := (g).valid_std
  unfold Geometry.cost
  rw [mul_sub, ← gap_rescale he hU, ← gap_rescale hU he, rescale_std]

lemma dSq_rescale (hU : IsShell U) (hV : IsShell V) (t : ℝ) :
    (g).dSq (rescale t U) (rescale t V) = exp t ^ 2 * (g).dSq U V := by
  unfold Geometry.dSq
  let f (a : ℝ) := (g).gap (delta a (rescale t U)) (rescale t V) +
    (g).gap (delta a (rescale t V)) (rescale t U)
  change 2 * ∫ a in Ioi (0 : ℝ), f a = _
  have h := integral_comp_mul_left_Ioi f 0 (exp_pos t)
  rw [mul_zero,smul_eq_mul,eq_inv_mul_iff_mul_eq₀ (exp_pos t).ne'] at h
  rw [← h, mul_left_comm _ 2, sq, mul_assoc]
  congr 2
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun a _ => ?_)
  dsimp only [f]
  rw [← rescale_delta, ← rescale_delta, gap_rescale (hU.delta a) hV,
    gap_rescale (hV.delta a) hU,mul_add]
  rfl

variable {E : Type} [AddCommGroup E] [Finite E] [PPower p E] {W : DShell p E}

lemma rescale_project (f : D →+ E) :
    rescale t (project f U) = project f (rescale t U) := by
  refine fPeriodic_rescale.eq_of_same (a := -logP p+t)
    (fPeriodic_rescale.project _) (fun u hu => ?_)
  rw [rescale_at hu]
  unfold project
  rw [rescale_at hu]

lemma rescale_direct :
    rescale t (direct U W) = direct (rescale t U) (rescale t W) := by
  refine fPeriodic_rescale.eq_of_same (a := -logP p+t)
    (fPeriodic_rescale.direct fPeriodic_rescale) (fun u hu => ?_)
  rw [rescale_at hu, direct_apply, direct_apply,rescale_at hu,rescale_at hu]

end OAI.NumberTheory.Langlands.Digit
