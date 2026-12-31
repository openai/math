module

public import OAI.NumberTheory.Langlands.AEB.Rapid.Envelope
public import OAI.NumberTheory.Langlands.AEB.Rapid.Budget
public import OAI.NumberTheory.Langlands.AEB.API
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.AEB.Rapid.Pairing
import OAI.NumberTheory.Langlands.RealizationBasic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Passing periods and pairings through the smoothing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Rapid

open _root_.MeasureTheory Filter Topology MGL
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

local notation "H" => Lp ℂ 2 (adelHaar n F)

variable {f : MGL n (Adele F) → ℂ}

section Periods

variable [HaveUnipotentDHaar F]

lemma period (hf : Entry f) (a b) (h : a + b = n) (g : G) :
    Integrable (fun u => f (u.val * g)) ((Blocks.bin a b h).unipotentDHaar F) := by
  refine ((Blocks.bin a b h).isPeriod_unipotent F).integrable
    (hf.continuous.comp (continuous_subtype_val.mul continuous_const)) ?_
  rintro _ ⟨γ, rfl⟩ u
  change f ((rat γ.val * u.val) * g) = _
  rw [mul_assoc, hf.rational]

lemma sub_entry {f' : G → ℂ} (hf : Entry f) (hf' : Entry f') : Entry (f - f') where
  continuous := hf.continuous.sub hf'.continuous
  rational γ g := congrArg₂ (fun z z' : ℂ => z - z') (hf.rational γ g) (hf'.rational γ g)
  split_inv t g := congrArg₂ (fun z z' : ℂ => z - z') (hf.split_inv t g) (hf'.split_inv t g)
  cusp a b h ha hb g := by
    rw [show f - f' = fun g => f g - f' g from rfl,
      integral_sub (period hf a b h g) (period hf' a b h g),
      hf.cusp a b h ha hb, hf'.cusp a b h ha hb, sub_self]
  level := by
    filter_upwards [hf.level, hf'.level] with k h h'
    rw [map_sub, h, h']
  growth := by
    obtain ⟨d, C, p, h⟩ := hf.growth
    obtain ⟨d', C', p', h'⟩ := hf'.growth
    refine ⟨max d d', C + C', add_pos p p', fun g => ?_⟩
    rw [add_mul]
    refine (norm_sub_le ..).trans ((add_le_add (h g) (h' g)).trans ?_)
    have := one_le_height g
    gcongr
    · exact le_max_left ..
    · exact le_max_right ..

lemma Envelope.cusp {p : Weight G} (E : Envelope (adelHaar n F) f p) (hf : Entry f)
    (v : H) : IsCuspidal (E.tune v) := by
  intro a b h ha hb g
  have hp := (Blocks.bin a b h).isPeriod_unipotent F
  have := hp.prob
  obtain ⟨s, sk, reps⟩ := hp.reps
  obtain ⟨B, hB⟩ := (sk.image (p.continuous.comp
    (continuous_subtype_val.mul (continuous_const (y := g))))).bddAbove
  have bound : ∃ C, ∀ (u : (Blocks.bin a b h).unipotent (Adele F)) x,
      ‖1 * f (u.val * g * x)‖ ≤ C * p x := by
    refine ⟨E.C * B, fun u x => ?_⟩
    obtain ⟨z, ⟨γ, hz⟩, hu⟩ := reps u
    have eq : f ((z * u).val * g * x) = f (u.val * g * x) := by
      rw [← hz]
      change f (rat γ.val * u.val * g * x) = _
      rw [mul_assoc (rat _), mul_assoc (rat _), hf.rational]
    rw [one_mul, ← eq, mul_assoc E.C]
    refine (E.bound _).trans (mul_le_mul_of_nonneg_left ((p.mul ..).trans ?_) E.pos.le)
    exact mul_le_mul_of_nonneg_right (hB ⟨_, hu, rfl⟩) (p.pos _).le
  simpa only [Pi.mul_apply, one_mul, mul_assoc, hf.cusp a b h ha hb, zero_mul, integral_zero] using
    E.swap (ν := (Blocks.bin a b h).unipotentDHaar F)
      (continuous_subtype_val.mul (continuous_const (y := g))).measurable
      (measurable_const (a := (1 : ℂ))) bound v

end Periods

namespace Envelope

variable {d : ℕ}
variable (E : Envelope (adelHaar n F) f (cost d))

def op (v : H) (π : UCusp F n) (x : π.rep) : π.rep :=
  ∫ g, E.kernel v g • π.rep.ρ g x ∂adelHaar n F

lemma op_zero (v : H) (π : UCusp F n) : E.op v π 0 = 0 := by
  simp [op]

lemma integrable_op (v : H) (π : UCusp F n) (x : π.rep) :
    Integrable (fun g => E.kernel v g • π.rep.ρ g x) (adelHaar n F) := by
  have h := E.integrable_kernel v
  exact (h.norm.mul_const ‖x‖).mono'
    (h.aestronglyMeasurable.smul (π.rep.continuous_ρ x).aestronglyMeasurable)
    (.of_forall fun g => by rw [norm_smul, π.unitary])

lemma natural (v : H) (π σ : UCusp F n) (T : π.rep →L[ℂ] σ.rep)
    (ht : π.rep.Intertwines σ.rep T) (x : π.rep) :
    T (E.op v π x) = E.op v σ (T x) := by
  rw [op, ← T.integral_comp_comm (E.integrable_op v π x)]
  unfold HilbRep.Intertwines at ht
  simp_rw [map_smul, ht]
  rfl

private lemma adjoint (π : UCusp F n) (r : CuspRealization π.rep) (w : π.rep.ASmooth) :
    conj (pair r f w) = ∫ g, conj (r.form w g) * f g ∂autoMeasure n F := by
  simp only [pair, ← integral_conj, map_mul, starRingEnd_self_apply, mul_comm]

variable [NeZero n] [HasFiniteVolume] [CuspDecay]

lemma represents (hf : Entry f) (v : H) (π : UCusp F n) (hc : π.Centered)
    (r : CuspRealization π.rep) (x : π.rep) (hx : Represents r f x) :
    Represents r (E.tune v) (E.op v π x) := by
  intro w
  obtain ⟨B, hb⟩ := shift_bound π r hf (d := d) E.pos E.bound w
  apply (starRingEnd ℂ).injective
  rw [adjoint π, inner_conj_symm, op, ← integral_inner (E.integrable_op v π x)]
  refine (E.swap (ν := autoMeasure n F) (r := fun g => g) measurable_id
    (a := fun g => conj (r.form w g))
    (Complex.continuous_conj.comp (r.continuous w)).measurable
    ⟨B, fun g z => ?_⟩ v).trans ?_
  · rw [norm_mul, RCLike.norm_conj, mul_comm]
    simpa only [norm_mul, RCLike.norm_conj] using! hb g z
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have he := adjoint (f := right z f) π r w
    rw [shift π r hf hc, hx, HilbRep.aVal_aρ, ← π.unitary.inner_left, inner_conj_symm] at he
    dsimp only
    rw [inner_smul_right, he, mul_comm]
    rfl

end Envelope

end OAI.NumberTheory.Langlands.AEB.Rapid
