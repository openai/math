module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Curtain
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.Scalar
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

namespace Actuator

section

open SymbolAlgebra Banner

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable {b : Banner I J} {i : Fin (J + 1)} {f g : Z I → 𝓡}

/-- Add a multiple of another voice, via the banner algebra. -/
lemma mix (h : b.OK) (hf : b.Voice i f) (hg : b.Voice i g) (a : 𝓡) :
    b.Voice i (fun y => f y + a * g y) := by
  obtain ⟨pf, cf, mf⟩ := h.fits.voice 1 hf
  obtain ⟨pg, cg, mg⟩ := h.fits.voice 1 hg
  let x := b.player.printZ f + a • b.player.printZ g
  have e : ∀ p ∈ b.player.S, x (b.player.here p) = f p.2 + a * g p.2 := by
    intro p hp
    rw [A.add_apply, A.smul_apply, h.fits.printZ hf.toNice hp, h.fits.printZ hg.toNice hp]
  refine h.fits.voice_of_eq (d := 1) (h.fits.nice_of_eq (fun _ => le_rfl) x e) x e
    (Score.pref_add pf ?_) (Score.Seal.add cf ?_) ?_
  · rw [Algebra.smul_def]
    exact Score.pref_mul (Score.pref_const _ _ _) pg
  · rw [Algebra.smul_def]
    exact Score.Seal.mul _ cg
  · rw [map_add, mf, zero_add, Algebra.smul_def, Score.avg_mul, mg, mul_zero]
    exact Score.slow_iff.mpr (fun _ _ => A.indep_const _ _)

end

variable [Scale]

open Asymptotic.Prism

def last (i : Fin 17) : 𝓡 := if i = 16 then 1 else 0

/-- Amend the final voice. -/
def amend (f : Songs) (m : XA → 𝓡) (a : 𝓡) : Songs :=
  ⟨f.π, fun i y => f.m i y + a * (last i * m y)⟩

lemma amend_zero (f m) : amend f m 0 = f := by simp [amend]

variable [p : Params] [Room] [Stage] [Gates]

def bump (f : Songs) (m : XA → 𝓡) (z : 𝓡) :=
  amend f m (z * sparkPrice⁻¹)

lemma receipt [Closet] (f m) : Warm.letter sparkPrice (load ∘ bump f m) = spark m := by
  funext y
  have e (z) : (load (bump f m z)).potential y =
      (load f).potential y + z * (sparkPrice⁻¹ * spark m y) := by
    simp only [load, Warm.potential, Banner.total, Banner.chord, spark, bump, amend]
    by_cases hy : y ∈ (flag false).S
    swap
    · simp only [indicator_of_notMem hy, mul_zero, add_zero]
    simp only [indicator_of_mem hy]
    rw [add_assoc (f.π _), add_right_inj, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem 16 (by decide), show last 16 = 1 by rfl]
    · rw [show (flag false).ell (16 : Fin 17).castSucc = Master.ell 16 from rfl]
      ring
    · intro i _ ne
      simp [last, ne]
  change sparkPrice * deriv (fun z => (load (bump f m z)).potential y) 0 = _
  simp_rw [e]
  rw [((hasDerivAt_id' (0 : 𝓡)).mul_const _ |>.const_add _).deriv, one_mul, sparkPrice,
    mul_inv_cancel_left₀ (cpowN_pos _).ne']

wvariable Staffed Tuned HarmonicTransfer.FarApart

lemma at_bump {f} (h : Rainbow f) {m} (puls : Pulse m) {z : 𝓡} (hz : ‖z‖ < 1) :
    (load (bump (f (tau / slack)) m z)).Spool := by
  let b := tau / slack * cpowN 1
  let c := cpowN 1 * (z * sparkPrice⁻¹)
  -- Use the pricier family, evaluating strictly inside
  -- so the graded tame-launch criterion applies.
  suffices tint : Rainbow (fun x => amend (f (b * x)) m (x * c)) by
    have s := tint.spool (z := (cpowN 1)⁻¹) (by tfast)
    dsimp only [b, c] at s
    rw [mul_inv_cancel_right₀ (cpowN_pos _).ne', inv_mul_cancel_left₀ (cpowN_pos _).ne'] at s
    exact s
  have hb : ‖b‖ ≤ 1 := by tfast
  have scale (x : 𝓡) (hx : ‖x‖ < 1) : ‖b * x‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hx
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have a := h.opens _ (scale x hx)
    refine ⟨a.slow, a.loud.nonneg, ?_, ?_⟩
    · intro i hi
      by_cases e : i = 16
      · subst i
        simpa [amend, last] using mix (Tuned.heading false).fits.ok (a.loud.voices _ hi)
          puls.voice (x * c)
      · simpa [amend, last, e] using a.loud.voices i hi
    · intro i hi y hy
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (a.loud.bound i hi y hy) ?_)
      have hl : ‖last i‖ ≤ 1 := by unfold last; split <;> simp
      dsimp only [c]
      apply le_trans
      · exact norm_mul_le_of_le
          (norm_mul_le_of_le hx.le (norm_mul_le_of_le le_rfl (norm_mul_le_of_le hz.le le_rfl)))
          (norm_mul_le_of_le hl (puls.tiny _ hy))
      · tfast
  · intro x hx
    simpa only [amend, mul_zero] using h.fixed _ (scale x hx)
  · exact fun i y hy => ((h.plot i y hy).scale_any hb).add
      ((Disc.id.mul (.const c)).mul (.const (last i * m y)))
  · intro i y hy
    refine ((h.prism i y hy).scale hb).add (g := fun x ξ =>
      x * c * (last i * vary m y ξ)) ?_
    have band := ((Spectrum.single 1).mpr (puls.mono _ hy)).cmul (last i) |>.cmul c
    simpa only [pow_one, mul_assoc] using
      monomial (n := 1) band

lemma roll {f} (h : Rainbow f) {m} (puls : Pulse m) :
    Warm.Roll (load ∘ bump (f (tau / slack)) m) := by
  have s := fun z hz => at_bump h puls (z := z) hz
  have ord : Order (bump (f (tau / slack)) m) :=
    ⟨fun z hz => (s z hz).opens, fun _ _ => rfl, fun _ _ _ =>
      (Disc.const _).add ((Disc.id.mul (.const _)).mul (.const _))⟩
  exact ⟨s, ord.fixed, ord.plot, Staffed.recital ord⟩

end Actuator

open Actuator

public theorem actuateStep :
    WStep (HarmonicTransfer.FarApart Tuned Fair Success Gold Staffed) (: Actuate) := by
  filter_upwards
  intros
  refine ⟨fun {m} puls => ⟨_, roll (Fair.rainbow Success.here) puls, ?_, receipt _ _⟩⟩
  rw [Function.comp_apply, bump, zero_mul, amend_zero, seed_slack, Gold.snap_eq]
  rfl

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
