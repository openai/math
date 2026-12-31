module

public import OAI.MathematicalPhysics.Euler.WholeSpace.EmittingFlow
public import OAI.MathematicalPhysics.Euler.WholeSpace.CartesianFormulation
public import OAI.Analysis.Calculus.JointSpatial.HigherDerivatives
public import OAI.Analysis.Harmonic.SolidHarmonic.FieldJet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalPrescriptionAndEmission
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic

/-!
# Tracking a prescribed harmonic jet with one vortex layer

Linear reading and lifting of the coefficients preserve smooth dependence
on time. The change of jet norm costs a constant depending on the degree d.
We absorb that constant by asking for greater accuracy. It does not enter
the exponent for the cost of producing the flow.
-/

namespace OAI.MathematicalPhysics.Euler.WholeSpace

public section

open Filter Set Function
open Analysis.VectorCalculus Analysis.ODE.CompleteFlow Analysis.Calculus.JointSpatial
open Analysis.Harmonic Analysis.Harmonic.SolidHarmonic
open NavierStokes.HarmonicTransfer
open scoped ContDiff

theorem IsForcedFlowOn.movingJet_smooth {I : Set ℝ} {b p f} (h : IsForcedFlowOn I b p f)
    (d : ℕ) (v : Space) : ContDiffOn ℝ ∞ (movingJet d b v) I := by
  intro t ht
  have coords : ContDiffAt ℝ ∞ (fun z : ℝ × Space => (z.1, z.2 - z.1 • v)) (t, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul contDiffAt_const))
  have joint : ContDiffAt ℝ ∞ (fun z : ℝ × Space => b z.1 (z.2 - z.1 • v) + v) (t, 0) :=
    ((h.velocity t ht _).comp (t, 0) coords).add contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_iteratedFDeriv_snd (m := ∞) joint (k := i) (by simp)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)

variable {d k : ℕ} {p : ℝ → FieldJet 3 d} {a c A C : ℝ}

theorem canEmit_of_emits
    (hp : ContDiffOn ℝ ∞ p (Icc 0 1))
    (hj : ∀ t ∈ Icc (0 : ℝ) 1, IsHarmonicGradientJet (p t))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ C)
    (hA : (k.factorial : ℝ) * a ≤ A) (hC : (k.factorial : ℝ) * c ≤ C)
    (hjet : ‖VJet.toFieldJet d‖ * a ≤ A)
    (h : Emits (VJet.ofFieldJet d ∘ p) k c a) :
    CanEmit p k C A := by
  obtain ⟨b, pr, f, S, v, eq, en, _, layer, safe, Taylor, ode, force, track,
    radius, speed, vel, vort, maps⟩ := h
  have e := of_smoothFlow eq
  have smooth := e.movingJet_smooth d v
  let q := observed d b v
  have read (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      VJet.toFieldJet d (q t) = movingJet d b v t := by
    rw [VJet.toFieldJet_apply]
    exact funext fun i => Taylor t ht i (Nat.le_of_lt_succ i.isLt)
  have lift : EqOn q (VJet.ofFieldJet d ∘ movingJet d b v) (Icc 0 1) := by
    intro t ht
    rw [comp_apply, ← read t ht, VJet.ofFieldJet_toFieldJet]
  have sq : ContDiffOn ℝ ∞ q (Icc 0 1) :=
    ((VJet.ofFieldJet d).contDiff.comp_contDiffOn smooth).congr lift
  refine ⟨v, b, pr, f, fun t => curl (b t), S, flow b, ?_⟩
  refine ⟨e, energy_of_finiteEnergy en, fun _ _ _ => rfl, layer.compact, layer.shape,
    layer.motion, fun t ht => union_subset (layer.vort t ht) (layer.force t ht), safe, ode,
    fun t ht => (radius t ht).trans (Metric.closedBall_subset_closedBall hc'), speed.trans hc',
    vel.hasCkBoundOn hc hC, vort.hasCkBoundOn hc hC,
    fun s hs t ht => (maps s hs t ht).hasCkBoundOn hc hC, force.hasCkBoundOn ha hA, smooth, ?_⟩
  have sd : ContDiffOn ℝ ∞ (q - VJet.ofFieldJet d ∘ p) (Icc 0 1) :=
    sq.sub ((VJet.ofFieldJet d).contDiff.comp_contDiffOn hp)
  have err : EqOn (movingJet d b v - p) (VJet.toFieldJet d ∘ (q - VJet.ofFieldJet d ∘ p))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [comp_apply, Pi.sub_apply, map_sub, read t ht, VJet.toFieldJet_ofFieldJet (hj t ht)]
  intro j hk t ht
  rw [iteratedDerivWithin_congr err ht,
    iteratedDerivWithin_clm_comp _ (sd t ht) (uniqueDiffOn_Icc zero_lt_one) ht (by simp)]
  exact ((VJet.toFieldJet d).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (track j hk t ht) (norm_nonneg _)).trans hjet)

/-- A degree-dependent factor can be paid for from one extra power of n. -/
theorem eventually_absorb_constant (K r : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ r ≤ (n : ℝ) ^ (r + 1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hp
  rw [Real.rpow_add hp, Real.rpow_one, mul_comm K]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem eventually_canEmit {targets : ℕ → ℝ → FieldJet 3 d}
    (smooth : ∀ n, ContDiffOn ℝ ∞ (targets n) (Icc 0 1))
    (jets : ∀ n t, t ∈ Icc (0 : ℝ) 1 → IsHarmonicGradientJet (targets n t))
    (emit : ∀ B : ℝ, ∀ᶠ n : ℕ in atTop,
      Emits (VJet.ofFieldJet d ∘ targets n) k ((n : ℝ) ^ C) ((n : ℝ) ^ (-B))) :
    ∀ᶠ n : ℕ in atTop, CanEmit (targets n) k ((n : ℝ) ^ (C + 1)) ((n : ℝ) ^ (-A)) := by
  have acc (K : ℝ) : ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ (-(A + 1)) ≤ (n : ℝ) ^ (-A) := by
    simpa only [show -(A + 1) + 1 = -A by ring] using eventually_absorb_constant K (-(A + 1))
  filter_upwards [emit (A + 1), eventually_absorb_constant 1 C,
    eventually_absorb_constant k.factorial C, acc k.factorial,
    acc ‖VJet.toFieldJet d‖] with n h hc hC hA hjet
  rw [one_mul] at hc
  exact canEmit_of_emits (smooth n) (jets n) (by positivity) (by positivity) hc hA hC hjet h

/-- Track a varying target with one toroidal layer. Each fixed time derivative
may grow like n^η. The exponents η and C k are independent of degree and accuracy. -/
theorem emit_harmonic_jets :
    let I := Icc (0 : ℝ) 1
    ∃ (η : ℝ) (C : ℕ → ℝ), 0 < η ∧
      ∀ (d : ℕ) (p : ℕ → ℝ → FieldJet 3 d), (∀ n, ContDiffOn ℝ ∞ (p n) I) →
        (∀ n t, t ∈ I → IsHarmonicGradientJet (p n t)) →
        (∀ j, ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
          ‖iteratedDerivWithin j (p n) I t‖ ≤ c * (n : ℝ) ^ η) →
        ∀ (A : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop,
          CanEmit (p n) k ((n : ℝ) ^ (C k)) ((n : ℝ) ^ (-A)) := by
  obtain ⟨η, C, hη, _, varying⟩ := single_layer_emission
  refine ⟨η, fun k => C k + 1, hη, ?_⟩
  intro d p smooth jets growth A k
  apply eventually_canEmit smooth jets
  intro B
  let L := VJet.ofFieldJet d
  refine varying d (fun n => L ∘ p n) (fun n => L.contDiff.comp_contDiffOn (smooth n)) ?_ B k
  intro j
  obtain ⟨c, hc⟩ := growth j
  refine ⟨‖L‖ * c, ?_⟩
  filter_upwards [hc] with n h
  intro t ht
  rw [iteratedDerivWithin_clm_comp _ (smooth n t ht)
    (uniqueDiffOn_Icc zero_lt_one) ht (by simp), mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _))

end

end OAI.MathematicalPhysics.Euler.WholeSpace
