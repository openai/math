module

public import OAI.NumberTheory.BSD.C07.Haar.RotLaw
public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

/-- A choice of rotation at each local evaluation at each good prime. -/
@[ext]
structure Rot (V : PlaceEnv A pr) (G : PhaseGroup) where
  h (p : pr) : (V.place p).Eval → G
  meas (p : pr) : Measurable (h p)

namespace Rot

variable {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G)

attribute [fun_prop] Rot.meas

def mu (p : pr) : Measure G := (V.place p).prob.map (R.h p)

instance (p : pr) : IsProbabilityMeasure (R.mu p) :=
  (Measure.isProbabilityMeasure_map_iff (R.meas p).aemeasurable).mpr inferInstance

theorem measurePreserving_h (p : pr) :
    MeasurePreserving (R.h p) (V.place p).prob (R.mu p) := ⟨R.meas p, rfl⟩

def law : RotLaw G pr := ⟨R.mu, fun _ => inferInstance⟩

theorem law_mu : R.law.μ = R.mu := rfl

class EqDist : Prop where
  proof : R.law.EqDist

def θ (n : ℝ) (p : pr) (e : (V.place p).Eval) : Z G :=
  Z.mk (logp p - n) (R.h p e)

@[simp] theorem t_θ (n : ℝ) (p : pr) (e) : (R.θ n p e).t = logp p - n := rfl
@[simp] theorem g_θ (n : ℝ) (p : pr) (e) : (R.θ n p e).g = R.h p e := rfl

@[fun_prop] theorem measurable_θ (n : ℝ) (p : pr) : Measurable (R.θ n p) :=
  (Z.continuous_mk continuous_const continuous_id').measurable.comp (R.meas p)

theorem tendsto_sum [R.EqDist] (f : Z G → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n : ℝ => ∑' p : pr, primeMass p *
      ∫ e, f (R.θ n p e) ∂(V.place p).prob) atTop
        (𝓝 (∫ z, f z ∂(κ G))) := by
  refine (EqDist.proof (R := R) f hc hs).congr (fun n => tsum_congr fun p => ?_)
  congr 1
  exact integral_map (R.meas p).aemeasurable
    (hc.comp (Z.continuous_mk continuous_const continuous_id')).aestronglyMeasurable

/-- Trivial phase, available even pre-fullness. -/
def trivial (V : PlaceEnv A pr) : Rot V ⊥ :=
  ⟨fun _ _ => 1, fun _ => measurable_const⟩

@[simp] theorem trivial_h (p : pr) (e : (V.place p).Eval) : (trivial V).h p e = 1 := rfl

theorem eqDist_bot [EqDistBot] (R : Rot V ⊥) : R.EqDist :=
  ⟨EqDistBot.theorem V.cofinite R.law⟩

theorem trivial_eqDist [EqDistBot] (V : PlaceEnv A pr) : (trivial V).EqDist :=
  eqDist_bot _

end Rot
end OAI.NumberTheory.BSD
