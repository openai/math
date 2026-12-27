module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse
public import Mathlib.Algebra.Polynomial.Derivative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Journey

/-!
# Finite motion from an impulse
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Filter Module
open scoped Topology

namespace Impulse

open Polynomial

variable (t : Impulse)
  {f h k f' h' : GalAbs ℚ → ℂ} {p q : ℂ[X]}

/-- Differential along `t` by left-invariant vector field (on multipliers on the right). -/
def Velocity (f h : GalAbs ℚ → ℂ) : Prop :=
  ∀ᶠ g in 𝓝 1, Pulses (fun x => f (g*x)) ∧ t.apply (fun x => f (g*x)) = h g

/-- Finite Taylor series for an impulse on a function. -/
inductive StringPoly : (GalAbs ℚ → ℂ) → ℂ[X] → Prop where
  | zero : StringPoly 0 0
  | step {f h : GalAbs ℚ → ℂ} {p : ℂ[X]} (at_zero : p.eval 0 = f 1) (diff : t.Velocity f h)
      (next : StringPoly h (derivative p)) : StringPoly f p

variable {t}

theorem Velocity.add (a : t.Velocity f f') (b : t.Velocity h h') :
    t.Velocity (f+h) (f'+h') := by
  filter_upwards [a, b] with g u v
  exact ⟨u.1.add v.1, by simp [plus, u.2, v.2]⟩

theorem Velocity.mul (a : t.Velocity f f') (b : t.Velocity h h') :
    t.Velocity (f*h) (f'*h + f*h') := by
  filter_upwards [a, b] with g u v
  refine ⟨u.1.mul v.1, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, t.product u.1 v.1, u.2, v.2, mul_one]
  ring

theorem Velocity.zero (a : t.Velocity f h) (hf : f =ᶠ[𝓝 1] 0) :
    h =ᶠ[𝓝 1] 0 := by
  filter_upwards [a, eventually_eventually_nhds.mpr hf] with g u v
  have cont : Tendsto (fun x => g*x) (𝓝 1) (𝓝 g) := by
    simpa using tendsto_const_nhds (x := g) |>.mul (tendsto_id (α := GalAbs ℚ) (x := 𝓝 1))
  rw [← u.2]
  exact (t.same (cont.eventually v)).trans (t.const 0)

namespace StringPoly

theorem add (a : t.StringPoly f p) (b : t.StringPoly h q) : t.StringPoly (f+h) (p+q) := by
  induction a generalizing h q with
  | zero => simpa
  | step x d n ih =>
    cases b with
    | zero => simpa using step x d n
    | step y e r => exact step (by simp [x, y]) (d.add e) (by rw [map_add]; exact ih r)

theorem mul (a : t.StringPoly f p) (b : t.StringPoly h q) : t.StringPoly (f*h) (p*q) := by
  induction a generalizing h q with
  | zero => simp only [zero_mul]; exact zero
  | step x d n ih =>
    induction b with
    | zero => simp only [mul_zero]; exact zero
    | step y e r ih' =>
      refine step (by simp [x, y]) (d.mul e) ?_
      rw [derivative_mul]
      exact (ih (step y e r)).add ih'

theorem constant (c : ℂ) : t.StringPoly (fun _ => c) (C c) := by
  apply step (h := 0) (by simp)
  · exact Eventually.of_forall fun _ => ⟨.const _, t.const _⟩
  · rw [derivative_C]
    exact zero

/-- Taylor principle; in particular, advancing to parameter 1
preserves polynomial relations that hold as germs. -/
theorem vanish (a : t.StringPoly f p) (h : f =ᶠ[𝓝 1] 0) : p = 0 := by
  induction a with
  | zero => rfl
  | step x d n ih =>
    rw [eq_C_of_derivative_eq_zero (ih (d.zero h)), coeff_zero_eq_eval_zero, x, h.self_of_nhds,
      Pi.zero_apply, map_zero]

end StringPoly

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {r : GalAbs ℚ → End ℂ M}

theorem velocity_entry (t : Impulse) (hr : LocalRep r) (e : M →ₗ[ℂ] ℂ) (v) :
    t.Velocity (fun g => e (r g v)) (fun g => e (r g (kick r t v))) := by
  obtain ⟨H, h⟩ := hr.exists_repOn
  filter_upwards [H.mem_nhds_one] with g hg
  have he : (fun x => (e ∘ₗ r g) (r x v)) =ᶠ[𝓝 1] (fun x => e (r (g*x) v)) := by
    filter_upwards [H.mem_nhds_one] with x hx
    rw [h.mul hg hx]
    rfl
  exact ⟨(hr.pulses ..).congr he, (t.same he.symm).trans (row_kick t r _ v).symm⟩

theorem string_entry (hr : LocalRep r) (e : M →ₗ[ℂ] ℂ) (v)
    (hs : kick r t (kick r t v) = 0) :
    t.StringPoly (fun g => e (r g v)) (C (e v) + X * C (e (kick r t v))) := by
  refine .step (by simp [hr.one]) (velocity_entry t hr e v) ?_
  simp
  refine .step (by simp [hr.one]) (velocity_entry t hr e _) ?_
  simp only [hs, map_zero, derivative_C]
  exact .zero

/-- Travel via finite Taylor series, evaluated at 1. -/
def journey (t : Impulse) : Journey where
  gate f x := ∃ p, t.StringPoly f p ∧ p.eval 1 = x
  constant _ := ⟨_, .constant _, by simp⟩
  add := by
    rintro _ _ _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact ⟨_, a.add b, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact ⟨_, a.mul b, by simp⟩
  vanish := by
    rintro _ _ ⟨_, a, rfl⟩ h
    rw [a.vanish h, eval_zero]

variable {x : ℂ}

/-- Travel via a local representation where the impulse acts by a
square-zero operator. -/
theorem travel (hr : LocalRep r) (e : M →ₗ[ℂ] ℂ) (v)
    (s : See x (fun g => e (r g v))) (hs : kick r t (kick r t v) = 0) :
    t.journey.Travel x (e (v + kick r t v)) :=
  Journey.travel s ⟨_, string_entry hr e v hs, by simp⟩

end Impulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
