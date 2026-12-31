module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.MVT

/-! # Uniqueness of flow -/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.AsymptoticSynthesis.Request

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] {a : ℝ} {r : 𝓡} {m : Travel}

theorem b_start (h : Request a r m) : m.b 0 = id := by
  funext x
  simpa [h.start] using h.left_inv 0 x

/-- Pulling a path back by the inverse map; only the velocity difference remains. -/
theorem pull_path (h : Request a r m) {y : 𝓡 → AsymptoticVector3} {w : AsymptoticVector3} {t}
    (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => m.b s (y s))
      (dirDerivWithin univ (w - m.v t (y t)) (m.b t) (y t)) t := by
  have b := RegOn.toNIDiff (h.regular_b.mono (subset_univ (univ ×ˢ univ))) isOpen_univ
  let x := m.b t (y t)
  have e : m.f t x = y t := h.right_inv ..
  have d := b.deriv_touch (mem_univ t) Subset.rfl Filter.univ_mem
    (h.ode t x).continuousAt.continuousWithinAt e
    (hy.sub (h.ode t x)).hasDerivWithinAt
  simpa [e, h.left_inv _ x] using (d.hasDerivAt Filter.univ_mem).add_const x

/-- Uniqueness among NI trajectories on the whole line. -/
theorem trajectory (h : Request a r m) {y : 𝓡 → AsymptoticVector3}
    (hn : NearlyInternal y) (hy : ∀ t, HasDerivAt y (m.v t (y t)) t) (t) : y t = m.f t (y 0) := by
  have hd : ∀ t, HasDerivAt (fun s => m.b s (y s)) 0 t := fun t => by
    simpa [dirDerivWithin] using h.pull_path (hy t)
  have ni : NearlyInternal (fun s => m.b s (y s)) :=
    h.regular_b.ni.after (NearlyInternalOn.id.prod hn)
  have he := (ni.mono (subset_univ (uIcc 0 t))).eq_of_deriv_zero
    (fun t _ => (hd t).hasDerivWithinAt)
  rw [h.b_start, id_eq] at he
  exact (h.right_inv t).injective (he.trans (h.left_inv t _).symm)

theorem support (h : Request a r m) (t) {x} (hx : r < clen x) : m.f t x = x := by
  refine (h.trajectory (y := fun _ => x) (by fun_prop) (fun s => ?_) t).symm
  rw [h.supp s hx]
  exact hasDerivAt_const _ _

theorem unique (h : Request a r m) {a' r' m'} (h' : Request a' r' m')
    (e : m.v = m'.v) : m = m' := by
  have ef : m.f = m'.f := by
    funext t x
    have hn : NearlyInternal (fun t => m.f t x) :=
      h.regular_f.ni.after (NearlyInternalOn.id.prod (.const x))
    simpa only [h.start, id_eq] using h'.trajectory hn
      (fun s => by rw [← e]; exact h.ode s x) t
  have eb : m.b = m'.b := by
    funext t x
    apply (h.left_inv t).injective
    rw [h.right_inv t _, ef, h'.right_inv t _]
  cases m
  cases m'
  exact Travel.mk.injEq .. |>.mpr ⟨ef, eb, e⟩

end VorticityPreparation.AsymptoticSynthesis.Request

end

end OAI.MathematicalPhysics.NavierStokes
