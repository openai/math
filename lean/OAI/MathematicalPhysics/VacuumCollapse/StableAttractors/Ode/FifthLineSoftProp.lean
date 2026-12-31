module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineMatrixODE
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Derivative bounds on propagators

Simple corollary for an ODE with no parameters: if the propagator is
subpower and the coefficients have symbol bounds, the propagator has
symbol bounds jointly in both endpoints.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

open Set

variable {K : Scale} {s t : ℋ ℝ} {d : ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A : ℋ (ℝ → F →L[ℝ] F)}
  (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → K.Sym d d A r)
  (hprop : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
    K.Bd 0 (prop A u r))

include h hprop

/-- No external parameters; both time slots jointly symbolic. Propagator
bound along segments `u → r` (`r` between `s,t`, `u` between `s,r`). -/
theorem sym_prop_of_bd :
    K.Sym d 0 (fun z : ℝ × ℝ => prop A z.1 z.2) (s, t) := by
  -- Add a dummy parameter to use `sym_prop`. Mass zero: no drift
  -- in the parameter. Weight one.
  have hm : Mass K.g (fun _ => 0) s t := .const (by simpa using Gauge.Dom.zero)
  have hw : Ev (∀ _ ∈ uIcc s t, (1 : ℝ) ≠ 0) := Ev.all (fun _ _ => one_ne_zero)
  have hs := sym_prop (A := fun (_ : ℝ) => A) (p := 0) (k := ⊤) (m := ⊤)
    (c := 1) (τ := fun _ => K.val ^ d) (w := fun _ => 1) hm hw
    (fun r hr u hu => by simpa using (Scale.Bd.zero_iff.mp (hprop r hr u hu)))
    (fun r hr => ⟨(h r hr).liftRight, .const _⟩)
  have hf := hs.curryRight (n := ⊤) (fun _ _ => trivial)
  simpa only [Sum.elim_lam_const_lam_const, div_one, Scale.Sym, Real.rpow_zero] using hf

/-- The same bound, allowing the starting point to vary within the interval. -/
theorem sym_prop_inside {a : ℋ ℝ} (ha : Ev (a ∈ uIcc s t)) :
    K.Sym d 0 (fun z : ℝ × ℝ => prop A z.1 z.2) (a, t) := by
  have later {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a t)) : Ev (r ∈ uIcc s t) := by
    evt [ha, hr]; exact uIcc_subset_uIcc_right ha hr
  refine sym_prop_of_bd (fun r hr => h r (later hr)) (fun r hr u hu => hprop r (later hr) u ?_)
  evt [ha, hr, hu]
  suffices a ∈ uIcc s r from uIcc_subset_uIcc_right this hu
  rcases uIcc_subset_uIcc_union_uIcc (b := r) ha with h | h
  · exact h
  · exact (eq_of_mem_uIcc_of_mem_uIcc h hr) ▸ right_mem_uIcc

end

open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℋ (ℝ → Matrix ι ι ℝ)}

/-- Matrix version of `sym_prop_inside`. -/
theorem sym_matProp_inside
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → K.Sym d d A r)
    (hprop : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      K.Bd 0 (matProp A u r)) {a : ℋ ℝ} (ha : Ev (a ∈ uIcc s t)) :
    K.Sym d 0 (fun z : ℝ × ℝ => matProp A z.1 z.2) (a, t) := by
  refine (sym_prop_inside (fun r hr => (h r hr).clm asCLM.toContinuousLinearMap) ?_ ha).clm
    asCLM.symm.toContinuousLinearMap
  exact fun r hr u hu =>
    .of_dom (((hprop r hr u hu).dom.clm asCLM.toContinuousLinearMap).congr
      (Ev.all asCLM_prop))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
