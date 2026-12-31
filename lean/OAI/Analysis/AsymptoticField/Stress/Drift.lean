module

public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Material
public import OAI.Analysis.AsymptoticField.Flow.Definition

/-!
# Transport along trajectories

For a regular Raw state solving the Shader equations, even without
constraints like divergence freedom, along nearly internal
trajectories on segments. The tangent satisfies the linearized ODE;
the root weight is preserved.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace Stress

open Set Material Function

variable [Scale] {I J : Set 𝓡} {f : 𝓡 → Raw}
  {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {y : 𝓡 → AsymptoticVector3}

theorem CTraj.advect
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    (hy : CTraj u y J) {g : 𝓡 → AsymptoticVector3 → Z} {v : 𝓡 → Z → Z}
    (ho : IsOpen I) (sub : J ⊆ I) (r : RegularOn (uncurry g) (I ×ˢ univ))
    (h : ∀ t ∈ J, rate t (u t) g (y t) = v t (g t (y t))) :
    CTraj v (fun t => g t (y t)) J where
  ni := r.ni.comp (NearlyInternalOn.id.prod hy.ni) fun _ ht => ⟨sub ht, trivial⟩
  deriv t ht := by
    have R := r.regAt ((ho.prod isOpen_univ).mem_nhds (x := (t, y t)) ⟨sub ht, trivial⟩)
    rw [← h t ht]
    exact dirDerivWithin_along (p := fun s => (s, y s)) R.diff.differentiableWithinAt
      (hasDerivWithinAt_timeGraph (hy.deriv t ht)) (mapsTo_univ ..)

theorem CTraj.moves_traj (hy : CTraj u y J) {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (ho : IsOpen I) (sub : J ⊆ I) (r : RegularOn (uncurry g) (I ×ˢ univ))
    (h : ∀ t ∈ J, moves t (u t) g (y t)) :
    CTraj (clin u y) (fun t => g t (y t)) J :=
  CTraj.advect hy ho sub r fun t ht => (h t ht).trans (dirDerivWithin_univ ..)

namespace Raw

structure Rides (I : Set 𝓡) (f : 𝓡 → Raw) (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  isOpen : IsOpen I
  reg : RegularOn (uncurry f) (I ×ˢ univ)
  weight : ∀ s ∈ I, ∀ x, rate s (u s) (fun t => (f t).a) x = 0
  tangent : ∀ s ∈ I, ∀ x, moves s (u s) (fun t => (f t).W) x

theorem Rides.shader {H : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {μ τ : 𝓡 → 𝓡}
    (ho : IsOpen I) (hr : RegularOn (uncurry f) (I ×ˢ univ))
    (hs : ∀ t ∈ I, Shader (H t) (μ t) (τ t) t f) :
    Rides I f (fun t => (f t).vel (H t) (μ t)) := by
  have r {t} (ht : t ∈ I) x : RegularAt (uncurry f) (t, x) :=
    hr.regAt ((ho.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  refine ⟨ho, hr, ?_, ?_⟩
  · intro t ht x
    rw [rate_eq (by exact (r ht x).snd.snd), (hs t ht).weight, neg_add_cancel]
  · intro t ht x
    rw [moves, rate_eq (by exact (r ht x).snd.fst), (hs t ht).tangent, sub_add_cancel]

theorem Rides.tangent_traj (h : Rides I f u) (sub : J ⊆ I) (hy : CTraj u y J) :
    CTraj (clin u y) (fun t => (f t).W (y t)) J :=
  CTraj.moves_traj hy h.isOpen sub h.reg.snd.fst fun _ ht => h.tangent _ (sub ht) _

theorem Rides.weight_traj (h : Rides I f u) {a b : 𝓡} (hab : uIcc a b ⊆ I)
    (hy : CTraj u y (uIcc a b)) :
    (f b).a (y b) = (f a).a (y a) := by
  have p := CTraj.advect hy (g := fun t => (f t).a) (v := fun _ _ => 0) h.isOpen hab h.reg.snd.snd
    (fun _ ht => h.weight _ (hab ht) _)
  exact p.ni.eq_of_deriv_zero p.deriv

end Raw
end Stress

end

end OAI.Analysis.AsymptoticField
