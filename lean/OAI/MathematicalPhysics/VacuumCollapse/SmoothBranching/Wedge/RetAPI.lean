module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# A retarded transport lemma with parameters

For indicial solves and tail optics ([V] H). On any past half-line,
with a positive weight a(t), assume the propagator for u'=R u
decays exponentially relative to a. Then the usual retarded formula solves
u'=R u + f with estimates u ≲ a given f ≲ a; likewise with all
parameter derivatives. Uniform version with budget constants.

Parameters can include a time-offset parameter for joint regularity,
if shifts are compatible with the weight; see `RetAPI.translate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ret (R : ℝ → Matrix ι ι ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  ∫ s in Iic t, Micro.ampAlong R s t *ᵥ f s

structure Retarded (B : Budget) (I : Hy (Set ℝ)) (a : Hy (ℝ → ℝ))
    (R : Hy (ℝ → Matrix ι ι ℝ)) : Prop where
  past : Ev (IsLowerSet I)
  pos : Ev (∀ t ∈ I, 0 < a t)
  cont : Ev (ContinuousOn R I)
  decay : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Hy ℝ, Ev (t ∈ I) → Ev (s ≤ t) →
    ‖Micro.ampAlong R s t‖ * a s ≲[B] Real.exp (-δ * (t - s)) * a t

def RetEq (I : Set ℝ) (R : ℝ → Matrix ι ι ℝ) (f u : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt u (R t *ᵥ u t + f t) I t

def RetBound (B : Budget) (I : Hy (Set ℝ)) (a : Hy (ℝ → ℝ))
    (f : Hy (ℝ → ι → ℝ)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ I) → ‖f t‖ ≲[B] a t

class RetAPI : Prop where
  amp_translate {ι : Type} [Fintype ι] [DecidableEq ι]
      {I : Set ℝ} (hI : IsPreconnected I)
      {R R' : ℝ → Matrix ι ι ℝ} (d : ℝ)
      (hc : ContinuousOn R ((· + d) '' I))
      (hR : EqOn R' (fun s => R (s + d)) I)
      {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
      Micro.ampAlong R' s t = Micro.ampAlong R (s + d) (t + d)
  translate {ι : Type} [Fintype ι] [DecidableEq ι]
      {R R' : ℝ → Matrix ι ι ℝ} {f f' : ℝ → ι → ℝ} (t d : ℝ)
      (hc : ContinuousOn R (Iic (t + d)))
      (hR : EqOn R' (fun s => R (s + d)) (Iic t))
      (hf : EqOn f' (fun s => f (s + d)) (Iic t)) :
      ret R' f' t = ret R f (t + d)
  solve {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {I : Hy (Set ℝ)} {a : Hy (ℝ → ℝ)}
      {R : Hy (ℝ → Matrix ι ι ℝ)} {f : Hy (ℝ → ι → ℝ)}
      (h : Retarded B I a R) (hc : Ev (ContinuousOn f I)) (hf : RetBound B I a f) :
      Ev (RetEq I R f (ret R f)) ∧ RetBound B I a (ret R f)
  unique {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {I : Hy (Set ℝ)} {a : Hy (ℝ → ℝ)}
      {R : Hy (ℝ → Matrix ι ι ℝ)} {f u v : Hy (ℝ → ι → ℝ)}
      (h : Retarded B I a R)
      (eu : Ev (RetEq I R f u)) (bu : RetBound B I a u)
      (ev : Ev (RetEq I R f v)) (bv : RetBound B I a v) :
      Ev (EqOn u v I)
  jet {ι X : Type} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      {B : Budget} {I : Hy (Set ℝ)} {a : Hy (ℝ → ℝ)}
      {R : Hy (X → ℝ → Matrix ι ι ℝ)} {f : Hy (X → ℝ → ι → ℝ)}
      {x : Hy X} {U : Hy (Set X)} (hx : Ev (U ∈ 𝓝 x))
      (h : ∀ y : Hy X, Ev (y ∈ U) → Retarded B I a (R y))
      (hc : ∀ y : Hy X, Ev (y ∈ U) → Ev (ContinuousOn (f y) I))
      (hR : ∀ y : Hy X, Ev (y ∈ U) → ∀ s : Hy ℝ, Ev (s ∈ I) →
        AllJetAt B 1 (fun z => R z s) y)
      (hf : ∀ y : Hy X, Ev (y ∈ U) → ∀ s : Hy ℝ, Ev (s ∈ I) →
        AllJetAt B (a s) (fun z => f z s) y)
      (t : Hy ℝ) (ht : Ev (t ∈ I)) :
      AllJetAt B (a t) (fun z => ret (R z) (f z) t) x
  /-- Propagator growth under an exponentially decaying perturbation.
  Here all loss constants must be standard-bounded. -/
  perturb {ι : Type} [Fintype ι] [DecidableEq ι]
      {I : Hy (Set ℝ)} {R A : Hy (ℝ → Matrix ι ι ℝ)} {m : Hy ℝ}
      (hp : Ev (IsLowerSet I))
      (hc : Ev (ContinuousOn R I)) (hc' : Ev (ContinuousOn A I))
      (hr : ∀ s t : Hy ℝ, Ev (t ∈ I) → Ev (s ≤ t) →
        ‖Micro.ampAlong R s t‖ ≲ Real.exp (m * (t - s)))
      (δ : ℝ) (hδ : 0 < δ)
      (ha : ∀ s t : Hy ℝ, Ev (t ∈ I) → Ev (s ≤ t) →
        ‖A s - R s‖ ≲ Real.exp (-δ * (t - s))) :
      ∀ s t : Hy ℝ, Ev (t ∈ I) → Ev (s ≤ t) →
        ‖Micro.ampAlong A s t‖ ≲ Real.exp (m * (t - s))

namespace Retarded
export RetAPI (solve unique)
end Retarded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
