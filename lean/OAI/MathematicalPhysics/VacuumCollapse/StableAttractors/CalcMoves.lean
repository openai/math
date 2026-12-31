module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Transport of variations

`Moves f x v y w` means `f` is differentiable at `x`, sends `x` to `y`,
and its derivative sends `v` to `w`. Useful for tracking differentiated
identities pointwise (including through compositions).

Like forward-mode automatic differentiation. Dot-notation API for term proofs
(e.g. `hf.trans hg`); also rules for synthesis with `est` (see `variation`):

* On an expression `fun x => ...` the tactic can propagate a single input
  value-velocity pair through the computation, synthesizing *both* output
  value and velocity. On the way it uses rules for operations, local
  `Moves` certificates, and if necessary a fallback rule requiring
  `DifferentiableAt ℝ`. Can try compositions, Pi-valued functions, etc.
* Intermediate values and velocities inferred as-is (expect e.g. `x+0`);
  supply local `Moves` certificates at subexpressions where simplification
  is needed.
* Syntax-directed: head symbol indexing (plus wildcard rules), unification
  at `.implicit` transparency during synthesis; unfold definitions by
  hand. If stuck (say an unintended parse as a
  composition), try dot notation to bridge the gap.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Est

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Transport of value and velocity. -/
@[estimate f -y -w]
structure Moves (f : E → F) (x v : E) (y w : F) : Prop where
  diff : DifferentiableAt ℝ f x
  value : f x = y
  velocity : fderiv ℝ f x v = w

namespace Moves

variable {x v : E} {f : E → F} {y w : F}

@[est 10] lemma of_diff (h : DifferentiableAt ℝ f x) :
    Moves f x v (f x) (fderiv ℝ f x v) := ⟨h, rfl, rfl⟩

@[est_weaken] lemma change {y' w' : F} (h : Moves f x v y w) (hy : y = y') (hw : w = w') :
    Moves f x v y' w' := hy ▸ hw ▸ h

lemma congr {g : E → F} (h : Moves f x v y w) (e : g =ᶠ[𝓝 x] f) :
    Moves g x v y w :=
  ⟨h.diff.congr_of_eventuallyEq e, e.self_of_nhds.trans h.value,
    e.fderiv_eq (𝕜 := ℝ) ▸ h.velocity⟩

lemma eq {g : E → F} {y' w' : F} (h : Moves f x v y w) (h' : Moves g x v y' w')
    (e : f =ᶠ[𝓝 x] g) : w = w' :=
  h.velocity.symm.trans (h'.congr e).velocity

@[est 100] lemma trans {g : F → G} {z u : G}
    (hf : Moves f x v y w) (hg : Moves g y w z u) :
    Moves (fun t => g (f t)) x v z u := by
  obtain ⟨df, rfl, rfl⟩ := hf
  exact ⟨hg.diff.comp x df, hg.value, (fderiv_comp x hg.diff df) ▸ hg.velocity⟩

@[est 2000] lemma id (x v : E) : Moves (fun t => t) x v x v :=
  ⟨differentiableAt_id, rfl, by rw [fderiv_fun_id]; rfl⟩

@[est 2000] lemma const (x v : E) (a : F) : Moves (fun _ => a) x v a 0 :=
  ⟨differentiableAt_const _, rfl, by rw [fderiv_const_apply]; rfl⟩

lemma of_has {L : E →L[ℝ] F} (h : HasFDerivAt f L x) :
    Moves f x v (f x) (L v) :=
  ⟨h.differentiableAt, rfl, DFunLike.congr_fun h.fderiv v⟩

@[est] lemma clm (L : E →L[ℝ] F) : Moves L x v (L x) (L v) :=
  of_has L.hasFDerivAt

@[est] lemma pair {g : E → G} {z u : G} (hf : Moves f x v y w) (hg : Moves g x v z u) :
    Moves (fun t => (f t, g t)) x v (y, z) (w, u) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  obtain ⟨dg, rfl, rfl⟩ := hg
  exact of_has (df.hasFDerivAt.prodMk dg.hasFDerivAt)

@[est] lemma fst {f : E → F × G} {y w : F × G} (h : Moves f x v y w) :
    Moves (fun t => (f t).1) x v y.1 w.1 :=
  h.trans (clm (.fst ℝ F G))

@[est] lemma snd {f : E → F × G} {y w : F × G} (h : Moves f x v y w) :
    Moves (fun t => (f t).2) x v y.2 w.2 :=
  h.trans (clm (.snd ℝ F G))

section
variable {g : E → F} {z u : F}

@[est] lemma add (hf : Moves f x v y w) (hg : Moves g x v z u) :
    Moves (fun t => f t + g t) x v (y + z) (w + u) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  obtain ⟨dg, rfl, rfl⟩ := hg
  exact of_has (df.hasFDerivAt.add dg.hasFDerivAt)

@[est] lemma sub (hf : Moves f x v y w) (hg : Moves g x v z u) :
    Moves (fun t => f t - g t) x v (y - z) (w - u) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  obtain ⟨dg, rfl, rfl⟩ := hg
  exact of_has (df.hasFDerivAt.sub dg.hasFDerivAt)

@[est] lemma neg (hf : Moves f x v y w) :
    Moves (fun t => -f t) x v (-y) (-w) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  exact of_has df.hasFDerivAt.neg

end

@[est] lemma smul {a : E → ℝ} {z u : ℝ} (ha : Moves a x v z u) (hf : Moves f x v y w) :
    Moves (fun t => a t • f t) x v (z • y) (z • w + u • y) := by
  obtain ⟨da, rfl, rfl⟩ := ha
  obtain ⟨df, rfl, rfl⟩ := hf
  exact of_has (da.hasFDerivAt.smul df.hasFDerivAt)

section
variable {a b : E → ℝ} {y w z u : ℝ}

@[est] lemma mul (ha : Moves a x v y w) (hb : Moves b x v z u) :
    Moves (fun t => a t * b t) x v (y*z) (y*u+w*z) :=
  ha.smul hb

lemma deriv {g : ℝ → F} {d : F} (ha : Moves a x v y w) (h : HasDerivAt g d y) :
    Moves (fun t => g (a t)) x v (g y) (w • d) :=
  ha.trans (of_has h.hasFDerivAt)

@[est] lemma pow (ha : Moves a x v y w) (n : ℕ) :
    Moves (fun t => a t ^ n) x v (y^n) (w * (n * y^(n-1))) :=
  ha.deriv (hasDerivAt_pow n y)

@[est] lemma inv (ha : Moves a x v y w) (hy : y ≠ 0) :
    Moves (fun t => (a t)⁻¹) x v y⁻¹ (w * -(y^2)⁻¹) :=
  ha.deriv (hasDerivAt_inv hy)

@[est] lemma div (ha : Moves a x v y w) (hb : Moves b x v z u) (hz : z ≠ 0) :
    Moves (fun t => a t / b t) x v (y/z) ((w*z-y*u)/z^2) := by
  simp only [div_eq_mul_inv]
  refine (ha.mul (hb.inv hz)).change rfl ?_
  linear_combination -w * z⁻¹ * mul_inv_cancel₀ hz

end

section
variable {ι : Type} [Fintype ι]

@[est 200] lemma apply {f : E → ι → F} {y w : ι → F} (h : Moves f x v y w) (i : ι) :
    Moves (fun t => f t i) x v (y i) (w i) :=
  h.trans (clm (.proj i))

@[est 300] lemma pi {f : ι → E → F} {y w : ι → F}
    (h : ∀ i, Moves (f i) x v (y i) (w i)) :
    Moves (fun t i => f i t) x v y w := by
  have d : DifferentiableAt ℝ (fun t i => f i t) x :=
    differentiableAt_pi.mpr fun i => (h i).diff
  refine ⟨d, funext fun i => (h i).value, funext fun i => ?_⟩
  exact ((of_diff d).apply i).velocity.symm.trans (h i).velocity

variable {f g : E → ι → ℝ} {y w z u : ι → ℝ}

@[est] lemma len (hf : Moves f x v y w) (hy : y ≠ 0) :
    Moves (fun t => StableAttractors.len (f t)) x v (StableAttractors.len y) ((y ⬝ᵥ w) / StableAttractors.len y) :=
  hf.trans ⟨differentiableAt_len hy, rfl, fderiv_len hy _⟩

@[est] lemma dot (hf : Moves f x v y w) (hg : Moves g x v z u) :
    Moves (fun t => f t ⬝ᵥ g t) x v (y ⬝ᵥ z) (y ⬝ᵥ u + w ⬝ᵥ z) := by
  obtain ⟨df, rfl, rfl⟩ := hf
  obtain ⟨dg, rfl, rfl⟩ := hg
  have d := (differentiable_dot _).comp x (df.prodMk dg)
  exact ⟨d, rfl, fderiv_dot df dg _⟩

end

variable {n : ℕ}

@[est] lemma cons {a : E → ℝ} {z u : ℝ} {f : E → X n} {y w : X n}
    (ha : Moves a x v z u) (hf : Moves f x v y w) :
    Moves (fun t => X.cons (a t) (f t)) x v (X.cons z y) (X.cons u w) :=
  (ha.pair hf).trans (clm (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap)

@[est] lemma tail {f : E → X (n+1)} {y w : X (n+1)} (h : Moves f x v y w) :
    Moves (fun t => X.tail (f t)) x v (X.tail y) (X.tail w) :=
  h.trans (clm (X.tailL n))

@[est] lemma comp {g : F → G} {z u : G}
    (hf : Moves f x v y w) (hg : Moves g y w z u) :
    Moves (g ∘ f) x v z u :=
  hf.trans hg

@[est] lemma id' (x v : E) : Moves _root_.id x v x v := id _ _

@[est] lemma map (h : Moves f x v y w) (L : F →L[ℝ] G) :
    Moves (fun t => L (f t)) x v (L y) (L w) :=
  h.trans (clm L)

@[est 900] lemma clm_apply {L : E → F →L[ℝ] G} {A B : F →L[ℝ] G}
    (hL : Moves L x v A B) (h : Moves f x v y w) :
    Moves (fun t => L t (f t)) x v (A y) (A w + B y) := by
  obtain ⟨dL, rfl, rfl⟩ := hL
  obtain ⟨df, rfl, rfl⟩ := h
  exact of_has (dL.hasFDerivAt.clm_apply df.hasFDerivAt)

@[est] lemma sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {y w : ι → F}
    (h : ∀ i ∈ s, Moves (f i) x v (y i) (w i)) :
    Moves (fun t => ∑ i ∈ s, f i t) x v (∑ i ∈ s, y i) (∑ i ∈ s, w i) := by
  refine (of_has (HasFDerivAt.fun_sum (fun i hi => (h i hi).diff.hasFDerivAt))).change ?_ ?_
  · exact Finset.sum_congr rfl fun i hi => (h i hi).value
  · rw [sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).velocity

lemma of_deriv {f : ℝ → F} {x : ℝ} {w : F} (h : HasDerivAt f w x) :
    Moves f x 1 (f x) w :=
  (of_has h.hasFDerivAt).change rfl (one_smul _ _)

lemma to_deriv {f : ℝ → F} {x : ℝ} {y w : F} (h : Moves f x 1 y w) :
    HasDerivAt f w x :=
  h.velocity ▸ h.diff.hasFDerivAt.hasDerivAt

lemma zero (df : DifferentiableAt ℝ f x) : Moves f x 0 (f x) 0 :=
  ⟨df, rfl, ContinuousLinearMap.map_zero _⟩

end Moves

/-- Synthesize a `Moves` certificate by `est`. Example:
```lean
have h := variation f x v
rw [h.velocity]
```
To supply extra rules or solve side goals explicitly:
`variation f x v (by est [...]; ...)`. -/
lemma variation (f : E → F) (x v : E) {y w : F} (h : Moves f x v y w := by est) :
    Moves f x v y w := h

/-- Differentiate both sides of an identity and compute variations using `est`. -/
lemma variation_eq {f g : E → F} {x : E} (e : f =ᶠ[𝓝 x] g) (v : E)
    {y z w u : F} (hf : Moves f x v y w := by est) (hg : Moves g x v z u := by est) :
    w = u :=
  hf.eq hg e

example (f : ℝ → ℝ) (h : Moves f 3 1 4 7) :
    fderiv ℝ (fun x => f x * (x - 1)) 3 1 = 18 := by
  rw [(variation (fun x => f x * (x - 1)) 3 1).velocity]
  norm_num

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
