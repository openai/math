module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

/-!
# `cd` and `fd` tactic support for `CAt`

See module docstring of `OAI.MathematicalPhysics.NewtonianGravity.AutoDiff`. `CAt n` is used exactly
like `ContDiffAt ℝ n`, subject to these differences/current limitations:

* Passing a `ContDiffAt ℝ k` primitive leaves the extra side goal
  `k ≠ ∞ ∨ n ≠ ∞`. (Instead pass `hf.cAt hk`.)
* Inverse, division, smul supported for real scalars only.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.CAt
open AutoDiff Filter
open scoped ContDiff Topology

attribute [ad_prop 2 1] CAt

attribute [ad_rule const] CAt.const
attribute [ad_rule] id fst snd neg prodMk add sub smul mul pow inv div clm_apply

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x v : X} {n k : ℕ∞ω}

section Lifts

variable {g : X → E} {f : E → F} {y w : E}

@[ad_rule lift hf g]
theorem liftCAt (hf : CAt k f y) (hg : CAt n g x)
    (he : g x = y) (hk : Below n k) :
    CAt n (fun x => f (g x)) x := by
  subst y
  exact (hf.of_le hk).fun_comp x hg

@[ad_rule lift hf g]
theorem liftCD (hf : ContDiff ℝ k f) (hg : CAt n g x) (hk : Below n k) :
    CAt n (fun x => f (g x)) x :=
  liftCAt (ContDiff.cAt hf) hg rfl hk

@[ad_rule lift hf g]
theorem liftCDAt (hf : ContDiffAt ℝ k f y) (hg : CAt n g x)
    (he : g x = y) (hk : Below n k) (h : k ≠ ∞ ∨ n ≠ ∞) :
    CAt n (fun x => f (g x)) x := by
  rcases h with h | h
  · exact liftCAt (ContDiffAt.cAt hf h) hg he hk
  · exact ContDiffAt.cAt (cdLocal hf hg.contDiffAt he hk) h

@[ad_rule lift hf g]
theorem liftAnalytic [CompleteSpace F] (hf : AnalyticAt ℝ f y)
    (hg : CAt n g x) (he : g x = y) :
    CAt n (fun x => f (g x)) x :=
  liftCAt (AnalyticAt.cAt hf) hg he le_rfl

@[ad_rule lift hf g]
theorem liftToCDAt (hf : CAt k f y) (hg : ContDiffAt ℝ n g x)
    (he : g x = y) (hk : Below n k) :
    ContDiffAt ℝ n (fun x => f (g x)) x :=
  cdLocal hf.contDiffAt hg he hk

@[ad_rule lift hf g]
theorem liftToFD (hf : CAt k f y)
    (hg : FD ℝ g x v w) (he : g x = y) (hk : Below 1 k) :
    FD ℝ (fun x => f (g x)) x v (fderiv ℝ f y w) :=
  FD.compLocal hf.contDiffAt hg he hk

end Lifts

@[ad_rule 1100]
theorem const_clm (L : E →L[ℝ] F) {g : X → E} (hg : CAt n g x) :
    CAt n (fun x => L (g x)) x :=
  liftCD L.contDiff hg le_rfl

@[ad_rule]
theorem const_cle (L : E ≃L[ℝ] F) {g : X → E} (hg : CAt n g x) :
    CAt n (fun x => L (g x)) x :=
  const_clm L.toContinuousLinearMap hg

@[ad_rule]
theorem clm_comp {f : X → F →L[ℝ] G} {g : X → E →L[ℝ] F}
    (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun x => (f x).comp (g x)) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.clm_comp h.2

@[ad_rule 1100]
theorem fderiv_fixed {f : E → F} {g : X → E} (hf : CAt (n+1) f (g x)) (hg : CAt n g x) :
    CAt n (fun x => fderiv ℝ f (g x)) x :=
  (hf.fderiv_right le_rfl).fun_comp x hg

@[ad_rule]
theorem fderiv_joint {f : X → E → F} {g : X → E}
    (hf : CAt (n+1) (Function.uncurry f) (x, g x)) (hg : CAt n g x) :
    CAt n (fun x => fderiv ℝ (f x) (g x)) x :=
  (((id.prodMk hg).continuousAt.eventually hf.ev).and hg.ev).mono fun _ h =>
    h.1.fderiv_succ h.2

@[ad_rule 1100]
theorem deriv_fixed {f : ℝ → F} {g : X → ℝ} (hf : CAt (n+1) f (g x)) (hg : CAt n g x) :
    CAt n (fun x => deriv f (g x)) x :=
  (fderiv_fixed hf hg).clm_apply (const (c := 1))

@[ad_rule]
theorem deriv_joint {f : X → ℝ → F} {g : X → ℝ}
    (hf : CAt (n+1) (Function.uncurry f) (x, g x)) (hg : CAt n g x) :
    CAt n (fun x => deriv (f x) (g x)) x :=
  (fderiv_joint hf hg).clm_apply (const (c := 1))

@[ad_rule]
theorem sum {ι : Type*} {f : ι → X → E} {s : Finset ι}
    (hf : ∀ i ∈ s, CAt n (f i) x) :
    CAt n (fun x => ∑ i ∈ s, f i x) x :=
  (s.finite_toSet.eventually_all.mpr fun i hi => (hf i hi).ev).mono
    fun _ h => ContDiffAt.sum h

section
variable {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]

@[ad_rule]
theorem pi {g : (i : ι) → X → H i} (hg : ∀ i, CAt n (g i) x) :
    CAt n (fun x i => g i x) x :=
  (eventually_all.mpr fun i => (hg i).ev).mono fun _ h => contDiffAt_pi.mpr h

@[ad_rule app f]
theorem app {f : X → (i : ι) → H i} (hf : CAt n f x) (i : ι) :
    CAt n (fun x => f x i) x :=
  hf.ev.mono fun _ h => contDiffAt_pi.mp h i

end

example {f : E → ℝ} (hf : CAt ∞ f 0) (z : E) :
    CAt ∞ (fun t : ℝ => deriv (fun s => f ((s+t) • z)) (t^2)) 0 := by
  cd [hf]
  simp

example {f : E → ℝ} (hf : CAt ∞ f 0) (z : E) :
    deriv (fun t : ℝ => f (t • z)) 0 = fderiv ℝ f 0 z := by
  fd [hf] <;> simp

end OAI.MathematicalPhysics.NewtonianGravity.CAt
