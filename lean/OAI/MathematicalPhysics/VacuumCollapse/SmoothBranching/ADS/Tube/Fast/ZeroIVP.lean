module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# ODE in time with zero initial value

The elementary global ODE step. Smooth dependence by `Man.ODE.Param`.
We'll apply at frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drift (A : Fld (E →L[ℝ] E)) (f : Fld E) (x : V 3) (p : ℝ × E) : E :=
  -A (tx p.1 x) p.2 + f (tx p.1 x)

/-- The frequency equation is `wind A u = f`. -/
def wind (A : Fld (E →L[ℝ] E)) (u : Fld E) : Fld E :=
  fun z => pd 0 u z + A z (u z)

variable [Setup] [UIdx]

/-- Solution of the frequency equation with zero initial data. -/
def ride (A : Fld (E →L[ℝ] E)) (f : Fld E) : Fld E :=
  fun z => (ode Set.univ (drift A f (sp z))).flow firstTime 0 (z 0)

namespace Ride
open SmoothBranching.Extensions

variable {A : Fld (E →L[ℝ] E)} {f g u : Fld E}

lemma init (x : V 3) :
    ride A f (tx firstTime x) = 0 :=
  Evolution.flow_self ..

variable [CompleteSpace E]

omit [Setup] [UIdx] in
private lemma good (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : V 3) :
    (ode Set.univ (drift A f x)).Good := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × E => tx p.1 x) :=
    contDiff_fst.tx contDiff_const
  exact ode_good_of_contDiff isOpen_univ
    ((((hA.comp h).clm_apply contDiff_snd).neg.add (hf.comp h)).of_le (by simp))

private lemma lives (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : V 3) (t : ℝ) :
    (ode Set.univ (drift A f x)).Lives firstTime 0 t := by
  have hc : Continuous fun r => tx r x := continuous_id.tx continuous_const
  obtain ⟨γ,e,d⟩ := exists_linear_ode isPreconnected_univ
    (hA.continuous.comp hc).neg.continuousOn (hf.continuous.comp hc).continuousOn
    (Set.mem_univ firstTime) 0
  rw [← e]
  exact (good hA hf x).lives_of_sol isPreconnected_univ
    (fun s hs => ⟨trivial, d s hs⟩) trivial trivial

lemma deriv (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : V 3) (t : ℝ) :
    HasDerivAt (fun r => ride A f (tx r x)) (drift A f x (t, ride A f (tx t x))) t := by
  simpa [ride] using (good hA hf x).hasDerivAt (lives hA hf x t)

lemma cts {A : Par → Fld (E →L[ℝ] E)} {f : Par → Fld E}
    (hA : Cts A) (hf : Cts f) : Cts (fun p => ride (A p) (f p)) := by
  intro p z
  have h (y : V 3 × ℝ × E) :
      TendsCAt ∞ (𝓝 p) (fun i => Function.uncurry (drift (A i) (f i)))
        (Function.uncurry (drift (A p) (f p))) y := by
    have d := ((contDiff_snd.fst.tx contDiff_fst).contDiffAt (x := y) (n := ∞)).tendsCAt
      (l := 𝓝 p)
    exact (((d.andThen (hA p _)).clm_apply tendsCAt_id.snd.snd).neg.add
      (d.andThen (hf p _)))
  have here := (tendsCAt_flowMap_param (D' := fun _ _ => Set.univ)
    (lives (hA.cd p) (hf.cd p) (sp z) (z 0))
    (.of_forall (good (hA.cd p) (hf.cd p)))
    (.of_forall fun q => good (hA.cd q.1) (hf.cd q.1) q.2)
    (by simp) (by simp) (fun _ _ => .of_forall fun _ => trivial)
    (fun _ _ => .of_forall fun _ => trivial)
    (fun _ _ => h _)).1
  have d : ContDiff ℝ ∞ (fun y : V 4 => (sp y, firstTime, (0 : E), y 0)) :=
    contDiff_id.sp.prodMk (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_apply ℝ ℝ _)))
  exact d.contDiffAt.tendsCAt.andThen here

lemma cd (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (ride A f) :=
  (cts (.fixed hA) (.fixed hf)).cd (Classical.ofNonempty)

lemma solves (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) :
    wind A (ride A f) = f := by
  funext z
  rw [← tx_sp z, wind]
  rw [(hasDerivAt_tx_left (((cd hA hf).differentiable (by simp)) _)).unique (deriv hA hf _ _)]
  simp only [drift]
  abel

lemma uniqueOn {x : V 3} {γ : ℝ → E} {I : Set ℝ}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hc : IsPreconnected I) (hs : firstTime ∈ I) (he : γ firstTime = 0)
    (d : ∀ t ∈ I, HasDerivAt γ (drift A f x (t, γ t)) t) :
    I.EqOn (fun t => ride A f (tx t x)) γ :=
  unique_linear_ode (b := fun t => f (tx t x)) hc
    (hA.continuous.comp (continuous_id.tx continuous_const)).neg.continuousOn
    (fun t _ => (deriv hA hf x t).hasDerivWithinAt)
    (fun t ht => (d t ht).hasDerivWithinAt) hs ((init x).trans he.symm)

lemma eq_zero {x : V 3} {I : Set ℝ} (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hc : IsPreconnected I) (hs : firstTime ∈ I)
    (hf0 : ∀ t ∈ I, f (tx t x) = 0) :
    I.EqOn (fun t => ride A f (tx t x)) (fun _ => 0) :=
  uniqueOn hA hf hc hs rfl fun t ht => by
    rw [drift]
    simp [hf0 t ht]
    exact hasDerivAt_const _ _

lemma box (hA : ContDiff ℝ ∞ A) (hf : Boxed f) : Boxed (ride A f) := by
  refine ⟨cd hA hf.cd, fun {z} hz => ?_⟩
  rw [← tx_sp z]
  exact eq_zero hA hf.cd isPreconnected_univ trivial
    (fun t _ => hf.off (by
      have e : transverse (tx t (sp z)) = transverse z := by ext i; fin_cases i <;> rfl
      rwa [WithinBox, e])) trivial

lemma unique (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, u (tx firstTime x) = 0)
    (d : ∀ x t, HasDerivAt (fun s => u (tx s x)) (drift A f x (t, u (tx t x))) t) :
    ride A f = u := by
  funext z
  rw [← tx_sp z]
  exact uniqueOn hA hf isPreconnected_univ trivial (he _) (fun _ _ => d _ _) trivial

lemma add (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ride A (f + g) = ride A f + ride A g := by
  refine unique hA (hf.add hg) (by simp [init]) fun x t => ?_
  convert (deriv hA hf x t).add (deriv hA hg x t) using 1
  simp only [drift, Pi.add_apply, map_add]
  abel

lemma map {B : Fld (E →L[ℝ] E)} (L : E →L[ℝ] E)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) (h : ∀ z u, B z (L u) = L (A z u)) :
    ride B (L ∘ f) = L ∘ ride A f := by
  refine unique hB (L.contDiff.comp hf) (by simp [init]) fun x t => ?_
  have ed : drift B (L ∘ f) x (t, (L ∘ ride A f) (tx t x)) =
      L (drift A f x (t, ride A f (tx t x))) := by simp [drift, h]
  rw [ed]
  exact L.hasFDerivAt.comp_hasDerivAt t (deriv hA hf x t)

lemma smul (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ride A (c • f) = c • ride A f :=
  map (c • ContinuousLinearMap.id ℝ E) hA hA hf (by simp)

omit [CompleteSpace E] in
lemma periodic (k : ℤ)
    (hA : ∀ z, A (z + deck k) = A z)
    (hf : ∀ z, f (z + deck k) = f z) (z : V 4) :
    ride A f (z + deck k) = ride A f z := by
  have e (t : ℝ) : tx t (sp (z + deck k)) = tx t (sp z) + deck k := by
    have he := tx_add t (deck k 0) (sp z) (sp (deck k))
    rwa [tx_sp, deckTime, add_zero, ← sp_add] at he
  have ed : drift A f (sp (z + deck k)) = drift A f (sp z) := by
    funext p
    simp only [drift, e, hA, hf]
  rw [ride, ed, Pi.add_apply, deckTime, add_zero, ride]

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
