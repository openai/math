module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Simple velocity estimates

No parameters; fixed isotropic state costs.
* `drift_flow` upgrades first-derivative bounds and field symbol
  estimates along the trajectory to joint estimates.
* `short_flow`: if duration × speed is small compared to the box
  width, we get existence and sharper estimates on displacement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open scoped Dominance

open Set Function

variable {G : Gauge} {k : ℕ∞}
  {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E J] [Fintype J]
  {v : ℋ (ℝ → E → E)} {x : ℋ E}
  {s t d τ : ℋ ℝ} {b : ℋ (ℝ → ℝ)}

-- begin internal

open Gauge Filter
open scoped Topology

private abbrev costs (τ d : ℝ) : Unit ⊕ J → ℝ :=
  Sum.elim (fun _ => τ) (fun _ => d)
private abbrev cap (τ d : ℝ) : Unit ⊕ Unit ⊕ J → ℝ :=
  Sum.elim (fun _ => τ) (costs τ d)

-- end internal

/-- Forward propagator bound version of `drift_flow`; conclusion along any prefix. -/
theorem drift_of_prop (hk : 1 ≤ k) (hf : Ev (Flows v s t x))
    (hd : Ev (d ≠ 0)) (hb : Mass G b s t)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (uncurry v) (r, flow v s r x)
        (Sum.elim (fun _ => τ) (fun _ => d)) (τ / d) ∧
      G.Drift k (v r) (flow v s r x) (fun _ => d) (b r / d))
    (hp : PropSmall G (jacPath v s x) s t)
    (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) :
    G.Drift k (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2) (s, u, x)
      (Sum.elim (fun _ => τ) (Sum.elim (fun _ => τ) (fun _ => d))) (d⁻¹) := /-impl-/ by
  -- Introduce a dummy parameter.
  have hB : BoxField G k (fun _ : ℝ => v) 0 (fun r => flow v s r x) s t
      (fun _ => 1) (fun _ _ => d) (fun _ => τ) := by
    refine ⟨?_, ⟨b, hb, ?_⟩, hp.box⟩
    · intro r hr i
      have P := (fly G k ((0 : ℝ), r, flow v s r x) (Sum.elim (fun _ => 1) (costs τ d))).snd
      exact ((P.postSym (hv r hr).1).coord i).mask le_top
    · intro r hr
      refine ⟨0, fun i => ?_⟩
      simp only [zero_apply, sub_zero]
      have P := (fly G k ((0 : ℝ), flow v s r x) (costs 1 d)).snd
      exact ((P.postDrift (hv r hr).2).coord i).mask le_top
  apply Drift.of_coord
  intro i
  have P := Fits.prodMk (Fits.const (d := fun _ => 1) (0 : ℋ ℝ)) (fly G k (s, u, x) (cap τ d))
  have hf' : Ev (Flows v s u x) := by evt [hf, hu]; exact hf.mono hu
  have h := (hB.mono hu (.all left_mem_uIcc)).drift_flow hk hf' (hd.mono fun h _ => h) i
  exact P.postDrift (h.mask (by simp))

/-- Lift derivative estimates using first-derivative bounds on all subflows. -/
theorem drift_flow (hk : 1 ≤ k) (hf : Ev (Flows v s t x))
    (hd : Ev (d ≠ 0)) (hb : Mass G b s t)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (uncurry v) (r, flow v s r x)
        (Sum.elim (fun _ => τ) (fun _ => d)) (τ / d) ∧
      G.Drift k (v r) (flow v s r x) (fun _ => d) (b r / d))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      G.Dom (fderiv ℝ (flow v u r) (flow v s u x)) 1) :
    G.Drift k (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2) (s, t, x)
      (Sum.elim (fun _ => τ) (Sum.elim (fun _ => τ) (fun _ => d))) (d⁻¹) := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  refine drift_of_prop hk hf hd hb hv ?_ t (.all right_mem_uIcc)
  have hj : Ev (∀ r ∈ uIcc s t, Joint 1 v r (flow v s r x)) :=
    Ev.forall_imp.mpr fun r hr => (hv r hr).1.uc.joint_one hk
  intro r hr u hu
  apply (h r hr u hu).congr
  evt [hf, hj, hr, hu]
  have hut := uIcc_subset_uIcc_left hr hu
  have hfr := (hf.mono hut).change (hf.mono hr)
  have he (a : ℝ) (ha : a ∈ uIcc u r) :
      flow v u a (flow v s u x) = flow v s a x :=
    (hf.mono hut).flow_change (hf.mono (uIcc_subset_uIcc hut hr ha))
  have hJ (a : ℝ) (ha : a ∈ uIcc u r) : Joint 1 v a (flow v u a (flow v s u x)) := by
    rw [he a ha]
    exact hj a (uIcc_subset_uIcc hut hr ha)
  unfold jacPath
  rw [hfr.fderiv_eq_prop hJ]
  rw [← sub_eq_zero, (hfr.coeff_fderiv hJ).prop_sub_prop ((hf.coeff_fderiv hj).mono hut hr)]
  refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
  intro a ha
  simp [he a ha]

-- begin internal

private theorem short_bound {V : ℋ ℝ} (hk : 1 ≤ k) (hd : Ev (d ≠ 0))
    (hτ : G.Dom (d * V) τ) (hsmall : ¬ G.Dom (d⁻¹) ((t - s) * V))
    (hf : Ev (Flows v s t x))
    (along : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (uncurry v) (r, flow v s r x) (costs τ d) V) :
    PropSmall G (jacPath v s x) s t ∧
    ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Drift k (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2) (s, r, x)
        (cap τ d) (d⁻¹) := by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  have spatial (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      G.Drift k (v r) (flow v s r x) (fun _ => d) V :=
    (along r hr).curryR.drift
  have vtime : G.Dom V (τ / d) := by dominance only [hτ, hd]
  -- Pay a loss c in a Jacobian bound, compatible with ordinary mass
  -- since length × V × d is tiny.
  obtain ⟨c, hc, hj⟩ := Dom.uniform (x := jacPath v s x) (a := fun _ => V * d)
    fun r hr => ((spatial r hr).fderiv_iso (l := 0) hk).val
  have mass : Mass ordinary (fun _ => c * |V * d|) s t := .const (by dominance only [hsmall, hc])
  have hp : PropSmall G (jacPath v s x) s t := by
    refine mass.propSmall
      (jacPath_variation hf (fun r hr => (along r hr).uc.joint_one hk)).1
      fun r hr => Dom.of_le ?_
    evt [hj, hr]
    exact (hj.2 r hr).trans (le_abs_self _)
  refine ⟨hp, drift_of_prop hk hf hd (mass.gauge G)
    (fun r hr => ⟨(along r hr).mono vtime, ?_⟩) hp⟩
  exact (spatial r hr).mono (by dominance only [hd, (Ev.and_iff.mp hj).1])

-- end internal

/-- Short trajectory with estimates. Travel scale: length × speed.
`drift` gives general stability; `step` and `joint` sharper displacement estimates.
Also records forward propagator bounds (as needed by `drift_of_prop`)
and the displacement bound throughout. -/
structure BriefFlow (G : Gauge) (k : ℕ∞) (v : ℋ (ℝ → E → E))
    (s t : ℋ ℝ) (x : ℋ E) (τ d V : ℋ ℝ) : Prop where
  flows : Ev (Flows v s t x)
  drift : G.Drift k (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2) (s, t, x)
    (Sum.elim (fun _ => τ) (Sum.elim (fun _ => τ) (fun _ => d))) (d⁻¹)
  step : G.Sym k (fun y => flow v s t y - y) x (fun _ => d) ((t - s) * V)
  joint (D : ℋ ℝ) : G.Dom ((t - s) * V) D → G.Dom V (τ * D) →
    G.Sym k (fun q : ℝ × ℝ × E => flow v q.1 q.2.1 q.2.2 - q.2.2) (s, t, x)
      (Sum.elim (fun _ => τ) (Sum.elim (fun _ => τ) (fun _ => d))) D
  prop : PropSmall G (jacPath v s x) s t
  path : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → G.Dom (flow v s r x - x) ((t - s) * V)

/--
Short time: field hypotheses on a neighborhood of radius R around x.
Need travel scale length × velocity strictly smaller than both R and
state width in gauge. Time cost pays for velocity / width.

Conclusions include the sharp length gain in displacement at fixed times.
For a joint displacement estimate of size D need to absorb velocity
by D × time cost as well.
-/
theorem short_flow (hk : 1 ≤ k) {R V : ℋ ℝ} (hd : Ev (d ≠ 0))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, Ev (‖y - x‖ ≤ |R|) →
      G.Sym k (uncurry v) (r, y) (Sum.elim (fun _ => τ) (fun _ => d)) V)
    (hτ : G.Dom (d * V) τ)
    (hR : ¬ G.Dom R ((t - s) * V)) (hsmall : ¬ G.Dom (d⁻¹) ((t - s) * V)) :
    BriefFlow G k v s t x τ d V := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  obtain ⟨hf, hpath⟩ := stable_speed (V := V) (v := v) (s := s) (t := t) (x := x)
    .refl hR fun r hr y hy =>
      let h := hv r hr y hy
      ⟨(h.uc.joint_one hk).mono fun h => regular_of_joint h le_rfl, h.val⟩
  let z : ℋ (ℝ → E) := fun r => flow v s r x
  have along (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :=
    hv r hr (z r) ((within_radius hR (hpath r hr)).mono fun h => h.le)
  obtain ⟨hp, flow_bound⟩ := short_bound hk hd hτ hsmall hf along
  -- Add an independent time variable; track the whole symbol of the velocity.
  let p : ℋ (ℝ × ℝ × E) := (s, t, x)
  let f : ℋ ((ℝ × ℝ × E) × ℝ → E) :=
    fun a => flow v a.1.1 a.2 a.1.2.2
  let g : ℋ ((ℝ × ℝ × E) × ℝ → E) := fun a => v a.2 (f a)
  have P := fly G k p (cap τ d)
  have speed (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :
      UCAt k f (p, r) ∧ Tracks f g p r ∧
      G.Sym k g (p, r) (Sum.elim (cap τ d) (fun _ => τ)) V := by
    have Q := fly G k (p, r) (Sum.elim (cap τ d) (fun _ => τ))
    have df := (Q.fst.fst.prodMk (Q.snd.prodMk Q.fst.snd.snd)).postDrift (flow_bound r hr)
    refine ⟨df.uc, ?_, (Q.snd.prodMk (df.fits (d := fun _ => d) fun _ =>
      Dom.refl.congr (hd.mono fun h => (mul_inv_cancel₀ h).symm))).postSym (along r hr)⟩
    unfold Tracks
    evt [hf, hr]
    have hc : ContinuousAt (fun a : (ℝ × ℝ × E) × ℝ => (a.1.1, a.2, a.1.2.2)) (p, r) :=
      continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk continuousAt_fst.snd.snd)
    exact (hc.eventually (hf.mono hr).eventually).mono fun _ h => h.hasDerivAt
  -- Middle leg integrates between the fixed endpoints.
  have mid := sym_progress (s := s) (t := t) fun r hr => (speed r hr).2
  refine ⟨hf, flow_bound _ (.all right_mem_uIcc), ?_, ?_, hp, hpath⟩
  · simpa only [f, flow_self] using! mid.curryR.curryR
  · -- The two short legs account for variations of the endpoints.
    intro D hD hv
    obtain ⟨as', bs, cs⟩ := speed s (.all left_mem_uIcc)
    obtain ⟨at', bt, ct⟩ := speed t (.all right_mem_uIcc)
    have hs := (P.prodMk P.fst).postSym (slice le_self_add as' bs (cs.mono hv))
    have ht := (P.prodMk P.snd.fst).postSym (slice le_self_add at' bt (ct.mono hv))
    apply ((ht.add (mid.mono hD)).sub hs).congr
    evt []
    filter_upwards with q
    simp only [f, flow_self]
    abel

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
