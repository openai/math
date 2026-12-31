module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint

-- internal

/-!
# Stability

* `flows_tube`: a bootstrap (first-exit) principle.
* `stable_gronwall`: construct trajectory close to approximate one.
* `stable_path`: infinitesimal errors over trajectories with bounded
  propagator (relative to any gauge). The instantaneous Jacobian
  can be very large indeed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open scoped Dominance

open Set Function MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {v : ℝ → E → E} {y : ℝ → E} {I : Set ℝ} {s t : ℝ}

theorem Sol.continuousOn_velocity (h : Sol v y I) :
    ContinuousOn (fun r => v r (y r)) I :=
  fun r hr => (h r hr).1.continuousAt.comp_continuousWithinAt
    (f := fun r => (r, y r)) (continuousWithinAt_id.prodMk (h.continuousOn r hr))

theorem Sol.integral_velocity [CompleteSpace E] (h : Sol v y (uIcc s t)) :
    ∫ r in s..t, v r (y r) = y t - y s := /-impl-/
  ftc_uIcc (fun r hr => (h r hr).2) h.continuousOn_velocity.intervalIntegrable

end

variable {G : Gauge} {s t : ℋ ℝ}
  {v : ℋ (ℝ → E → E)} {A B : ℋ (ℝ → E →L[ℝ] E)}
  {x : ℋ E} {z g : ℋ (ℝ → E)} {w : ℋ (ℝ → ℝ)}

section Tube

variable [FiniteDimensional ℝ E]

-- begin internal

open Gauge Gauge.Dom Filter

-- end internal

/-- First-exit bootstrap. Suppose initially non-strictly inside, the
field is regular inside and on the boundary, and we can prove strictness
while still non-strictly inside (all along the trajectory up to now).
Then the flow exists and stays inside. -/
theorem flows_tube
    (hw : Ev (ContinuousOn w (uIcc s t))) (hz : Ev (ContinuousOn z (uIcc s t)))
    (hx : Ev (‖x - z s‖ ≤ w s))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, Ev (‖y - z r‖ ≤ w r) → Ev (Regular v r y))
    (step : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (Flows v s r x) →
      Ev (∀ u ∈ uIcc s r, ‖flow v s u x - z u‖ ≤ w u) →
      Ev (‖flow v s r x - z r‖ < w r)) :
    Ev (Flows v s t x) ∧ Ev (∀ r ∈ uIcc s t, ‖flow v s r x - z r‖ ≤ w r) := /-impl-/ by
  have hv' : Ev (∀ r ∈ uIcc s t, ∀ y, ‖y - z r‖ ≤ w r → Regular v r y) :=
    Ev.forall_imp.mpr fun r hr => Ev.forall_imp.mpr (hv r hr)
  have hs' : Ev (∀ r ∈ uIcc s t, Flows v s r x →
      (∀ u ∈ uIcc s r, ‖flow v s u x - z u‖ ≤ w u) → ‖flow v s r x - z r‖ < w r) := by
    exact Ev.forall_imp.mpr fun r hr => Ev.imp_iff.mpr fun hf => Ev.imp_iff.mpr (step r hr hf)
  rw [← Ev.and_iff]
  evt [hw, hz, hx, hv', hs']
  let D := {q : ℝ × E | q.1 ∈ uIcc s t ∧ ‖q.2 - z q.1‖ ≤ w q.1}
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hw.add hz.norm)
  have hD : IsCompact D := by
    refine ((isCompact_uIcc (a := s) (b := t)).prod
      (isCompact_closedBall (0 : E) R)).of_isClosed_subset ?_ ?_
    · apply ((isCompact_uIcc (a := s) (b := t)).isClosed.preimage continuous_fst).isClosed_le
      · exact (continuousOn_snd.sub (hz.comp continuousOn_fst fun _ h => h)).norm
      · exact hw.comp continuousOn_fst fun _ h => h
    · rintro q ⟨hq, h⟩
      refine ⟨hq, mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add _ (z q.1)).trans ?_)⟩
      exact (add_le_add_left h _).trans ((le_abs_self _).trans (hR _ hq))
  have hvD : ∀ q ∈ D, Regular v q.1 q.2 := fun _ h => hv' _ h.1 _ h.2
  obtain ⟨B, hB⟩ := hD.exists_bound_of_continuousOn
    (f := uncurry v) fun q h => (hvD q h).continuousAt.continuousWithinAt
  refine (flows_continue (s := s) (t := t) (x := x) (B := B)
      hD.isClosed hvD ⟨left_mem_uIcc, hx⟩ ?_).imp_right (fun hstay r h => (hstay r h).2)
  intro u hu hf hs
  refine ⟨hB _ (hs u right_mem_uIcc), ?_⟩
  have hlt := hs' u hu hf fun r hr => (hs r hr).2
  have hcont := (hf.hasDerivAt.continuousAt.continuousWithinAt.sub (hz u hu)).norm
  filter_upwards [self_mem_nhdsWithin, hcont.tendsto.eventually_lt
    (hw u hu) hlt] with r hr hlt
  exact ⟨hr, hlt.le⟩

theorem within_radius {F : Type*} [NormedAddCommGroup F] {y : ℋ F} {ε δ : ℋ ℝ}
    (hδ : ¬ G.Dom δ ε) (hy : G.Dom y ε) : Ev (‖y‖ < |δ|) := /-impl-/ by
  by_contra h
  exact hδ (hy.mono_left ((Ev.not_iff.mpr h).mono fun h => not_lt.mp h))

/-- Version with a fixed radius and strictly finer target precision. -/
theorem tube_dom {δ ε : ℋ ℝ} (hz : Ev (ContinuousOn z (uIcc s t)))
    (hδ : ¬ G.Dom δ ε) (hx : G.Dom (x - z s) ε)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, Ev (‖y - z r‖ ≤ |δ|) → Ev (Regular v r y))
    (step : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (Flows v s r x) →
      (∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) → Ev (‖flow v s u x - z u‖ ≤ |δ|)) →
      G.Dom (flow v s r x - z r) ε) :
    Ev (Flows v s t x) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Dom (flow v s r x - z r) ε := /-impl-/ by
  obtain ⟨hf, hs⟩ := flows_tube (w := fun _ => |δ|) (.all continuousOn_const) hz
    ((within_radius hδ hx).mono fun h => h.le) hv fun r hr hf hs =>
      within_radius hδ (step r hr hf (Ev.forall_imp.mp hs))
  refine ⟨hf, fun r hr => step r hr ?_ (fun u hu => Ev.forall_imp.mp hs u (mem_of_prefix hr hu))⟩
  evt [hf, hr]
  exact hf.mono hr

/-- Stability around an approximate trajectory z with derivative g.

Lipschitz factor controlled in *ordinary* gauge, its Gronwall growth
absorbed in G (fixed powers are harmless here). Perturbations of size ε
strictly deeper than the tube radius δ in G. -/
theorem stable_gronwall {a b : ℋ (ℝ → ℝ)} {ε δ : ℋ ℝ}
    (hz : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt z (g r) (uIcc s t) r))
    (hgi : Ev (IntervalIntegrable g volume s t))
    (ha : Ev (IntervalIntegrable a volume s t))
    (he : G.Dom (Real.exp (∫ r in uIcc s t, |a r|)) 1)
    (hb : Mass G b s t) (hδ : ¬ G.Dom δ ε) (hx : G.Dom (x - z s) ε)
    (hg : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → G.Dom (v r (z r) - g r) (b r * ε))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, Ev (‖y - z r‖ ≤ |δ|) →
        Ev (Regular v r y) ∧ ordinary.Dom (v r y - v r (z r)) (a r * ‖y - z r‖)) :
    Ev (Flows v s t x) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Dom (flow v s r x - z r) ε := /-impl-/ by
  refine tube_dom (hz.mono fun h r hr => (h r hr).continuousWithinAt) hδ hx
    (fun r hr y hy => (hv r hr y hy).1) ?_
  intro r hr hf hs
  let y : ℋ (ℝ → E) := fun u => flow v s u x
  have vel (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s r)) :
      ordinary.Dom (v u (y u) - v u (z u)) (a u * ‖y u - z u‖) :=
    (hv u (mem_of_prefix hr hu) (y u) (hs u hu)).2
  -- Make the bounds uniform. Use n|a| as Lipschitz envelope;
  -- then the cost in Gronwall is at most the nth power in the bound he.
  obtain ⟨_, ⟨c, hc⟩, hvel⟩ := uniform (p := fun u => u ∈ uIcc s r)
    (x := fun u => v u (y u) - v u (z u)) (a := fun u => a u * ‖y u - z u‖) vel
  obtain ⟨n, hn⟩ := exists_nat_gt c
  obtain ⟨d, hd, hsrc⟩ := uniform (p := fun u => u ∈ uIcc s t)
    (x := fun u => v u (z u) - g u) (a := fun u => b u * ε) hg
  have mass := hb.mono (.all left_mem_uIcc) hr
  have expn := (he.pow n).congr_right (.all (one_pow n))
  have src := ((hd.mul_real (Dom.refl (a := ε)).norm).mul_real mass.2).congr_right (b := ε)
    (.all (by simp))
  apply ((hx.norm.add src).mul_real expn |>.congr_right (.all (mul_one _))).mono_left
  evt [hz, hf, hgi, ha, hr, hc, hvel, hsrc, mass.1] with hz hf hi ha hr hc hv hg hb
  have sub := uIcc_subset_uIcc_left hr
  have hd := mul_nonneg (zero_le_one.trans hg.1) (norm_nonneg ε)
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  refine le_trans ?_ (le_abs_self _)
  apply le_trans (gronwall_norm
    (f := fun u => y u - z u) (f' := fun u => v u (y u) - g u)
    (fun u hu => (hf.sol u hu).2.sub ((hz _ (sub hu)).mono sub))
    (hf.sol.continuousOn_velocity.intervalIntegrable.sub (hi.mono_set sub))
    ((ha.abs.mono_set sub).const_mul (n : ℝ)) (fun _ _ => mul_nonneg hn0 (abs_nonneg _))
    (hb.abs.const_mul (d * ‖ε‖)) (fun _ _ => mul_nonneg hd (abs_nonneg _)) ?_)
  · rw [integral_const_mul, integral_const_mul, ← Real.exp_nat_mul, show y s = x from flow_self]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (norm_nonneg _) (mul_nonneg hd
      (integral_nonneg fun _ => abs_nonneg _)))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hn0
    exact absInterval_mono ha.abs (fun _ _ => abs_nonneg _) left_mem_uIcc hr
  · intro u hu
    rw [abs_one, mul_one] at hc
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v u (z u)) _).trans
      (add_le_add ((hv.2 u hu).trans ?_) ((hg.2 u (sub hu)).trans ?_))
    · rw [abs_mul, abs_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc.trans hn.le))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    · rw [abs_mul, Real.norm_eq_abs, mul_assoc, mul_comm |ε|]

/-- Uniform speed bound V; travel scale strictly smaller than tube width. -/
theorem stable_speed {V ε δ : ℋ ℝ} (hb : G.Dom ((t - s) * V) ε) (hδ : ¬ G.Dom δ ε)
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, Ev (‖y - x‖ ≤ |δ|) → Ev (Regular v r y) ∧ G.Dom (v r y) V) :
    Ev (Flows v s t x) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Dom (flow v s r x - x) ε := /-impl-/ by
  refine tube_dom (z := fun _ => x) (.all continuousOn_const) hδ
    (Dom.zero.congr (.all (sub_self _).symm)) (fun r hr y hy => (hv r hr y hy).1) ?_
  intro r hr hf hs
  have hm := Dom.intervalIntegral (s := s) (t := r) (r := V) (G := G)
    (f := fun u => v u (flow v s u x)) fun u hu =>
      (hv u (mem_of_prefix hr hu) _ (hs u hu)).2
  refine (hm.congr ?_).trans ((Dom.mul_right (Dom.of_le ?_) V).trans hb)
  · evt [hf]
    simpa using hf.sol.integral_velocity
  · evt [hr]
    exact abs_sub_left_of_mem_uIcc hr

end Tube

/-! ## Stability at infinitesimal precision

Approximate trajectory z with derivative g. Linearization modeled by
A with bounded forward propagator. Duration bounded. All bounds relative
to a gauge; tiny = strictly smaller than 1.

* `stable_path`: for tiny initial, velocity and Jacobian errors, obtain
  global solution with tiny error. Pick a larger infinitesimal δ than
  initial and velocity errors and use it as tube width. Bootstrap via
  Duhamel with linear part A: inside the tube the velocity defect of
  the error (relative to the linear equation) is strictly smaller than δ.
  So is the error itself.
* `tiny_prop_sub_prop`: now apply `stable_path` to a perturbed **linear**
  equation. Thus close coefficients have close propagators.
-/

/-- A point controlling the velocity error all along the approximate trajectory. -/
theorem max_residual
    (hz : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt z (g r) (uIcc s t) r))
    (hgc : Ev (ContinuousOn g (uIcc s t)))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (Regular v r (z r))) :
    ∃ a : ℋ ℝ, Ev (a ∈ uIcc s t) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Ev (‖v r (z r) - g r‖ ≤ ‖v a (z a) - g a‖) := /-impl-/ by
  have hv : Ev (∀ r ∈ uIcc s t, Regular v r (z r)) := Ev.forall_imp.mpr hv
  suffices Ev (∃ a ∈ uIcc s t, ∀ r ∈ uIcc s t,
      ‖v r (z r) - g r‖ ≤ ‖v a (z a) - g a‖) by
    simpa only [Ev.exists_iff, Ev.and_iff, Ev.forall_imp] using this
  evt [hz, hgc, hv]
  have hc : ContinuousOn (fun r => v r (z r)) (uIcc s t) := fun r hr =>
    (hv r hr).continuousAt.comp_continuousWithinAt (f := fun r => (r, z r))
      (continuousWithinAt_id.prodMk (hz r hr).continuousWithinAt)
  obtain ⟨a, ha, h⟩ := isCompact_uIcc.exists_isMaxOn
    ⟨s, left_mem_uIcc⟩ (hc.sub hgc).norm
  exact ⟨a, ha, fun _ hr => h hr⟩

-- begin internal

open Gauge

private abbrev Strict {F : Type*} [Norm F] (G : Gauge) (x : ℋ F) (δ : ℋ ℝ) :=
  ¬ G.Dom δ ‖x‖

private theorem eval_bound (L : ℋ (E →L[ℝ] E)) (x : ℋ E) :
    Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) := .all (L.le_opNorm x)

omit [NormedSpace ℝ E] in
private theorem width {x y : ℋ E} (hx : OdeTiny G x) (hy : OdeTiny G y) :
    ∃ δ : ℋ ℝ, OdeTiny G δ ∧ Strict G x δ ∧ Strict G y δ := by
  obtain ⟨c, hc, _⟩ := Dom.exists_big G
  refine ⟨Real.sqrt (‖x‖ + ‖y‖ + ‖c‖⁻¹), ?_, ?_, ?_⟩ <;>
    dominance only [hx, hy, hc]

private theorem Strict.clm {x : ℋ E} {L : ℋ (E →L[ℝ] E)} {δ : ℋ ℝ}
    (hx : Strict G x δ) (hL : G.Dom L 1) : Strict G (L x) δ := by
  dominance only [hx, hL, eval_bound L x]

/-- Duhamel estimate via MVT on the transported vector.
If forcing and initial data are strictly small, so is the solution. -/
private theorem strict_evolve [CompleteSpace E]
    {f g : ℋ (ℝ → E)} {δ : ℋ ℝ} (ht : G.Dom (t-s) 1) (hA : Ev (Coeff A s t))
    (hp : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → G.Dom (prop A u t) 1)
    (hf : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt f (g r) (uIcc s t) r))
    (hg : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → Strict G (g u - A u (f u)) δ)
    (hx : Strict G (f s) δ) : Strict G (f t) δ := by
  have h : Ev (∃ u ∈ uIcc s t,
      ‖f t - prop A s t (f s)‖ ≤ |t-s| * ‖prop A u t (g u - A u (f u))‖) := by
    evt [hA, hf]
    have d (u) (hu : u ∈ uIcc s t) : HasDerivWithinAt (fun u => prop A u t (f u))
        (prop A u t (g u - A u (f u))) (uIcc s t) u := by
      have h := (hA.mono hu right_mem_uIcc).hasDerivAt_left
      simpa [map_sub, sub_eq_add_neg, add_comm] using h.hasDerivWithinAt.clm_apply (hf u hu)
    simpa only [prop_self, ContinuousLinearMap.id_apply] using mvt_uIcc_norm d
  simp only [Ev.exists_iff, Ev.and_iff] at h
  obtain ⟨u, hu, h⟩ := h
  dominance only [ht, h, (hg u hu).clm (hp u hu), hx.clm (hp s (.all left_mem_uIcc))]

/-- Throughout the tube, f is affine with linear part L, up to strict error. -/
private theorem remainder {f : ℋ (E → E)} {x z w : ℋ E} {L : ℋ (E →L[ℝ] E)} {δ : ℋ ℝ}
    (hδ : OdeTiny G δ) (hx : Ev (‖x - z‖ ≤ |δ|))
    (hw : Strict G (f z - w) δ)
    (h : ∀ y : ℋ E, OdeTiny G (y - z) →
      Ev (DifferentiableAt ℝ f y) ∧ OdeTiny G (fderiv ℝ f y - L)) :
    Strict G (f x - w - L (x - z)) δ := by
  have near (y : ℋ E) (hy : Ev (y ∈ segment ℝ z x)) : OdeTiny G (y - z) := by
    dominance only [hδ, hx, hy.mono (fun h => norm_sub_le_of_mem_segment h)]
  have hf : Ev (∀ y ∈ segment ℝ z x, DifferentiableAt ℝ f y) :=
    Ev.forall_imp.mpr fun y hy => (h y (near y hy)).1
  have he : Ev (∃ y ∈ segment ℝ z x,
      ‖(f x - w - L (x - z)) - (f z - w)‖ ≤ ‖fderiv ℝ f y - L‖ * ‖x - z‖) := by
    evt [hf]
    obtain ⟨y, hy, he⟩ := mvt_segment_offset (L (x - z))
      (fun y hy => (hf y hy).hasFDerivAt.hasFDerivWithinAt)
    refine ⟨y, hy, ?_⟩
    rw [sub_right_comm, sub_sub_sub_cancel_right]
    exact he.trans ((fderiv ℝ f y - L).le_opNorm _)
  simp only [Ev.exists_iff, Ev.and_iff] at he
  obtain ⟨y, hy, he⟩ := he
  dominance only [hx, hw, he, (h y (near y hy)).2]

private theorem tiny_op {L : ℋ (E →L[ℝ] E)}
    (h : ∀ x : ℋ E, G.Dom x 1 → OdeTiny G (L x)) : OdeTiny G L := by
  have m : Ev (∃ x, ‖x‖ ≤ 1 ∧ ‖L‖ ≤ 2 * ‖L x‖) := by
    evt []
    rcases (norm_nonneg L).eq_or_lt with h | h
    · exact ⟨0, by simp [← h]⟩
    obtain ⟨x, hx, hx'⟩ := L.exists_lt_apply_of_lt_opNorm (half_lt_self h)
    exact ⟨x, hx.le, by linarith only [hx']⟩
  simp only [Ev.exists_iff, Ev.and_iff] at m
  obtain ⟨x, hx, hx'⟩ := m
  dominance only [hx', h x (by dominance only [hx])]

-- end internal

variable (hlen : G.Dom (t - s) 1)
  (hA : Ev (Coeff A s t))
  (hprop : PropSmall G A s t)

include hlen hA hprop

/-- Stability at infinitesimal precision given propagator bounds. -/
theorem stable_path [FiniteDimensional ℝ E]
    (hz : Ev (∀ r ∈ uIcc s t, HasDerivWithinAt z (g r) (uIcc s t) r))
    (hgc : Ev (ContinuousOn g (uIcc s t)))
    (hx : OdeTiny G (x - z s))
    (hg : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → OdeTiny G (v r (z r) - g r))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ y : ℋ E, OdeTiny G (y - z r) →
        Ev (Joint 1 v r y) ∧ OdeTiny G (fderiv ℝ (v r) y - A r)) :
    Ev (Flows v s t x) ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      OdeTiny G (flow v s r x - z r) := /-impl-/ by
  have reg (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (y : ℋ E) (hy : OdeTiny G (y - z r)) :=
    (hv r hr y hy).1.mono fun h => regular_of_joint h le_rfl
  obtain ⟨a, ha, he⟩ := max_residual hz hgc fun r hr =>
    reg r hr _ (by simp only [sub_self]; dominance only)
  obtain ⟨δ, hδ, dx, da⟩ := width hx (hg a ha)
  have dg (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) : Strict G (v r (z r) - g r) δ := by
    dominance only [he r hr, da]
  have near {b : ℋ E} (hb : Ev (‖b‖ ≤ |δ|)) : OdeTiny G b := by
    dominance only [hδ, hb]
  have cz : Ev (ContinuousOn z (uIcc s t)) := hz.mono fun h r hr => (h r hr).continuousWithinAt
  -- Bootstrap at width |δ|.
  refine (flows_tube (w := fun _ => |δ|) (.all continuousOn_const) cz (by dominance only [dx])
    (fun r hr y hy => reg r hr y (near hy)) ?_).imp_right
    (fun h r hr => near (Ev.forall_imp.mp h r hr))
  intro r hr hf hs
  suffices h : Strict G (flow v s r x - z r) δ by dominance only [h]
  refine strict_evolve (f := fun r => flow v s r x - z r)
    (g := fun r => v r (flow v s r x) - g r) (hlen.mono_left ?_) ?_ (hprop r hr) ?_ ?_ ?_
  · evt [hr]; exact abs_sub_left_of_mem_uIcc hr
  · evt [hr, hA]; exact hA.mono left_mem_uIcc hr
  · evt [hz, hf, hr]
    have sub := uIcc_subset_uIcc_left hr
    exact fun u hu => (hf.sol u hu).2.sub ((hz _ (sub hu)).mono sub)
  · intro u hu
    have hut := mem_of_prefix hr hu
    refine remainder hδ (Ev.forall_imp.mp hs u hu) (dg u hut) fun y hy => ?_
    have h := hv u hut y hy
    exact ⟨h.1.mono (·.differentiableAt), h.2⟩
  · simpa using dx

-- begin internal

private theorem tiny_prop [FiniteDimensional ℝ E]
    (hB : Ev (Coeff B s t))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → OdeTiny G (B r - A r)) :
    OdeTiny G (prop B s t - prop A s t) := by
  refine tiny_op fun x hx => ?_
  have e : Ev ((prop B s t - prop A s t) x =
      flow (fun r y => B r y) s t x - prop A s t x) := by
    evt [hB]; rw [sub_apply, hB.prop_apply]
  suffices k : OdeTiny G (flow (fun r y => B r y) s t x - prop A s t x) by dominance only [e, k]
  -- Track reference trajectory (prop A applied to x) with coefficient B.
  refine (stable_path (z := fun r => prop A s r x) (g := fun r => A r (prop A s r x))
    hlen hA hprop ?_ ?_ ?_ ?_ ?_).2 t (.all right_mem_uIcc)
  · exact hA.mono fun h r hr =>
      ((h.mono left_mem_uIcc hr).hasDerivAt_apply x).hasDerivWithinAt
  · exact hA.mono fun h => h.cont.clm_apply (h.continuousOn_prop.clm_apply continuousOn_const)
  · simp only [prop_self, ContinuousLinearMap.id_apply, sub_self]
    dominance only
  · intro r hr
    change OdeTiny G ((B r - A r) (prop A s r x))
    dominance only [eval_bound (B r - A r) (prop A s r x), eval_bound (prop A s r) x,
      h r hr, hprop r hr s (.all left_mem_uIcc), hx]
  · intro r hr y _
    refine ⟨?_, ?_⟩
    · evt [hr, hB]
      exact (hB.mono left_mem_uIcc hr).joint y
    · simpa only [ContinuousLinearMap.fderiv] using h r hr

-- end internal

/-- Stability of the propagator (forward subintervals) to tiny coefficient perturbations. -/
theorem tiny_prop_sub_prop [FiniteDimensional ℝ E]
    (hB : Ev (Coeff B s t))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → OdeTiny G (B r - A r))
    (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s r)) :
    OdeTiny G (prop B u r - prop A u r) := /-impl-/ by
  have hut := mem_of_prefix hr hu
  refine tiny_prop (hlen.mono_left ?_) ?_ ?_ ?_ (fun a ha => h a (mem_of_subinterval hut hr ha))
  · evt [hut, hr]; exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hut hr)
  · evt [hut, hr, hA]; exact hA.mono hut hr
  · exact fun a ha b hb => hprop a (mem_of_subinterval hut hr ha)
      b (mem_of_subinterval (mem_between_left hu ha) (.all right_mem_uIcc) hb)
  · evt [hut, hr, hB]; exact hB.mono hut hr

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
