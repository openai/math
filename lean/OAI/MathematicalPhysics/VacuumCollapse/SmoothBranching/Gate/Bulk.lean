module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Quad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Ring.Periodic

/-!
# Bulk negativity by an escape weight

Abstract, finite-dimensional part of the gate energy argument; see
`Gate.Bulk.weight`, `Gate.Bulk.robust`. On a compact cell for a periodic reference operator we
are given a flux `J` and a formal divergence (or bulk) `D`, quadratic in state. The
goal is a periodic weight `exp φ` making the weighted divergence strictly negative.
There is a marked set ("pin", zero set of the continuous `gap ≥ 0`).

* On the pin, a test differential dz pairs nonpositively with the flux.
  A preliminary potential φ₀ already makes the bulk strictly negative
  in the exceptional case dz(J)=0. So adding Kz for K large gives strict
  negativity on the pin, including exceptional directions.
* Off the pin, add an escape potential: given ε>0 and L large, its differential
  pairs with flux to at most (ε − L gap) times time-component. With judicious
  choices (ε=1/L, L large) this gives strict negativity everywhere.
* This strict inequality persists with losses for errors and parameter deviations.

All three steps are the same compactness penalty lemma. The marker z and the
potential φ₀ are elementary; the escape hypothesis is geometric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Bulk

set_option autoImplicit false

noncomputable section

open Filter Set Function

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

@[expose] public def Potential (τ : V 4) (φ : V 4 → ℝ) : Prop :=
  Periodic φ τ ∧ ContDiff ℝ 1 φ

variable {τ : V 4} {φ ψ : V 4 → ℝ}

public theorem Potential.add (h : Potential τ φ) (g : Potential τ ψ) : Potential τ (φ + ψ) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem Potential.smul (h : Potential τ φ) (c : ℝ) : Potential τ (c • φ) :=
  ⟨h.1.smul c, h.2.const_smul c⟩

public theorem Potential.d (h : Potential τ φ) : Differentiable ℝ φ :=
  h.2.differentiable (by simp)

theorem Potential.cont (h : Potential τ φ) : Continuous (fderiv ℝ φ) :=
  h.2.continuous_fderiv (by simp)

/-! ## Building a weight with strictly negative bulk -/

variable {S : Set W}

/-- On the pin. -/
theorem weight_on_pin {z : V 4 → ℝ}
    {loc : X → V 4} {J : X → W → V 4} {D : X → W → ℝ}
    (hS : ClosedConic S) (hl : Continuous loc) (hJ : Quad J) (hD : Quad D)
    (hφ : Potential τ φ) (hz : Potential τ z)
    (pin : ∀ x, ∀ w ∈ S, w ≠ 0 →
      fderiv ℝ z (loc x) (J x w) ≤ 0 ∧
      (fderiv ℝ z (loc x) (J x w) = 0 → D x w + fderiv ℝ φ (loc x) (J x w) < 0)) :
    ∃ f, Potential τ f ∧
      ∀ x, ∀ w ∈ S, w ≠ 0 → D x w + fderiv ℝ f (loc x) (J x w) < 0 := by
  have hF := hD.add (hJ.map (hφ.cont.comp hl))
  have hG := (hJ.map (hz.cont.comp hl)).neg
  obtain ⟨K, hK⟩ := (hS.penalty hF hG Quad.zero (by
    intro x w hw hw0
    obtain ⟨hle, hlt⟩ := pin x w hw hw0
    exact ⟨neg_nonneg.mpr hle, fun h => hlt (neg_eq_zero.mp h)⟩)).exists
  refine ⟨φ + K • z, hφ.add (hz.smul K), ?_⟩
  intro x w hw hw0
  rw [fderiv_add (hφ.d _) ((hz.smul K).d _), fderiv_const_smul (hz.d _),
    add_apply, smul_apply, smul_eq_mul,
    ← add_assoc, ← lt_neg_iff_add_neg]
  simpa only [mul_zero, add_zero, comp_apply, mul_neg] using hK x w hw hw0

/-- Now on the whole cell. -/
public theorem weight {z : V 4 → ℝ} {gap : X → ℝ}
    {loc : X → V 4} {J : X → W → V 4} {D : X → W → ℝ}
    (hS : ClosedConic S) (hl : Continuous loc) (hJ : Quad J) (hD : Quad D)
    (pos : ∀ x w, w ≠ 0 → 0 < J x w 0)
    (cg : Continuous gap) (hg : ∀ x, 0 ≤ gap x)
    (hφ : Potential τ φ) (hz : Potential τ z)
    (pin : ∀ x, gap x = 0 → ∀ w ∈ S, w ≠ 0 →
      fderiv ℝ z (loc x) (J x w) ≤ 0 ∧
      (fderiv ℝ z (loc x) (J x w) = 0 → D x w + fderiv ℝ φ (loc x) (J x w) < 0))
    (escape : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ f, Potential τ f ∧
      ∀ x w, fderiv ℝ f (loc x) (J x w) ≤ (ε - L * gap x) * J x w 0) :
    ∃ f, Potential τ f ∧
      ∀ x, ∀ w ∈ S, w ≠ 0 → D x w + fderiv ℝ f (loc x) (J x w) < 0 := by
  let P := {x | gap x = 0}
  have : CompactSpace P :=
    isCompact_iff_compactSpace.mp (isClosed_eq cg continuous_const).isCompact
  have c : Continuous (Subtype.val : P → X) := continuous_subtype_val
  obtain ⟨g, hg₁, hg₂⟩ := weight_on_pin hS (hl.comp c) (hJ.pull c) (hD.pull c)
    hφ hz (fun x => pin x x.prop)
  have hF := hD.add (hJ.map (hg₁.cont.comp hl))
  have hH := hJ.coord 0
  have hG := hH.scale cg
  obtain ⟨L, hL, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hS.penalty hF hG hH (by
    intro x w hw hw0
    have hp := pos x w hw0
    refine ⟨mul_nonneg (hg x) hp.le, fun hz => ?_⟩
    exact hg₂ ⟨x, (mul_eq_zero.mp hz).resolve_right hp.ne'⟩ w hw hw0))).exists
  obtain ⟨f, hf, hf'⟩ := escape L⁻¹ (inv_pos.mpr hL) L
  refine ⟨g + f, hg₁.add hf, ?_⟩
  intro x w hw hw0
  specialize h x w hw hw0
  rw [fderiv_add (hg₁.d _) (hf.d _), add_apply, ← add_assoc]
  apply lt_of_le_of_lt (add_le_add_right (hf' x w) _)
  rw [sub_mul, mul_assoc, ← add_sub_assoc, sub_neg]
  exact h

/-! ## Robustness, allowing parameter perturbations and source errors -/

public structure Bounds (K δ : ℝ) (deep : Prop) (s e : ℝ) (J : V 4) (D : ℝ) : Prop where
  lower : s ^ 2 ≤ K * J 0
  upper : ‖J‖ ≤ K * s ^ 2
  coarse : D ≤ K * (J 0 + e ^ 2)
  decay : deep → D ≤ -δ * J 0 + K * e ^ 2

private theorem bounds_of_penalty {K s e d D : ℝ} {J : V 4}
    (hK : 0 < K) (hj : 0 ≤ J 0)
    (h₁ : s ^ 2 ≤ K * J 0) (h₂ : ‖J‖ ≤ K * s ^ 2)
    (h : D + K⁻¹ * J 0 ≤ K * (min d 1 * J 0 + e ^ 2)) :
    Bounds K (K⁻¹ / 2) (d ≤ K⁻¹ / 2 / K) s e J D := by
  refine ⟨h₁, h₂, ?_, ?_⟩
  · have hmin : min d 1 * J 0 ≤ J 0 :=
      mul_le_of_le_one_left hj (min_le_right _ _)
    exact (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hK).le hj)).trans
      (h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hmin _) hK.le))
  · intro hd
    have hmin : K * min d 1 ≤ K⁻¹ / 2 :=
      (le_div_iff₀' hK).mp ((min_le_left d 1).trans hd)
    linarith only [h, mul_le_mul_of_nonneg_right hmin hj]

/-- Applied with `d` the distance to reference parameters. Now J and D are the
*already weighted* flux and bulk. -/
public theorem robust {d : X → ℝ} {J : X → W → V 4} {D : X → W × Y → ℝ}
    (hS : ClosedConic S) (cd : Continuous d) (hd : ∀ x, 0 ≤ d x)
    (hJ : Quad J) (hD : Quad D)
    (pos : ∀ x w, w ≠ 0 → 0 < J x w 0)
    (neg : ∀ x, d x = 0 → ∀ w ∈ S, w ≠ 0 → D x (w, 0) < 0) :
    ∃ K δ ε : ℝ, 0 < K ∧ 0 < δ ∧ 0 < ε ∧
      ∀ x, ∀ w ∈ S, ∀ y, Bounds K δ (d x ≤ ε) ‖w‖ ‖y‖ (J x w) (D x (w, y)) := by
  have nn x w : 0 ≤ J x w 0 := by
    rcases eq_or_ne w 0 with rfl | h
    · rw [hJ.at_zero]; exact le_rfl
    exact (pos x w h).le
  have hH : Quad (fun x (p : W × Y) => J x p.1 0) :=
    (hJ.coord 0).pre (ContinuousLinearMap.fst ℝ W Y)
  let G x (p : W × Y) := min (d x) 1 * J x p.1 0 + ‖p.2‖ ^ 2
  have hG : Quad G :=
    (hH.scale (cd.min continuous_const)).add
      (Quad.normSq.pre (ContinuousLinearMap.snd ℝ W Y))
  have penalty := (hS.prod ClosedConic.whole).penalty_le hD hG hH (by
    rintro x ⟨w, y⟩ hw h0
    have h1 := mul_nonneg (le_min (hd x) zero_le_one) (nn x w)
    have h2 := sq_nonneg ‖y‖
    refine ⟨add_nonneg h1 h2, fun h => ?_⟩
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp h
    have : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h4)
    subst y
    have hw' : w ≠ 0 := fun he => h0 (by rw [he]; rfl)
    have hd' : d x = 0 := by
      by_contra hn
      exact (mul_pos (lt_min ((hd x).lt_of_ne (Ne.symm hn)) zero_lt_one)
        (pos x w hw')).ne' h3
    exact neg x hd' w hw.1 hw')
  have lower := Quad.normSq.dominate (hJ.coord 0) pos
  have upper := hJ.norm.dominate Quad.normSq (fun _ _ h => pow_pos (norm_pos_iff.mpr h) 2)
  obtain ⟨K, hK, h₁, h₂, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (lower.and (upper.and penalty))).exists
  refine ⟨K, K⁻¹ / 2, K⁻¹ / 2 / K, hK, by positivity, by positivity, ?_⟩
  exact fun x w hw y => bounds_of_penalty hK (nn x w) (h₁ x w) (h₂ x w)
    (h x (w, y) ⟨hw, mem_univ _⟩)

omit [CompactSpace X] in
/-- Strict negativity of a homogeneous form away from zero is open. -/
public theorem isOpen_neg {F : X → W → ℝ} (hS : ClosedConic S) (hF : Quad F) :
    IsOpen {x | ∀ w ∈ S, w ≠ 0 → F x w < 0} := by
  let T := Metric.sphere (0 : W) 1 ∩ S
  have hT : IsCompact T := (isCompact_sphere _ _).inter_right hS.closed
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have h : {x} ×ˢ T ⊆ {p | F p.1 p.2 < 0} := by
    rintro ⟨y, w⟩ ⟨(rfl : y = x), hw, hw'⟩
    have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    exact hx w hw' (norm_pos_iff.mp (hn.symm ▸ one_pos))
  obtain ⟨U, V, hU, -, hxU, hTV, hUV⟩ := generalized_tube_lemma isCompact_singleton hT
    (isOpen_lt hF.cont continuous_const) h
  refine ⟨U, ?_, hU, hxU rfl⟩
  intro y hy w hw h0
  have hn : ‖w‖⁻¹ • w ∈ T :=
    ⟨by simp [norm_smul, h0], hS.smul _ hw⟩
  have hm : F y (‖w‖⁻¹ • w) < 0 := hUV (a := (y, _)) ⟨hy, hTV hn⟩
  rw [hF.smul, smul_eq_mul] at hm
  exact neg_of_mul_neg_right hm (sq_nonneg _)

/-! ## Potentials for the periodic pin

Two elementary C¹ extensions. Here τ is the period step in spacetime (typically
the period times the first basis vector).
-/

public theorem dot_bound : IsBoundedBilinearMap ℝ (fun p : V 4 × V 4 => p.1 ⬝ᵥ p.2) :=
  let L : V 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
  L.isBoundedBilinearMap

@[expose] public def timeProj : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

variable {γ k : ℝ → V 4}

theorem d_proj (ck : ContDiff ℝ 1 k) (x : V 4) :
    HasFDerivAt (k ∘ timeProj) (timeProj.smulRight (deriv k (x 0))) x :=
  ((ck.differentiable (by simp) (timeProj x)).hasDerivAt.hasFDerivAt).comp x
    timeProj.hasFDerivAt

/-- A periodic function with prescribed differential k along the pin curve. -/
public theorem marker
    (cγ : ContDiff ℝ 1 γ) (ck : ContDiff ℝ 1 k)
    (pγ : ∀ t, γ (t + τ 0) = γ t + τ) (pk : Periodic k (τ 0))
    (orth : ∀ t, k t ⬝ᵥ deriv γ t = 0) :
    ∃ z, Potential τ z ∧ ∀ x : V 4, x = γ (x 0) →
        ∀ v, fderiv ℝ z x v = k (x 0) ⬝ᵥ v := by
  refine ⟨fun x => k (x 0) ⬝ᵥ (x - γ (x 0)), ⟨?_, ?_⟩, ?_⟩
  · intro x
    dsimp
    rw [pk, pγ, add_sub_add_right_eq_sub]
  · exact dot_bound.contDiff.comp
      ((ck.comp timeProj.contDiff).prodMk (contDiff_id.sub (cγ.comp timeProj.contDiff)))
  · intro x hx v
    have hp := (d_proj ck x).prodMk ((hasFDerivAt_id x).sub (d_proj cγ x))
    have h := ((dot_bound.hasFDerivAt _).comp x hp).fderiv
    calc
      _ = k (x 0) ⬝ᵥ (v - v 0 • deriv γ (x 0)) +
          (v 0 • deriv k (x 0)) ⬝ᵥ (x - γ (x 0)) :=
        congrArg (fun L : V 4 →L[ℝ] ℝ => L v) h
      _ = _ := by
        rw [sub_eq_zero.mpr hx, dotProduct_zero, add_zero, dotProduct_sub, dotProduct_smul,
          orth, smul_zero, sub_zero]

/-- The log weight c log |k|². We will use c = minus the prolongation order,
to cancel commutator contributions. -/
public theorem logWeight (ck : ContDiff ℝ 1 k) (pk : Periodic k (τ 0))
    (hk : ∀ t, k t ⬝ᵥ k t ≠ 0) (c : ℝ) :
    ∃ φ, Potential τ φ ∧ ∀ x v,
      fderiv ℝ φ x v = (2 * c * (k (x 0) ⬝ᵥ deriv k (x 0)) /
        (k (x 0) ⬝ᵥ k (x 0))) * v 0 := by
  refine ⟨fun x => c • Real.log (k (x 0) ⬝ᵥ k (x 0)), ⟨?_, ?_⟩, ?_⟩
  · intro x
    dsimp
    rw [pk]
  · have h := ck.comp timeProj.contDiff
    exact ((dot_bound.contDiff.comp (h.prodMk h)).log (fun x => hk _)).const_smul c
  · intro x v
    have hp := (d_proj ck x).prodMk (d_proj ck x)
    have h := ((((dot_bound.hasFDerivAt _).comp x hp).log (hk _)).const_smul c).fderiv
    calc
      _ = c * ((k (x 0) ⬝ᵥ k (x 0))⁻¹ *
          (k (x 0) ⬝ᵥ (v 0 • deriv k (x 0)) + (v 0 • deriv k (x 0)) ⬝ᵥ k (x 0))) :=
        congrArg (fun L : V 4 →L[ℝ] ℝ => L v) h
      _ = _ := by
        rw [dotProduct_comm (v 0 • _), dotProduct_smul, smul_eq_mul]
        ring

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Bulk
