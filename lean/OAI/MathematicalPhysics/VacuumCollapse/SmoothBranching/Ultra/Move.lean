module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove

/-!
# A parametric ODE bound

Suppose `X` is a curve family solving `X' = f(a, u, X)` on the unit interval,
with external parameter `a`. Assume zoom-jet control of `f` on one trajectory,
zoom-jet control of the initial data modulo constants, and the Gronwall bound
`exp ‖d_x f‖` controlled on the trajectory, using just the partial derivative
in the state.

Then the endpoint map also has zoom-jet control modulo constants at that
parameter (`zoom_param`). No parametric regularity of the solution map
is assumed. Also: a purely qualitative version `contDiffAt_param`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Move

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ContDiff FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "unit" => Icc (0 : ℝ) 1

/-! ### First, parameter only in the initial data -/

section

variable {v : ℝ × F → F} [CompleteSpace F]

-- Compare a solution, not known a priori to stay in the domain, with a living flow.

private theorem eq_solution {x : F} (hl : (odeC v).Lives 0 x 1)
    {δ : ℝ → F} (he : δ 0 = x) (hd : ∀ u ∈ unit, HasDerivAt δ (v (u, δ u)) u) :
    ∀ u ∈ unit, (odeC v).flow 0 x u = δ u := by
  have h := (odeC_good v).sol_segment hl
  rw [uIcc_of_le zero_le_one] at h
  have hγ : (ode univ v).Sol ((odeC v).flow 0 x) unit := fun u hu =>
    ⟨trivial, (h u hu).2⟩
  have hδ : (ode univ v).Sol δ unit := fun u hu =>
    ⟨trivial, (hd u hu).hasDerivWithinAt⟩
  exact Evolution.induction_clopen isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) _
    (((odeC v).flow_self 0 x).trans he.symm)
    (fun u hu => (OdeAt.of_contDiffAt (h u hu).1).unique_local
      isPreconnected_Icc hγ hδ hu)
    (fun u hu hf => isClosed_diagonal.mem_of_frequently_of_tendsto hf
      ((ode_continuousOn hγ u hu).prodMk_nhds (ode_continuousOn hδ u hu)))

variable {a : E} {i : E → F} {Y : E → ℝ → F}

private def Germ (a : E) (v : ℝ × F → F) (i : E → F) (Y : E → ℝ → F) : Prop :=
  ∀ᶠ θ in 𝓝 a, Y θ 0 = i θ ∧ ∀ u ∈ unit, HasDerivAt (Y θ) (v (u, Y θ u)) u

omit [NormedSpace ℝ E] in
private theorem solution_germ (hy : Germ a v i Y)
    (hv : ∀ u ∈ unit, ContDiffAt ℝ 1 v (u, Y a u)) (hi : ContinuousAt i a) :
    (odeC v).Lives 0 (i a) 1 ∧
    ∀ᶠ θ in 𝓝 a, ∀ u ∈ unit, (odeC v).flow 0 (i θ) u = Y θ u := by
  unfold Germ at hy
  have h := hy.self_of_nhds
  have hs : (odeC v).Sol (Y a) unit := fun u hu =>
    ⟨hv u hu, (h.2 u hu).hasDerivWithinAt⟩
  have hl := (odeC_good v).lives_of_sol isPreconnected_Icc hs
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [h.1] at hl
  have ht : ContinuousAt (fun θ => (0, i θ, 1) : E → ℝ × F × ℝ) a :=
    continuousAt_const.prodMk (hi.prodMk continuousAt_const)
  have hn : ∀ᶠ θ in 𝓝 a, (odeC v).Lives 0 (i θ) 1 :=
    ht ((odeC_good v).isOpen_flowSet.mem_nhds hl)
  exact ⟨hl, (hn.and hy).mono fun _ ⟨hl, he, hd⟩ => eq_solution hl he hd⟩

private theorem solution_cd (hy : Germ a v i Y)
    (hv : ∀ u ∈ unit, ContDiffAt ℝ ∞ v (u, Y a u)) (hi : ContDiffAt ℝ ∞ i a) :
    ContDiffAt ℝ ∞ (fun θ => Y θ 1) a := by
  obtain ⟨hl, he⟩ := solution_germ hy (fun u hu => (hv u hu).of_le (by simp))
    hi.continuousAt
  have hm : ContDiffAt ℝ ∞ (odeC v).flowMap (0, i a, 1) := by
    apply (odeC_good v).contDiffAt_flowMap hl (by simp) (by simp)
    rw [uIcc_of_le zero_le_one]
    intro u hu
    unfold odeC at he
    rw [he.self_of_nhds u hu]
    exact hv u hu
  exact (hm.comp (f := fun θ => (0, i θ, 1)) a
    (contDiffAt_const.prodMk (hi.prodMk contDiffAt_const))).congr_of_eventuallyEq
    (he.mono fun _ hi => (hi 1 (right_mem_Icc.mpr zero_le_one)).symm)

end

variable {b : Budget} {k : Hy ℕ} {B : Hy ℝ}

private theorem recenter {v : Hy (E → F)} {a : Hy E} (h : ZoomAt b k B v a) :
    ZoomAt b k B (fun θ => v θ - v a) a :=
  h.sub (.const h.val)

private theorem solution_zoom [CompleteSpace F]
    {a : Hy E} {v : Hy (ℝ × F → F)} {i : Hy (E → F)} {Y : Hy (E → ℝ → F)}
    (hk : Ev (1 ≤ k)) (hp : b.PowClosed k) (hy : Ev (Germ a v i Y))
    (hv : ∀ u : Hy ℝ, Ev (u ∈ unit) → ZoomAt b k B v (u, Y a u))
    (hi : ZoomAt b k B (fun θ => i θ - i a) a)
    (hd : ∀ u : Hy ℝ, Ev (u ∈ unit) → Real.exp ‖odeDx v (u, Y a u)‖ ≲[b] 1) :
    ZoomAt b k B (fun θ => Y θ 1 - Y a 1) a := by
  have hc : Ev (∀ u ∈ unit, ContDiffAt ℝ 1 v (u, Y a u)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    simpa only [Nat.cast_one] using ((hv u hu).jet_one hk).cd
  have hc' : Ev (ContinuousAt i a) := by
    filter_upwards [hi.cd] with _ hi
    have h : ContinuousAt (fun θ => i θ - i a + i a) a :=
      hi.continuousAt.add continuousAt_const
    simpa only [sub_add_cancel] using h
  have hg := ((hy.and hc).and hc').mono fun h => solution_germ h.1.1 h.1.2 h.2
  unfold odeC at hg
  have leg : Leg b {p | ContDiffAt ℝ 1 v p} v 0 (i a) 1 := by
    refine .of_exp (.of_forall (odeC_good _)) hg.left (.const _) ?_ ?_
    · filter_upwards [hc, hg.right] with _ hc he
      rw [uIcc_of_le zero_le_one]
      intro u hu
      rw [he.self_of_nhds u hu]
      exact hc u hu
    · simp only [uIcc_of_le zero_le_one, sub_zero, abs_one, mul_one]
      intro u hu
      refine .trans (.of_ev_eq ?_) (hd u hu)
      filter_upwards [hu, hg.right] with _ hu he
      rw [he.self_of_nhds u hu]
  have hj : ZoomAt b k B (fun p => (odeC v).flowMap p - i a) (0, i a, 1) := by
    apply leg.zoom hk hp
    simp only [uIcc_of_le zero_le_one]
    intro u hu
    refine (hv u hu).congr_point ?_
    filter_upwards [hu, hg.right] with _ hu he
    rw [he.self_of_nhds u hu]
  have hcomp : ZoomAt b k B (fun θ => (odeC v).flow 0 (i θ) 1 - i a) a := by
    refine hj.comp_centered (f := fun θ => (0, i θ, 1)) ?_ hp
    simp only [Prod.mk_sub_mk, sub_self]
    exact .prodMk .zero (hi.prodMk .zero)
  apply (recenter hcomp).congr
  unfold odeC
  filter_upwards [hg.right] with _ he
  filter_upwards [he] with θ h
  rw [sub_sub_sub_cancel_right, h 1 (right_mem_Icc.mpr zero_le_one),
    he.self_of_nhds 1 (right_mem_Icc.mpr zero_le_one)]

/-! ### Augmenting the state

Include the parameter in the state, as a frozen coordinate. In doing so,
give it a factor `c` (large, but within budget), so that coupling from
parameter into dynamics is weak and doesn't spoil the exponential bound.
-/

private def read (c : ℝ) (p : ℝ × E × F) := (c⁻¹ • p.2.1, p.1, p.2.2)

private def aug (c : ℝ) (f : E × ℝ × F → F) (p : ℝ × E × F) : E × F :=
  (0, f (read c p))

section

variable {a : E} {c : ℝ} {f : E × ℝ × F → F} {i : E → F} {X : E → ℝ → F}

private theorem germ_aug (hc : c ≠ 0)
    (hx : ∀ᶠ θ in 𝓝 a, X θ 0 = i θ ∧ ∀ u ∈ unit, HasDerivAt (X θ) (f (θ, u, X θ u)) u) :
    Germ a (aug c f) (fun θ => (c • θ, i θ)) (fun θ u => (c • θ, X θ u)) := by
  unfold Germ
  filter_upwards [hx] with θ h
  refine ⟨Prod.ext rfl h.1, fun u hu => ?_⟩
  simp only [aug, read, inv_smul_smul₀ hc]
  exact ((hasFDerivAt_const (c • θ) _).prodMk (hasFDerivAt_id _)).comp_hasDerivAt u (h.2 u hu)

/-- Smooth endpoint despite no continuity in parameters being assumed
for `X`: smooth data and local uniqueness suffice. -/
theorem contDiffAt_param [CompleteSpace E] [CompleteSpace F]
    (hx : ∀ᶠ θ in 𝓝 a, X θ 0 = i θ ∧
      ∀ u ∈ Icc 0 1, HasDerivAt (X θ) (f (θ, u, X θ u)) u)
    (hf : ∀ u ∈ Icc 0 1, ContDiffAt ℝ ∞ f (a, u, X a u))
    (hi : ContDiffAt ℝ ∞ i a) :
    ContDiffAt ℝ ∞ (fun θ => X θ 1) a := by
  refine (solution_cd (germ_aug one_ne_zero hx) (fun u hu => ?_)
    ((contDiffAt_id.const_smul (1 : ℝ)).prodMk hi)).snd
  refine contDiffAt_const.prodMk (ContDiffAt.comp (g := f) (f := read 1) _ ?_ ?_)
  · simpa only [read, inv_smul_smul₀ one_ne_zero] using hf u hu
  · exact (contDiffAt_id.snd.fst.const_smul (1 : ℝ)⁻¹).prodMk
      (contDiffAt_id.fst.prodMk contDiffAt_id.snd.snd)

-- The partial state-derivative cost in augmented variables increases by
-- at most 1, since a unit step of augmented state changes parameter only by 1/c.

private theorem dx_aug {u : ℝ} {x : F} (hc : 0 < c)
    (hf : DifferentiableAt ℝ f (a, u, x))
    (hd : ‖fderiv ℝ f (a, u, x)‖ ≤ c) :
    ‖odeDx (aug c f) (u, c • a, x)‖ ≤ 1 + ‖fderiv ℝ (fun y => f (a, u, y)) x‖ := by
  let L := fderiv ℝ f (a, u, x)
  let M := fderiv ℝ (fun y => f (a, u, y)) x
  have hM (d : F) : L (0, 0, d) = M d := by
    have h := hf.hasFDerivAt.comp (f := fun y => (a, u, y)) x
      ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _)))
    exact congrArg (fun A : F →L[ℝ] F => A d) h.fderiv.symm
  refine opNorm_le_bound _ (by positivity) ?_
  rintro ⟨b, d⟩
  have hf' : HasFDerivAt f L (read c (u, c • a, x)) := by
    simp only [read, inv_smul_smul₀ hc.ne']
    exact hf.hasFDerivAt
  have h := hf'.comp (f := fun p => read c (u, p)) (c • a, x)
    ((hasFDerivAt_fst.const_smul c⁻¹).prodMk ((hasFDerivAt_const ..).prodMk hasFDerivAt_snd))
  have he : odeDx (aug c f) (u, c • a, x) (b, d) = (0, L (c⁻¹ • b, 0, d)) :=
    congrArg (fun A : E × F →L[ℝ] E × F => A (b, d))
      ((hasFDerivAt_const 0 _).prodMk h).fderiv
  have hs : L (c⁻¹ • b, 0, d) = L (c⁻¹ • b, 0, 0) + M d := by
    rw [← hM, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [he, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), hs, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ((L.le_of_opNorm_le hd _).trans ?_)
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))))
  rw [Prod.norm_mk, Prod.mk_zero_zero, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹), mul_inv_cancel_left₀ hc.ne']
  exact le_max_left ..

end

private theorem id_center (p : Hy E) :
    ZoomAt b k B (fun y => y - p) p := by
  apply ZoomAt.of_jet
  refine JetAt.affine_of_val (L := .id ℝ E) (.const _) ?_
  simp only [id_apply, sub_self, norm_zero]
  exact .zero

variable {a : Hy E} {f : Hy (E × ℝ × F → F)}

private theorem zoom_aug {c u : Hy ℝ} {x : Hy F}
    (hp : b.PowClosed k) (hc : Ev (1 ≤ c))
    (hf : ZoomAt b k B f (a, u, x)) :
    ZoomAt b k B (aug c f) (u, c • a, x) := by
  have hc' : c⁻¹ ≲[b] 1 := .of_le (hc.mono (by intros; positivity))
    (hc.mono (fun hi => inv_le_one_of_one_le₀ hi))
  let p : Hy (ℝ × E × F) := (u, c • a, x)
  have hf' : ZoomAt b k B f (read c p) := hf.congr_point (hc.mono fun hi => by
    simp only [p, read, inv_smul_smul₀ (by positivity : c ≠ 0)])
  refine ZoomAt.prodMk .zero (hf'.comp_centered ?_ hp)
  have hj := id_center (b := b) (k := k) (B := B) p
  simp only [read, Prod.mk_sub_mk, ← smul_sub]
  exact (hj.snd.fst.const_smul hc').prodMk (hj.fst.prodMk hj.snd.snd)

/-- Zoom endpoint estimate for parameterized IVPs. The parameter space
and the state space may both be infinite dimensional. -/
theorem zoom_param [CompleteSpace E] [CompleteSpace F]
    {i : Hy (E → F)} {X : Hy (E → ℝ → F)}
    (hk : Ev (1 ≤ k)) (hp : b.PowClosed k)
    (hx : Ev (∀ᶠ θ in 𝓝 a, X θ 0 = i θ ∧
      ∀ u ∈ Icc 0 1, HasDerivAt (X θ) (f (θ, u, X θ u)) u))
    (hf : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 1) → ZoomAt b k B f (a, u, X a u))
    (hi : ZoomAt b k B (fun θ => i θ - i a) a)
    (hd : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 1) →
      Real.exp ‖fderiv ℝ (fun y => f (a, u, y)) (X a u)‖ ≲[b] 1) :
    ZoomAt b k B (fun θ => X θ 1 - X a 1) a := by
  obtain ⟨C, hC, hpos, h⟩ := jetAt_uniform b (· ∈ unit) (fun _ => 1)
    (fun _ => 1) (fun _ => f) (fun u => (a, u, X a u))
    fun u hu => (hf u hu).jet_one hk
  simp only [Nat.cast_one, abs_one, mul_one] at h
  let c : Hy ℝ := C + 1
  have hc : Ev (1 ≤ c) := hpos.mono fun hi => le_add_of_nonneg_left hi.le
  have hc' : Ev (0 < c) := hc.mono fun hi => zero_lt_one.trans_le hi
  have hy := (hc'.and hx).mono fun h => germ_aug h.1.ne' h.2
  refine (solution_zoom hk hp hy (fun u hu => zoom_aug hp hc (hf u hu)) ?_ ?_).snd
  · simp only [Prod.mk_sub_mk, ← smul_sub]
    exact ((id_center a).const_smul (hC.add .rfl)).prodMk hi
  · intro u hu
    refine .trans (.of_le (.of_forall (Real.exp_pos _).le) ?_)
      (Budget.Bound.mul_left (.const (Real.exp 1)) (hd u hu))
    filter_upwards [h, hc', hu] with _ h hc hu
    obtain ⟨hf, hb⟩ := h u hu
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (dx_aug hc hf.differentiableAt_one
      (((fderiv_le_jnorm le_rfl).trans hb).trans (le_add_of_nonneg_right zero_le_one)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Move
