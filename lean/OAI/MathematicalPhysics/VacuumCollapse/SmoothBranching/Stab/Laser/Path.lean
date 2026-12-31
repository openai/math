module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Laser modulation paths

We work with genuine first derivatives of some finite-parametric solution
families. Often it is convenient to keep the paths just in the form
"data + channels" (the latter typically also functions on spacetime),
validating the derivative channels by secant convergence, possibly at
a lower norm/regularity. This file defines secant jet predicates to cross
API boundaries, plus some basic lemmas including the reparameterization
needed for tuning marks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped Topology ContDiff

/-- Laser path parameters: amplitude, detuning coordinates, allocator
coordinates and remaining marks. -/
abbrev Box (d o b : ℕ) := ℝ × V d × V o × V b

/-- Base point, direction, step length. -/
abbrev Seg (P : Type*) := P × P × ℝ

variable {P Q E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup E] [Module ℝ E]

def tip (s : Seg P) : P := s.1 + s.2.2 • s.2.1

/-- Difference quotient, or proposed derivative for a segment of length zero. -/
def rise (u : P → E) (du : P → P → E) (s : Seg P) : E :=
  if s.2.2 = 0 then du s.1 s.2.1 else s.2.2⁻¹ • (u (tip s) - u s.1)

def segMap (u : P → Q) (du : P → P → Q) (s : Seg P) : Seg Q :=
  (u s.1, rise u du s, s.2.2)

/-- Gauge-valued secant jets on an open set. We include continuity explicitly
to work with arbitrary parameter spaces. -/
structure Jets (q : Gauge E) (T : Set P) (u : P → E) (du : P → P → E) : Prop where
  mem (p : P) : p ∈ T → q.mem (u p)
  mem' (p : P) : p ∈ T → ∀ v, q.mem (du p v)
  cont (p : P) : p ∈ T → q.Tendsto u (𝓝 p) (u p)
  slope (p : P) : p ∈ T → ∀ v, q.Tendsto (rise u du) (𝓝 (p, v, 0)) (du p v)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local version; convergence tested through `n` derivatives
in the auxiliary variable (e.g. spacetime). -/
structure LocalJet (n : ℕ∞ω) (u : P → X → Y) (du : P → P → X → Y)
    (p : P) (x : X) : Prop where
  cont : TendsCAt n (𝓝 p) u (u p) x
  slope (v : P) : TendsCAt n (𝓝 (p, v, 0)) (rise u du) (du p v) x

/-! ## Reparameterization -/

theorem tip_zero (p v : P) : tip (p, v, 0) = p := by simp only [tip, zero_smul, add_zero]

theorem rise_zero (u : P → E) (du : P → P → E) (p v : P) :
    rise u du (p, v, 0) = du p v := ite_eq_left rfl

theorem tip_tendsto (p v : P) : Tendsto tip (𝓝 (p, v, 0)) (𝓝 p) := by
  have h : Continuous (@tip P _ _) :=
    continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)
  simpa only [tip_zero] using h.tendsto (p, v, 0)

theorem tip_segMap (u : P → Q) (du : P → P → Q) (s : Seg P) :
    tip (segMap u du s) = u (tip s) := by
  change u s.1 + s.2.2 • rise u du s = _
  by_cases h : s.2.2 = 0
  · simp only [tip, h, zero_smul, add_zero]
  · rw [rise, ite_eq_right h, smul_inv_smul₀ h, add_sub_cancel]

theorem rise_comp (f : Q → E) (df : Q → Q → E) (u : P → Q) (du : P → P → Q) :
    rise (f ∘ u) (fun p v => df (u p) (du p v)) = rise f df ∘ segMap u du := by
  funext s
  simp only [Function.comp_apply, rise]
  rw [tip_segMap]
  by_cases h : s.2.2 = 0
  · simp only [segMap, rise, h, ite_true]
  · simp only [segMap, h, ite_false]

omit [NormedSpace ℝ Q] in
theorem tendsto_ofNorm {ι : Type*} {f : ι → Q} {l : Filter ι} {x : Q} :
    Gauge.ofNorm.Tendsto f l x ↔ Tendsto f l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hp => (h _ (half_pos hp)).mono fun i hi => ?_,
    fun h ε hp => (h ε hp).mono fun i hi => ?_⟩
  · exact lt_of_le_of_lt ((dist_eq_norm ..).le.trans hi) (half_lt_self hp)
  · exact (dist_eq_norm ..).ge.trans hi.le

namespace Jets

variable {T : Set P} {u : P → Q} {du : P → P → Q}

theorem continuousAt (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) :
    ContinuousAt u p := tendsto_ofNorm.mp (h.cont p hp)

theorem rise_tendsto (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) (v : P) :
    Tendsto (rise u du) (𝓝 (p, v, 0)) (𝓝 (du p v)) := tendsto_ofNorm.mp (h.slope p hp v)

theorem segMap_tendsto (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) (v : P) :
    Tendsto (segMap u du) (𝓝 (p, v, 0)) (𝓝 (u p, du p v, 0)) :=
  ((h.continuousAt p hp).tendsto.comp (continuous_fst.tendsto (p, v, (0 : ℝ)))).prodMk_nhds
    ((h.rise_tendsto p hp v).prodMk_nhds (continuous_snd.snd.tendsto _))

theorem comp {q : Gauge E} {S : Set Q} {f : Q → E} {df : Q → Q → E}
    (hf : Jets q S f df) (hu : Jets .ofNorm T u du) (m : Set.MapsTo u T S) :
    Jets q T (f ∘ u) (fun p v => df (u p) (du p v)) where
  mem _ hp := hf.mem _ (m hp)
  mem' _ hp _ := hf.mem' _ (m hp) _
  cont p hp ε h := (hu.continuousAt p hp).tendsto.eventually (hf.cont _ (m hp) ε h)
  slope p hp v := by
    rw [rise_comp]
    exact fun ε h => (hu.segMap_tendsto p hp v).eventually (hf.slope _ (m hp) _ ε h)

theorem mono {q : Gauge E} {S : Set Q} {f : Q → E} {df : Q → Q → E}
    (hf : Jets q S f df) {s : Set Q} (h : s ⊆ S) : Jets q s f df :=
  ⟨fun p hp => hf.mem p (h hp), fun p hp => hf.mem' p (h hp),
   fun p hp => hf.cont p (h hp), fun p hp => hf.slope p (h hp)⟩

theorem slope_cont {q : Gauge E} {f : P → E} {df : P → P → E} (hf : Jets q T f df)
    (p : P) (hp : p ∈ T) (v : P) :
    q.Tendsto (Function.uncurry df) (𝓝 (p, v)) (df p v) := by
  have key : Tendsto (fun x : P × P => (x.1, x.2, (0 : ℝ))) (𝓝 (p, v)) (𝓝 (p, v, 0)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds)
  intro ε h
  simpa only [rise_zero, Function.uncurry] using key.eventually (hf.slope p hp v ε h)

end Jets

namespace LocalJet

variable {n : ℕ∞ω} {p : P} {x : X}

theorem of_le {u : P → X → Y} {du : P → P → X → Y} (h : LocalJet n u du p x)
    {m : ℕ∞ω} (hle : m ≤ n) : LocalJet m u du p x :=
  ⟨h.cont.of_le hle, fun v => (h.slope v).of_le hle⟩

theorem comp {f : Q → X → Y} {df : Q → Q → X → Y} {T : Set P}
    {u : P → Q} {du : P → P → Q}
    (hf : LocalJet n f df (u p) x) (hu : Jets .ofNorm T u du) (hp : p ∈ T) :
    LocalJet n (f ∘ u) (fun a v => df (u a) (du a v)) p x where
  cont := hf.cont.reindex (hu.continuousAt p hp)
  slope v := by
    rw [rise_comp]
    exact (hf.slope (du p v)).reindex (hu.segMap_tendsto p hp v)

end LocalJet

/-! ## Norm-valued paths -/

namespace Jets

variable {T : Set P} {u : P → Q} {du : P → P → Q}

theorem du_add (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) (v w : P) :
    du p (v + w) = du p v + du p w := by
  have lim : Tendsto (fun t : ℝ => p + t • v) (𝓝[≠] 0) (𝓝 p) := by
    have tlim : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := p)).add (tlim.smul (tendsto_const_nhds (x := v)))
  have step (x : ℝ → P) (hx : Tendsto x (𝓝[≠] 0) (𝓝 p)) (z : P) :
      Tendsto (fun t => rise u du (x t, z, t)) (𝓝[≠] 0) (𝓝 (du p z)) :=
    (h.rise_tendsto p hp z).comp
      (hx.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds)))
  refine tendsto_nhds_unique (step _ tendsto_const_nhds (v + w)) ?_
  refine ((step _ tendsto_const_nhds v).add (step _ lim w)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [rise, ite_eq_right ht, tip]
  rw [← smul_add, add_comm (_ - _), sub_add_sub_cancel, smul_add t, add_assoc]

theorem exists_clm (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) :
    ∃ m : P →L[ℝ] Q, ⇑m = du p := by
  let a : P →+ Q := {
    toFun := du p
    map_zero' := by
      simpa only [add_zero, left_eq_add] using h.du_add p hp 0 0
    map_add' := h.du_add p hp }
  have hc : Continuous ⇑a := continuous_iff_continuousAt.mpr fun v =>
    (tendsto_ofNorm.mp (h.slope_cont p hp v)).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact ⟨a.toRealLinearMap hc, rfl⟩

private theorem uniform {r : Set (P × ℝ)} [FiniteDimensional ℝ P]
    (h : ∀ x : P, r ∈ 𝓝 (x, 0)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : P, ‖x‖ ≤ 1 → (x, t) ∈ r := by
  obtain ⟨_, v, _, hv, h₁, h₂, hv'⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : P) 1)
      (isCompact_singleton (x := (0 : ℝ))) (isOpen_interior (s := r))
      (by
        rintro ⟨x, t⟩ ⟨_, (e : t = 0)⟩
        exact mem_interior_iff_mem_nhds.mpr (e ▸ h x))
  filter_upwards [hv.mem_nhds (h₂ (Set.mem_singleton _))] with t ht x hx
  exact interior_subset (hv' ⟨h₁ (mem_closedBall_zero_iff.mpr hx), ht⟩)

private theorem hasDeriv [FiniteDimensional ℝ P]
    (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T)
    {m : P →L[ℝ] Q} (em : ⇑m = du p) : HasFDerivAt u m p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have loc (v : P) :
      {s : P × ℝ | ‖rise u du (p, s) - m s.1‖ ≤ ε} ∈ 𝓝 (v, 0) := by
    have lim := ((h.rise_tendsto p hp v).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).sub
      ((m.continuous.comp continuous_fst).tendsto (v, 0))
    exact lim.norm.eventually (ge_mem_nhds (by
      simp only [Function.comp_apply, ← em, sub_self, norm_zero]
      exact he))
  have hx : Tendsto (fun x => ‖x - p‖) (𝓝 p) (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_self, norm_zero] using
      ((continuous_id'.sub (continuous_const (y := p))).norm.tendsto p)
  filter_upwards [hx.eventually (uniform loc)] with x h
  by_cases e : x = p
  · rw [e, sub_self, sub_self, m.map_zero, sub_self, norm_zero, norm_zero, mul_zero]
  have hp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  specialize h (‖x - p‖⁻¹ • (x - p)) (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne'])
  simp only [rise, tip, ite_eq_right hp.ne', smul_inv_smul₀ hp.ne', map_smul] at h
  rw [add_sub_cancel, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hp.le] at h
  exact (inv_mul_le_iff₀' hp).mp h

section
variable [FiniteDimensional ℝ P]

theorem differentiableAt (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) :
    DifferentiableAt ℝ u p := by
  obtain ⟨_, hm⟩ := h.exists_clm p hp
  exact (h.hasDeriv p hp hm).differentiableAt

theorem fderiv_eq (h : Jets .ofNorm T u du) (p : P) (hp : p ∈ T) :
    ⇑(fderiv ℝ u p) = du p := by
  obtain ⟨_, hm⟩ := h.exists_clm p hp
  rwa [(h.hasDeriv p hp hm).fderiv]

theorem contDiffOn (h : Jets .ofNorm T u du) (hT : IsOpen T) :
    ContDiffOn ℝ 1 u T := by
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen hT, contDiffOn_zero]
  refine ⟨fun p hp => (h.differentiableAt p hp).differentiableWithinAt, ?_,
    fun p hp => (continuousAt_clm_apply.mpr fun v => ?_).continuousWithinAt⟩
  · simp
  have hc : ContinuousAt (fun x => du x v) p :=
    (tendsto_ofNorm.mp (h.slope_cont p hp v)).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine hc.congr ?_
  filter_upwards [hT.mem_nhds hp] with x hx using congrFun (h.fderiv_eq x hx).symm v

end

theorem of_contDiffOn (hT : IsOpen T) (hu : ContDiffOn ℝ 1 u T)
    (hdu : ∀ p ∈ T, ⇑(fderiv ℝ u p) = du p) :
    Jets .ofNorm T u du where
  mem p _ := ⟨‖u p‖, le_rfl⟩
  mem' p _ v := ⟨‖du p v‖, le_rfl⟩
  cont _ hp := tendsto_ofNorm.mpr (hu.contDiffAt (hT.mem_nhds hp)).continuousAt
  slope p hp v := by
    rw [tendsto_ofNorm, Metric.tendsto_nhds, ← hdu p hp]
    intro ε he
    let δ := (ε / 2) / (‖v‖ + 1)
    have hp0 : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    have hδ : 0 < δ := div_pos (half_pos he) hp0
    have hn := hT.mem_nhds hp
    have h := hu.contDiffAt hn
    let a : Seg P := (p, v, 0)
    have c : ContinuousAt (fun s : Seg P => fderiv ℝ u s.1 s.2.1) a :=
      ((h.continuousAt_fderiv one_ne_zero).comp (continuous_fst.continuousAt (x := a))).clm_apply
        continuous_snd.fst.continuousAt
    have c₁ : ContinuousAt (fun s : Seg P => fderiv ℝ u p s.2.1) a :=
      continuousAt_const.clm_apply continuous_snd.fst.continuousAt
    have little := (h.hasStrictFDerivAt one_ne_zero).isLittleO.bound hδ
    filter_upwards [c.eventually (Metric.ball_mem_nhds _ he),
      (continuous_fst.tendsto a).eventually hn,
      c₁.eventually (Metric.ball_mem_nhds _ (half_pos he)),
      (continuous_snd.fst.tendsto a).norm.eventually
        (ge_mem_nhds (show ‖v‖ < ‖v‖ + 1 from lt_add_one _)),
      ((tip_tendsto p v).prodMk_nhds (continuous_fst.tendsto a)).eventually little]
        with s hs ht hb hnorm hsmall
    by_cases hz : s.2.2 = 0
    · rw [rise, ite_eq_left hz, ← hdu s.1 ht]
      exact hs
    · apply (dist_triangle _ (fderiv ℝ u p s.2.1) _).trans_lt
      rw [← add_halves ε]
      refine add_lt_add_of_le_of_lt ?_ hb
      have hs0 : 0 < ‖s.2.2‖ := norm_pos_iff.mpr hz
      rw [← mul_le_mul_iff_right₀ hs0, dist_eq_norm, ← norm_smul, smul_sub, rise, ite_eq_right hz,
          smul_inv_smul₀ hz, ← map_smul]
      have eq : tip s - s.1 = s.2.2 • s.2.1 := by rw [tip, add_sub_cancel_left]
      rw [eq, norm_smul] at hsmall
      refine hsmall.trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hnorm hδ.le).trans
        (div_mul_cancel₀ _ hp0.ne').le) hs0.le

end Jets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
