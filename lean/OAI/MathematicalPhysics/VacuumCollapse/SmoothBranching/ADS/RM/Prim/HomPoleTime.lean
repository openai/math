module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim.HomEdge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoTools

/-!
# The homotopy at the pole

Cartan equations of the retarded homotopy, and a maximum argument
for the correction on time-only modes (ADS `xlocal`).

In the parallel frame the defect of the homotopy identity involves a spatial
mean and an average over lag with a density φ. Also the homotopy itself on
temporal one-forms is lag integration with a cutoff b.

Two injectivity statements are needed to correct for the defect:

* A function fixed by this average, and annihilated by lag integration,
  is zero (`MeanLaw.fixed_zero`).
* A function satisfying the homogeneous delay equation
  `u' + φ * u = 0` is zero (used in `MeanLaw.delay_zero`).

Here functions can have twisted periodicity. The parallel frame itself
being periodic (even with a different period) allows a linear functional
of a putative nonzero mode to attain a nonzero maximum.

`Kit` packages the three dressed homotopy operators for the flat
connection, `Kit.Equations` their identities on smooth fields.
The defect `mean₀` is given by the dressed mean. The equations hold for
the path-seed after dressing by parallel transport. They are preserved
by reflection and averaging, so we will be able to symmetrize.

The mean has good vanishing properties for wall-odd fields. Without
parity restrictions we use a modification of the gradient adding
the mean times dt (`dPlus`). Provided the equations hold:

* the homotopy has no kernel on closed periodic one-forms;
* `dPlus` takes values in closed one-forms, and the composition of
  the homotopy with it has no kernel on periodic functions.

We transfer the kernel and Cartan properties to the cylinder
operators. Here we suppose that matrices implementing the homotopy
triple are given (`Pictures`). In particular:

* exact identities for the matrices; the defect in degrees zero
  and one vanishes on wall-odd fields valued in the stabilizer;
* `exists_pole`: now we suppose also that the degree-one homotopy is
  stationary of order −1 and that the mean is smoothing.
  Then we invert the above composition by the stationary calculus,
  as it's both injective and a smoothing perturbation of identity.
  This gives the pole operator L, a right inverse for the homotopy
  which takes values in closed forms. The kernel property makes
  such a right inverse unique and leads to an exact factorization
  of the identity minus L times the homotopy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim

set_option autoImplicit false

noncomputable section

section

open MeasureTheory Set Filter
open CEFE
open scoped ContDiff Topology Real FastInstances FastInstances.Normed

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration with a lag density. -/
def average (ρ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ l in Ioi (0 : ℝ), ρ l • f (t - l)

attribute [irreducible] average

variable [GeoCart]

/-- Value of a field in the parallel frame on the time axis. -/
def axis (u : ESU → TAlg) (t : ℝ) :=
  ESU.par (t, 1) (u (t, 1))

/-- Purely time dependent in the parallel frame. -/
def TimeOnly (u : ESU → TAlg) : Prop :=
  ∀ p, ESU.par p (u p) = axis u p.1

/-- The temporal test in the parallel frame. -/
def Timed (b : ℝ → ℝ) (H : Raw (Frm TAlg) TAlg) : Prop :=
  ∀ {f}, Cm ESU ∞ f → TimeOnly f → ∀ p,
    bare₀ p (H (onField (fun _ => timePut) f) p) = average b (axis f) p.1

/-- Formulas for the defect `D` in degree zero and for the homotopy `H`
itself in degree one on temporal input. -/
structure MeanLaw (φ b : ℝ → ℝ)
    (D : (ESU → TAlg) → ESU → TAlg) (H : (ESU → Frm TAlg) → ESU → TAlg) :
    Prop where
  cut : Lag.Cutoff φ b
  mean {u} (hu : Cm ESU ∞ u) (p) :
    ESU.par p (D u p) = Lag.mean φ (fun q => ESU.par q (u q)) p.1
  temporal : Timed b H

end

/-! ## Averaging over lag -/

section average

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem integrable_lag {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hs : ∀ l, ρ l ≠ 0 → l ≤ 1/4) {g : ℝ → E} (hg : Continuous g) :
    IntegrableOn (fun l => ρ l • g l) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun l => ρ l • g l) (Icc 0 (1/4)) :=
    (hc.smul hg).continuousOn.integrableOn_compact isCompact_Icc
  apply h.of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro l ⟨hl, hout⟩
  rw [show ρ l = 0 from not_ne_iff.mp fun e => hout ⟨le_of_lt hl, hs l e⟩, zero_smul]

public theorem map_average [CompleteSpace E] [CompleteSpace F] {ρ : ℝ → ℝ}
    (hc : Continuous ρ) (hs : ∀ l, ρ l ≠ 0 → l ≤ 1/4)
    (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (t) :
    L (average ρ g t) = average ρ (fun s => L (g s)) t := by
  have hg' : Continuous (fun l => g (t - l)) :=
    hg.comp (continuous_const.sub continuous_id)
  have h := integrable_lag hc hs hg'
  rw [average, average, ← L.integral_comp_comm h]
  simp only [map_smul]

end average

section maximum

variable {φ b : ℝ → ℝ} (cut : Lag.Cutoff φ b)
include cut

private theorem avg_interval (g : ℝ → ℝ) (t) :
    average φ g t = ∫ l in (0 : ℝ)..1/4, φ l * g (t - l) := by
  rw [intervalIntegral.integral_of_le (by norm_num), average]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  rintro l ⟨hl, hn⟩
  rw [show φ l = 0 from not_ne_iff.mp fun e => hn ⟨hl, (cut.supp e).2⟩, zero_smul]

private theorem avg_const (c t) : average φ (fun _ => c) t = (c : ℝ) := by
  rw [average]
  change (∫ l in Ioi (0 : ℝ), φ l * c) = c
  rw [integral_mul_const, cut.mass, one_mul]

private theorem continuous_product {g : ℝ → ℝ} (hg : Continuous g) (t) :
    Continuous (fun l => φ l * g (t - l)) :=
  cut.smooth.continuous.mul (hg.comp (continuous_const.sub continuous_id))

private theorem avg_lower {g : ℝ → ℝ} (hg : Continuous g) (t) (m : ℝ)
    (h : ∀ l ∈ Icc 0 (1/4), m ≤ g (t - l)) :
    m ≤ average φ g t := by
  rw [← avg_const cut m t, avg_interval cut, avg_interval cut]
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((cut.smooth.continuous.mul continuous_const).intervalIntegrable _ _)
    ((continuous_product cut hg t).intervalIntegrable _ _)
    (fun l hl => mul_le_mul_of_nonneg_left (h l hl) (cut.nonneg _))

private theorem avg_max {g : ℝ → ℝ} (hg : Continuous g)
    (M : ℝ) (h : ∀ s, g s ≤ M) (t) (eq : average φ g t = M)
    (l) (hl : l ∈ Ioo (1/16) (1/4)) : g (t - l) = M := by
  apply (h _).eq_or_lt.resolve_right
  intro hlt
  apply (eq.trans (avg_const cut M t).symm).not_lt
  rw [avg_interval cut, avg_interval cut]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (continuous_product cut hg t).continuousOn
    ((cut.smooth.continuous.mul continuous_const).continuousOn)
    (fun l _ => mul_le_mul_of_nonneg_left (h _) (cut.nonneg l))
    ⟨l, ⟨le_trans (by norm_num) hl.1.le, hl.2.le⟩, mul_lt_mul_of_pos_left hlt (cut.pos hl)⟩

/-- A positive maximum propagates along all lags in the open support.
Two lags therefore produce a long enough interval of maxima to test
against `b`. -/
private theorem fixed_max {g : ℝ → ℝ} (hg : Continuous g)
    (hfix : ∀ t, average φ g t = g t) (hb : ∀ t, average b g t = 0)
    (t : ℝ) (hpos : 0 < g t) (hmax : ∀ s, |g s| ≤ g t) : False := by
  have step (s) (hs : g s = g t) :=
    avg_max cut hg (g t) (fun u => (le_abs_self _).trans (hmax u)) s ((hfix s).trans hs)
  have plateau (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1/4) : g (t - 3/16 - l) = g t := by
    let r := (3/16 + l) / 2
    have h : r ∈ Ioo (1/16) (1/4) :=
      ⟨by unfold r; linarith only [hl], by unfold r; linarith only [hl']⟩
    rw [show t - 3/16 - l = t - r - r by unfold r; ring]
    exact step _ (step t rfl r h) r h
  apply mul_ne_zero cut.b_mass hpos.ne'
  refine Eq.trans ?_ (hb (t - 3/16))
  rw [← integral_mul_const, average]
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  change b l * g t = b l * g (t - 3/16 - l)
  by_cases e : b l = 0
  · rw [e, zero_mul, zero_mul]
  · rw [plateau l hl (cut.b_supp e)]

/-- With short delay, the derivative at a positive maximum
would have to be strictly negative. -/
private theorem delay_max {g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ t, HasDerivAt g (-average φ g t) t)
    (t : ℝ) (hpos : 0 < g t) (hmax : ∀ s, |g s| ≤ g t) : False := by
  have hm : IsLocalMax g t :=
    Eventually.of_forall fun s => (le_abs_self _).trans (hmax s)
  have hz := neg_eq_zero.mp (hm.hasDerivAt_eq_zero (hd t))
  apply not_le.mpr (half_pos hpos)
  rw [← hz]
  apply avg_lower cut hg
  rintro l ⟨hl, hl'⟩
  rcases hl.eq_or_lt with rfl|hlt
  · rw [sub_zero]; exact half_le_self hpos.le
  obtain ⟨s, -, e⟩ := exists_hasDerivAt_eq_slope g (fun t => -average φ g t)
    (sub_lt_self t hlt) hg.continuousOn (fun s _ => hd s)
  have hd' : -average φ g s ≤ g t :=
    neg_le.mp (avg_lower cut hg s _ (fun _ _ => (abs_le.mp (hmax _)).1))
  rw [e, sub_sub_cancel] at hd'
  have h := (div_le_iff₀ hlt).mp hd'
  linarith only [hpos, h, mul_le_mul_of_nonneg_left hl' hpos.le]

end maximum

section mean

/-! ## Twisted periodicity and maxima -/

private theorem range_compact {E : Type} [TopologicalSpace E] {f : ℝ → E} {T : ℝ}
    (hc : Continuous f) (hT : 0 < T) (hp : Function.Periodic f T) :
    IsCompact (range f) := by
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image hc

variable [GeoCart]

private def rot (s : ℝ) : TAlg →L[ℝ] TAlg :=
  let L := (ESU.par (s, 1)).toLinearMap
  ⟨L, L.continuous_of_finiteDimensional⟩

private theorem rot_axis (s t) (u) :
    rot s (axis u t) = rot (t + s) (u (t, 1)) :=
  (ESU.par_shift s (t, 1) _).symm

private theorem rot_per : Function.Periodic rot (2 * π) := by
  intro s
  apply ContinuousLinearMap.ext
  intro x
  change ESU.par (ESU.shift (2 * π) (s, 1)) x = ESU.par (s, 1) x
  rw [ESU.par_per]

private theorem rot_cont : Continuous rot :=
  continuous_clm_apply.mpr fun a =>
    (ESU.cm_par a).continuous.comp (continuous_id.prodMk continuous_const)

private theorem axis_cont {u} (hc : Continuous u) : Continuous (axis u) :=
  rot_cont.clm_apply (hc.comp (continuous_id.prodMk continuous_const))

private theorem zero_by_max [Period] {u} (hp : Per u)
    (hc : Continuous u) (ht : TimeOnly u)
    (h : ∀ (σ : TAlg →L[ℝ] ℝ) (t : ℝ), 0 < σ (axis u t) →
      (∀ s, |σ (axis u s)| ≤ σ (axis u t)) → False) :
    u = 0 := by
  funext p
  change u p = 0
  apply (ESU.par p).injective
  rw [map_zero, ht]
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  let σ : TAlg →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  change σ (axis u p.1) = 0
  by_contra hz
  let v := fun t => u (t, 1)
  have cv : IsCompact (range v) :=
    range_compact (hc.comp (continuous_id.prodMk continuous_const))
      Period.len_pos (fun t => hp (t, 1))
  have cr : IsCompact (range rot) :=
    range_compact rot_cont Real.two_pi_pos rot_per
  have test : Continuous (fun x : (TAlg →L[ℝ] TAlg) × TAlg => |σ (x.1 x.2)|) :=
    (σ.continuous.comp (continuous_fst.clm_apply continuous_snd)).abs
  obtain ⟨⟨_, _⟩, ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩, hm⟩ :=
    (cr.prod cv).exists_isMaxOn ((range_nonempty _).prod (range_nonempty _)) test.continuousOn
  have hmax (a b) : |σ (rot a (v b))| ≤ |σ (rot s (v t))| :=
    hm (show (rot a, v b) ∈ _ from ⟨mem_range_self a, mem_range_self b⟩)
  let τ := σ.comp (rot (s - t))
  have eq : τ (axis u t) = σ (rot s (v t)) := by
    change σ (rot (s - t) (axis u t)) = _
    rw [rot_axis, add_sub_cancel]
  have pos : 0 < |τ (axis u t)| := by
    rw [eq]
    exact (abs_pos.mpr hz).trans_le (hmax p.1 p.1)
  have le (b) : |τ (axis u b)| ≤ |τ (axis u t)| := by
    rw [eq]
    change |σ (rot (s - t) (axis u b))| ≤ _
    rw [rot_axis]
    exact hmax _ _
  rcases (abs_pos.mp pos).lt_or_gt with hn|hn
  · apply h (-τ) t (neg_pos.mpr hn)
    intro b
    rw [neg_apply, neg_apply,
      abs_neg, ← abs_of_neg hn]
    exact le b
  · exact h τ t hn fun b => (le b).trans (abs_of_pos hn).le

/-! ## Injectivity lemmas -/

namespace MeanLaw

variable {φ b D H} (h : MeanLaw φ b D H)
include h

public theorem time_D {u} (hu : Cm ESU ∞ u) : TimeOnly (D u) :=
  fun p => (h.mean hu p).trans (h.mean hu (p.1, 1)).symm

private theorem axis_D {u} (hu : Cm ESU ∞ u) (ht : TimeOnly u) (t) :
    axis (D u) t = average φ (axis u) t := by
  rw [axis, h.mean hu, show (fun q => ESU.par q (u q)) = (fun q => axis u q.1) from funext ht]
  simp only [Lag.mean, average, integral_const,
    probReal_univ, one_smul]

/-- Used to test for kernel elements of the homotopy among closed one-forms. -/
public theorem fixed_zero [Period] {u} (hp : Per u) (hu : Cm ESU ∞ u)
    (hd : D u = u) (hz : H (onField (fun _ => timePut) u) = 0) :
    u = 0 := by
  have ht : TimeOnly u := hd ▸ h.time_D hu
  have hc := axis_cont hu.continuous
  apply zero_by_max hp hu.continuous ht
  intro σ
  apply fixed_max h.cut (g := fun s => σ (axis u s)) (σ.continuous.comp hc)
  · intro t
    rw [← map_average h.cut.smooth.continuous (fun _ e => (h.cut.supp e).2) σ hc,
      ← h.axis_D hu ht, hd]
  · intro t
    rw [← map_average h.cut.b_cont (fun _ => h.cut.b_supp) σ hc]
    have e : average b (axis u) t = 0 := by
      calc
        _ = _ := (h.temporal hu ht (t, 1)).symm
        _ = 0 := by rw [hz, Pi.zero_apply, map_zero]
    rw [e, map_zero]

/-- Used to test a modification of the derivative for injectivity. -/
public theorem delay_zero [Period] {u} (hp : Per u) (hu : Cm ESU ∞ u)
    (hd : Cm ESU ∞ (D u))
    (htail : D u - H (onField (fun _ => timePut) (D u)) = u)
    (hdelay : ∀ t, HasDerivAt (axis u) (-axis (D u) t) t) :
    u = 0 := by
  have ht : TimeOnly u := by
    rw [← htail]
    intro p
    rw [axis, Pi.sub_apply, Pi.sub_apply,
      map_sub, map_sub, h.mean hu, h.mean hu]
    exact congrArg₂ (· - ·) rfl ((h.temporal hd (h.time_D hu) p).trans
      (h.temporal hd (h.time_D hu) (p.1, 1)).symm)
  have hc := axis_cont hu.continuous
  apply zero_by_max hp hu.continuous ht
  intro σ
  apply delay_max h.cut (g := fun s => σ (axis u s)) (σ.continuous.comp hc)
  intro t
  rw [← map_average h.cut.smooth.continuous (fun _ e => (h.cut.supp e).2) σ hc,
    ← h.axis_D hu ht, ← map_neg]
  exact σ.hasFDerivAt.comp_hasDerivAt t (hdelay t)

end MeanLaw

/-! ## The dressed mean -/

open Reflection Action ESU
open Action.ReflectionAPI

@[expose] public section

/-- Smoothed spatial mean in degree zero. -/
def mean₀ (φ : ℝ → ℝ) : Raw TAlg TAlg :=
  fun f p => dress₀ p (Lag.mean φ (onField bare₀ f) p.1)

/-- Defect of the homotopy formula in degree one. -/
def mean₁ (φ : ℝ → ℝ) : Raw (Frm TAlg) (Frm TAlg) :=
  onField (fun _ => timePut) ∘ mean₀ φ ∘ onField (fun _ => timeGet)

theorem bare_mean₀ (φ f p) :
    bare₀ p (mean₀ φ f p) = Lag.mean φ (onField bare₀ f) p.1 :=
  bare_dress₀ p _

theorem bare_mean₁ (φ f p) :
    bare₁ p (mean₁ φ f p) = timePut (Lag.mean φ (fun p => onField bare₁ f p 0) p.1) := by
  change lift1 (bare₀ p) (timePut (mean₀ _ _ p)) = _
  rw [lift_put, bare_mean₀]; rfl

omit [GeoCart] in
theorem mean_equiv (L : TAlg ≃ₗ[ℝ] TAlg) (φ f t) :
    Lag.mean φ (L ∘ f) t = L (Lag.mean φ f t) := by
  change Lag.mean _ (L.toContinuousLinearEquiv ∘ _) _ =
    L.toContinuousLinearEquiv _
  simp only [Lag.mean, Function.comp_apply, ContinuousLinearEquiv.integral_comp_comm,
    ← map_smul]

theorem bare_shift₀ (t p x) :
    bare₀ (shift t p) x = bare₀ (t, 1) (bare₀ p x) :=
  par_shift t p x

theorem bare_shift₁ (t p x) :
    bare₁ (shift t p) x = bare₁ (t, 1) (bare₁ p x) :=
  funext fun _ => bare_shift₀ ..

theorem bare_shift₂ (t p x) :
    bare₂ (shift t p) x = bare₂ (t, 1) (bare₂ p x) :=
  Prod.ext (funext fun _ => bare_shift₀ ..) (funext fun _ => bare_shift₀ ..)

omit [GeoCart] in
private theorem mean_shift (φ) (f : ESU → TAlg) (t s) :
    Lag.mean φ f (s + t) = Lag.mean φ (f ∘ shift t) s := by
  simp only [Lag.mean, Function.comp_apply, shift, add_sub_right_comm s t]

theorem mean₀_shift (φ f t) :
    mean₀ φ f ∘ shift t = mean₀ φ (f ∘ shift t) := by
  funext p
  apply inj_bare₀ (shift t p)
  rw [Function.comp_apply, bare_mean₀, bare_shift₀, bare_mean₀,
    show (shift t p).1 = p.1 + t from rfl, mean_shift]
  rw [show onField bare₀ f ∘ shift t = ESU.par (t, 1) ∘ onField bare₀ (f ∘ shift t) from
    funext fun _ => bare_shift₀ .., mean_equiv]
  rfl

theorem bare_pull (r : Reflection) (f) :
    onField bare₀ (r.pull turnAlg f) = parRef r ∘ onField bare₀ f ∘ r.map :=
  funext fun p => par_turnAlg r p _

section

variable [ReflectionAPI]

omit [GeoCart] in
private theorem mean_map (φ) (f : ESU → TAlg) (r : Reflection) (t) :
    Lag.mean φ (f ∘ r.map) t = Lag.mean φ f t := by
  have eq (s) : (∫ q, (f ∘ r.map) (s, q) ∂prob3) = ∫ q, f (s, q) ∂prob3 :=
    integral_space r (fun q => f (s, q))
  simp only [Lag.mean, eq]

theorem mean₀_pull (φ) (r : Reflection) (f) :
    mean₀ φ (r.pull turnAlg f) = r.pull turnAlg (mean₀ φ f) := by
  funext p
  apply inj_bare₀ p
  rw [bare_mean₀, bare_pull, mean_equiv, mean_map]
  rw [show p.1 = (r.map p).1 from rfl, ← bare_mean₀]
  exact (par_turnAlg r p _).symm

variable [IconAPI]

theorem mean₁_pull (φ) (r : Reflection) (f) :
    mean₁ φ (r.pull (turnOne turnAlg) f) = r.pull (turnOne turnAlg) (mean₁ φ f) := by
  unfold mean₁
  simp only [Function.comp_apply, inter_get.on_pull, mean₀_pull,
    (inter_put turns_A₀).on_pull]

end

section
variable [StabilizerAPI] [ReflectionAPI]

/-- Spatial means of wall reflected fields. In particular the defect
will vanish on wall-odd fields valued in the stabilizer. -/
theorem mean₀_wall_pr (φ f) :
    mean₀ φ (wall.pull turnAlg (onField pr₀ f)) = mean₀ φ (onField pr₀ f) := by
  funext p
  apply inj_bare₀ p
  rw [bare_mean₀, bare_mean₀, bare_pull, ← mean_map φ (onField bare₀ _) wall]
  have eq : parRef .wall ∘ onField bare₀ (onField pr₀ f) ∘ wall.map =
      onField bare₀ (onField pr₀ f) ∘ wall.map := by
    funext p
    apply parRef_wall
    dsimp only [Function.comp, onField]
    rw [bare_pr₀]
    exact StabilizerAPI.projectAlg_act ..
  rw [eq]

theorem mean₁_wall_pr (φ f) :
    mean₁ φ (wall.pull (turnOne turnAlg) (onField pr₁ f)) = mean₁ φ (onField pr₁ f) := by
  simp only [mean₁, Function.comp_apply, inter_get.on_pull]
  exact congrArg _ (mean₀_wall_pr φ (onField (fun _ => timeGet) f))

end

theorem Timed.half {b H K} (h : Timed b H) (k : Timed b K) :
    Timed b (half H K) := by
  intro f hf ht p
  rw [half_apply, half_apply, map_half (bare₀ p).isLinear, h hf ht, k hf ht, half_self]

theorem axis_pull (r : Reflection) {f} (ht : TimeOnly f) :
    axis (r.pull turnAlg f) = parRef r ∘ axis f := by
  funext t
  refine (par_turnAlg r _ _).trans ?_
  rw [ht]
  rfl

theorem TimeOnly.pull {f} (ht : TimeOnly f) (r : Reflection) :
    TimeOnly (r.pull turnAlg f) := by
  intro p
  rw [axis_pull r ht]
  refine (par_turnAlg r _ _).trans ?_
  rw [ht]
  rfl

omit [GeoCart] in
theorem average_equiv (L : TAlg ≃ₗ[ℝ] TAlg) (b f t) :
    L (average b f t) = average b (L ∘ f) t := by
  change L.toContinuousLinearEquiv _ = _
  rw [average, average, ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [map_smul]
  rfl

theorem Timed.bist [ReflectionAPI] [IconAPI] {b H} (h : Timed b H) (r : Reflection) :
    Timed b (bist (turnOne turnAlg) turnAlg r H) := by
  intro f hf ht p
  simp only [Prim.bist, Function.comp_apply, ← (inter_put turns_A₀).on_pull]
  have hb (g) : bare₀ p (r.pull turnAlg g p) = parRef r (bare₀ (r.map p) (g (r.map p))) :=
    par_turnAlg r p _
  rw [hb, h (pull_cm turns_A₀ r hf) (ht.pull r), average_equiv,
    ← axis_pull r (ht.pull r), pull_inv turns_A₀]
  rfl

theorem axis_smooth {f} (hf : Cm ESU ∞ f) : ContDiff ℝ ∞ (axis f) :=
  contDiff_iff_contDiffAt.mpr fun t => (cmAt_iff_contDiffAt line).mp
    ((silk_bare₀.cm hf (t, 1)).slice_left reg_line)

theorem axis_delay {f g} (hf : Cm ESU ∞ f)
    (eq : connDiff₀ f + onField (fun _ => timePut) g = 0) (t) :
    HasDerivAt (axis f) (-axis g t) t := by
  have h : Ederiv 0 (onField bare₀ f) (t, 1) = -axis g t := by
    change timeGet (Ed (onField bare₀ f) (t, 1)) = _
    rw [← bare_connDiff₀ ((hf _).of_le (by simp)), eq_neg_of_add_eq_zero_left eq,
      Pi.neg_apply, map_neg, map_neg, bare₁, get_lift, onField, get_put]
    rfl
  rw [← h]
  exact hasDerivAt_Ederiv ((silk_bare₀.cm hf _).of_le (by simp))

end
end mean

/-! ## Equations of the dressed homotopy -/

open Reflection Action ESU
open Action.ReflectionAPI

@[expose] public section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth-additive. -/
structure Tame (U : Raw E F) : Prop where
  cm {f} : Cm ESU ∞ f → Cm ESU ∞ (U f)
  add {f g} : Cm ESU ∞ f → Cm ESU ∞ g → U (f + g) = U f + U g

theorem Tame.zero {U : Raw E F} (h : Tame U) : U 0 = 0 := by
  have hz : Cm ESU ∞ (0 : ESU → E) := cm_const
  simpa using h.add hz hz

theorem Tame.sub {U : Raw E F} (h : Tame U) {f g} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    U (f - g) = U f - U g := by
  rw [eq_sub_iff_add_eq, ← h.add (f := f - g) (hf.sub hg) hg, sub_add_cancel]

theorem half_cm {f g : ESU → E} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    Cm ESU ∞ (half f g) :=
  cm_const.smul (hf.add hg)

theorem Tame.half {U : Raw E F} (h : Tame U) {f g} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) :
    U (half f g) = half (U f) (U g) := by
  have e : Prim.half f g + Prim.half f g = f + g := by
    unfold Prim.half
    rw [← add_smul]
    norm_num
  calc
    _ = _ := (half_self _).symm
    _ = _ := by
      rw [Prim.half, ← h.add (half_cm hf hg) (half_cm hf hg), e, h.add hf hg]; rfl

theorem Frozen.tame [FiniteDimensional ℝ E] {w} {U : Raw E F} (h : Frozen w U) : Tame U where
  cm := h.smooth
  add hf hg := funext fun p => h.add ((hf p).of_le (by simp)) ((hg p).of_le (by simp))

theorem onField_linear (L : ESU → E →ₗ[ℝ] F) : IsLinearMap ℝ (onField L) where
  map_add _ _ := funext fun p => map_add (L p) _ _
  map_smul _ _ := funext fun p => map_smul (L p) _ _

theorem onField_half (L : ESU → E →ₗ[ℝ] F) (f g) :
    onField L (half f g) = half (onField L f) (onField L g) :=
  funext fun p => map_half (L p).isLinear _ _

set_option genSizeOf false in
set_option genInjectivity false in
/-- The triple of operators in the flat-system homotopy. -/
structure Kit where
  h₁ : Raw (Frm TAlg) TAlg
  h₂ : Raw (Two TAlg) (Frm TAlg)
  h₃ : Raw (Tri TAlg) (Two TAlg)

section

variable [GeoExterior]

theorem respects_connDiff₀ : Respects turnAlg (turnOne turnAlg) connDiff₀ :=
  fun r _ hf => funext fun _ => connDiff₀_reflect r ((hf _).of_le (by simp))

theorem respects_connDiff : Respects (turnOne turnAlg) (turnTwo turnAlg) connDiff :=
  fun r _ hf => funext fun _ => connDiff_reflect r ((hf _).of_le (by simp))

theorem respects_connDiff₂ : Respects (turnTwo turnAlg) (turnTri turnAlg) connDiff₂ :=
  fun r _ hf => funext fun _ => connDiff₂_reflect r ((hf _).of_le (by simp))

theorem respects_highDiff₀ : Respects turnLor (turnOne turnLor) highDiff₀ :=
  fun r _ hf => funext fun _ => highDiff₀_reflect r ((hf _).of_le (by simp))

theorem respects_highDiff : Respects (turnOne turnLor) (turnTwo turnLor) highDiff :=
  fun r _ hf => funext fun _ => highDiff_reflect r ((hf _).of_le (by simp))

theorem respects_highDiff₂ : Respects (turnTwo turnLor) (turnTri turnLor) highDiff₂ :=
  fun r _ hf => funext fun _ => highDiff₂_reflect r ((hf _).of_le (by simp))

theorem respects_connGrad : Respects (turnOne turnAlg) (turnOne (turnOne turnAlg)) connGrad :=
  fun r _ hf => funext fun _ => connGrad_reflect r ((hf _).of_le (by simp))

end

theorem inter_pr₁ [StabilizerAPI] [CovarianceAPI] :
    Interlocks (turnOne turnAlg) (turnOne turnAlg) pr₁ := inter_pr.one

theorem inter_pr₂ [StabilizerAPI] [CovarianceAPI] :
    Interlocks (turnTwo turnAlg) (turnTwo turnAlg) pr₂ := inter_pr.two

namespace Kit

structure Calm (a : Kit) : Prop where
  t₁ : Tame a.h₁
  t₂ : Tame a.h₂
  t₃ : Tame a.h₃

structure Symmetric (a : Kit) : Prop where
  h₁ : Respects (turnOne turnAlg) turnAlg a.h₁
  h₂ : Respects (turnTwo turnAlg) (turnOne turnAlg) a.h₂
  h₃ : Respects (turnTri turnAlg) (turnTwo turnAlg) a.h₃

def mix (a c : Kit) : Kit where
  h₁ := half a.h₁ c.h₁
  h₂ := half a.h₂ c.h₂
  h₃ := half a.h₃ c.h₃

def flip (r : Reflection) (a : Kit) : Kit where
  h₁ := bist (turnOne turnAlg) turnAlg r a.h₁
  h₂ := bist (turnTwo turnAlg) (turnOne turnAlg) r a.h₂
  h₃ := bist (turnTri turnAlg) (turnTwo turnAlg) r a.h₃

def both (a : Kit) : Kit :=
  let c := a.mix (a.flip .wall)
  c.mix (c.flip .inversion)

theorem symmetric_both [ReflectionAPI] (a : Kit) : a.both.Symmetric where
  h₁ := by simpa only [both, mix, flip, sym] using sym_bist turns_A₁ turns_A₀ a.h₁
  h₂ := by simpa only [both, mix, flip, sym] using sym_bist turns_A₂ turns_A₁ a.h₂
  h₃ := by simpa only [both, mix, flip, sym] using sym_bist turns_A₃ turns_A₂ a.h₃

variable [GeoCart] [StabilizerAPI]

structure Equations (a : Kit) (φ b : ℝ → ℝ) : Prop where
  exact₀ {f} (hf : Cm ESU ∞ f) : a.h₁ (connDiff₀ f) = f - mean₀ φ f
  exact₁ {f} (hf : Cm ESU ∞ f) :
    connDiff₀ (a.h₁ f) + a.h₂ (connDiff f) = f - mean₁ φ f
  exact₂ {f} (hf : Cm ESU ∞ f) :
    connDiff (a.h₂ f) + a.h₃ (connDiff₂ f) = f
  stab₁ {f} (hf : Cm ESU ∞ f) :
    a.h₁ (onField pr₁ f) = onField pr₀ (a.h₁ f)
  stab₂ {f} (hf : Cm ESU ∞ f) :
    a.h₂ (onField pr₂ f) = onField pr₁ (a.h₂ f)
  timed : Timed b a.h₁

variable {a c : Kit} {φ b} [IconAPI]

theorem Equations.mix (h : a.Equations φ b) (k : c.Equations φ b)
    (sa : a.Calm) (sc : c.Calm) :
    (a.mix c).Equations φ b where
  exact₀ hf := by simp only [Kit.mix, half_apply, h.exact₀ hf, k.exact₀ hf, half_self]
  exact₁ hf := by
    simp only [Kit.mix, half_apply,
      frozen_connDiff₀.tame.half (sa.t₁.cm hf) (sc.t₁.cm hf),
      half_add, h.exact₁ hf, k.exact₁ hf, half_self]
  exact₂ hf := by
    simp only [Kit.mix, half_apply,
      frozen_connDiff.tame.half (sa.t₂.cm hf) (sc.t₂.cm hf),
      half_add, h.exact₂ hf, k.exact₂ hf, half_self]
  stab₁ hf := by
    simp only [Kit.mix, half_apply, h.stab₁ hf, k.stab₁ hf]
    exact (onField_half _ _ _).symm
  stab₂ hf := by
    simp only [Kit.mix, half_apply, h.stab₂ hf, k.stab₂ hf]
    exact (onField_half _ _ _).symm
  timed := Timed.half h.timed k.timed

theorem Equations.flip [GeoExterior] [ReflectionAPI] [CovarianceAPI]
    (h : a.Equations φ b) (s : a.Calm) (r : Reflection) :
    (a.flip r).Equations φ b where
  exact₀ hf := by
    have hp := pull_cm turns_A₀ r hf
    simp only [Kit.flip, bist, Function.comp_apply]
    rw [← respects_connDiff₀ r hf, h.exact₀ hp, mean₀_pull,
      (pull_linear turns_A₀ r).map_sub, pull_inv turns_A₀, pull_inv turns_A₀]
  exact₁ hf := by
    have hp := pull_cm turns_A₁ r hf
    simp only [Kit.flip, bist, Function.comp_apply]
    rw [← respects_connDiff r hf, respects_connDiff₀ r (s.t₁.cm hp),
      ← (pull_linear turns_A₁ r).map_add, h.exact₁ hp, mean₁_pull,
      (pull_linear turns_A₁ r).map_sub, pull_inv turns_A₁, pull_inv turns_A₁]
  exact₂ hf := by
    have hp := pull_cm turns_A₂ r hf
    simp only [Kit.flip, bist, Function.comp_apply]
    rw [← respects_connDiff₂ r hf, respects_connDiff r (s.t₂.cm hp),
      ← (pull_linear turns_A₂ r).map_add, h.exact₂ hp, pull_inv turns_A₂]
  stab₁ hf := by
    have hp := pull_cm turns_A₁ r hf
    simp only [Kit.flip, bist, Function.comp_apply]
    rw [← inter_pr₁.on_pull, h.stab₁ hp, inter_pr.on_pull]
  stab₂ hf := by
    have hp := pull_cm turns_A₂ r hf
    simp only [Kit.flip, bist, Function.comp_apply]
    rw [← inter_pr₂.on_pull, h.stab₂ hp, inter_pr₁.on_pull]
  timed := Timed.bist h.timed r

structure Good (a : Kit) (φ b : ℝ → ℝ) : Prop extends Equations a φ b, Calm a where
  cut : Lag.Cutoff φ b
  symm : Symmetric a

end Kit

/-! ## Kernel triviality on closed one-forms; correction in degree zero -/

variable [GeoCart]

/-- A smoothing correction to the covariant derivative.
Composing with the homotopy will be invertible. -/
def dPlus (φ : ℝ → ℝ) : Raw TAlg (Frm TAlg) :=
  connDiff₀ + (onField (fun _ => timePut) ∘ mean₀ φ)

theorem mean₀_per [Period] {f} (hp : Per f) (φ) : Per (mean₀ φ f) := by
  have eq := mean₀_shift φ f Period.len
  rw [show f ∘ shift Period.len = f from funext hp] at eq
  exact congrFun eq

theorem dPlus_per [Period] [IconAPI] {f} (hp : Per f) (φ) : Per (dPlus φ f) :=
  (frozen_connDiff₀.per hp).add ((mean₀_per hp φ).map timePut)

namespace Kit.Good

variable [StabilizerAPI] {a : Kit} {φ b} (h : Good a φ b)
include h

theorem law : MeanLaw φ b (mean₀ φ) a.h₁ where
  cut := h.cut
  mean _ := bare_mean₀ _ _
  temporal := h.timed

theorem defect₀ {f} (hf : Cm ESU ∞ f) : mean₀ φ f = f - a.h₁ (connDiff₀ f) := by
  rw [h.exact₀ hf, sub_sub_cancel]

theorem defect₁ {f} (hf : Cm ESU ∞ f) :
    mean₁ φ f = f - (connDiff₀ (a.h₁ f) + a.h₂ (connDiff f)) := by
  rw [h.exact₁ hf, sub_sub_cancel]

variable [IconAPI]

theorem mean_cm {f} (hf : Cm ESU ∞ f) : Cm ESU ∞ (mean₀ φ f) := by
  rw [h.defect₀ hf]
  exact hf.sub (h.t₁.cm (frozen_connDiff₀.smooth hf))

theorem put_mean_cm {f} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (onField (fun _ => timePut) (mean₀ φ f)) :=
  (Silk.const _).cm (h.mean_cm hf)

theorem dPlus_cm {f} (hf : Cm ESU ∞ f) : Cm ESU ∞ (dPlus φ f) :=
  (frozen_connDiff₀.smooth hf).add (h.put_mean_cm hf)

theorem closed_zero [Period] {f} (hp : Per f) (hf : Cm ESU ∞ f)
    (hc : connDiff f = 0) (hz : a.h₁ f = 0) : f = 0 := by
  have he : mean₁ φ f = f := by
    rw [h.defect₁ hf, hz, hc, frozen_connDiff₀.tame.zero, h.t₂.zero, add_zero, sub_zero]
  let g := onField (fun _ => timeGet) f
  have hg : mean₀ φ g = g := by
    calc
      _ = onField (fun _ => timeGet) (mean₁ φ f) := funext fun _ => (get_put _).symm
      _ = _ := by rw [he]
  have put : onField (fun _ => timePut) g = f := by rw [← hg]; exact he
  have hg0 : g = 0 :=
    h.law.fixed_zero (hp.map timeGet) ((Silk.const _).cm hf) hg (by rw [put, hz])
  rw [← put, hg0, (onField_linear _).map_zero]

variable [GeoExterior]

/-- The last exact identity implies the homotopy is a right inverse
to d on exact two-forms. -/
theorem right₂ {f} (hf : Cm ESU ∞ f) :
    connDiff (a.h₂ (connDiff f)) = connDiff f := by
  have e : connDiff₂ (connDiff f) = 0 :=
    funext fun p => connDiff₂_connDiff ((hf p).of_le (by decide))
  have t := h.exact₂ (frozen_connDiff.smooth hf)
  rwa [e, h.t₃.zero, add_zero] at t

theorem mean₁_closed {f} (hf : Cm ESU ∞ f) : connDiff (mean₁ φ f) = 0 := by
  have hu := frozen_connDiff₀.smooth (h.t₁.cm hf)
  have hv := h.t₂.cm (frozen_connDiff.smooth hf)
  have huv : Cm ESU ∞ (connDiff₀ (a.h₁ f) + a.h₂ (connDiff f)) := hu.add hv
  have e : connDiff (connDiff₀ (a.h₁ f)) = 0 :=
    funext fun p => connDiff_connDiff₀ ((h.t₁.cm hf p).of_le (by decide))
  rw [h.defect₁ hf, frozen_connDiff.tame.sub hf huv, frozen_connDiff.tame.add hu hv,
    e, h.right₂ hf, zero_add, sub_self]

theorem dPlus_closed {f} (hf : Cm ESU ∞ f) : connDiff (dPlus φ f) = 0 := by
  have e : connDiff (connDiff₀ f) = 0 :=
    funext fun p => connDiff_connDiff₀ ((hf p).of_le (by decide))
  rw [dPlus, Pi.add_apply, Function.comp_apply,
    frozen_connDiff.tame.add (frozen_connDiff₀.smooth hf) (h.put_mean_cm hf), e, zero_add]
  let g := onField (fun _ => timePut) f
  rw [← show onField (fun _ => timeGet) g = f from funext fun _ => get_put _]
  exact h.mean₁_closed ((Silk.const timePut).cm hf)

theorem plus_zero [Period] {f} (hp : Per f) (hf : Cm ESU ∞ f)
    (hz : a.h₁ (dPlus φ f) = 0) : f = 0 := by
  have e := h.closed_zero (dPlus_per hp φ) (h.dPlus_cm hf) (h.dPlus_closed hf) hz
  refine h.law.delay_zero hp hf (h.mean_cm hf) ?_ (axis_delay hf e)
  rw [dPlus, Pi.add_apply, Function.comp_apply,
    h.t₁.add (frozen_connDiff₀.smooth hf) (h.put_mean_cm hf), h.exact₀ hf] at hz
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_eq_zero] at hz
  exact hz.symm

end Kit.Good

/-! ## Dressing a seed -/

/-- Time translation invariant on smooth inputs. -/
def Quiet (U : Raw E F) : Prop :=
  ∀ {f}, Cm ESU ∞ f → ∀ t, U f ∘ shift t = U (f ∘ shift t)

omit [GeoCart] in
theorem lag_shift (L : Lag E F) (f t p) : L.act f (shift t p) = L.act (f ∘ shift t) p := by
  simp only [Function.comp_apply, Lag.act, Lag.nearAct, Lag.farAct,
    shift, add_sub_right_comm p.1 t]

namespace Starting

def kit (s : Lag.Seed TAlg) : Kit where
  h₁ := onField dress₀ ∘ s.h₁.act ∘ onField bare₁
  h₂ := onField dress₁ ∘ s.h₂.act ∘ onField bare₂
  h₃ := onField dress₂ ∘ s.h₃.act ∘ onField bare₁

theorem bare_h₁ (s f p) : bare₀ p ((kit s).h₁ f p) = s.h₁.act (onField bare₁ f) p :=
  bare_dress₀ ..

theorem bare_h₂ (s f p) : bare₁ p ((kit s).h₂ f p) = s.h₂.act (onField bare₂ f) p :=
  bare_dress₁ ..

theorem bare_h₃ (s f p) : bare₂ p ((kit s).h₃ f p) = s.h₃.act (onField bare₁ f) p :=
  bare_dress₂ ..

variable {s : Lag.Seed TAlg} (h : s.OK)
include h

theorem quiet₁ : Quiet (kit s).h₁ := by
  intro f hf t
  let g := onField bare₁ (f ∘ shift t)
  have hg : Cm ESU ∞ g := silk_bare₁.cm (hf.comp (cd_shift t))
  have e : onField bare₁ f ∘ shift t = bare₁ (t, 1) ∘ g :=
    funext fun _ => bare_shift₁ ..
  funext p
  apply inj_bare₀ (shift t p)
  rw [Function.comp_apply, bare_h₁, bare_shift₀, bare_h₁, lag_shift, e]
  exact h.maps₁ (bare₀ (t, 1)) hg p

theorem quiet₂ : Quiet (kit s).h₂ := by
  intro f hf t
  let g := onField bare₂ (f ∘ shift t)
  have hg : Cm ESU ∞ g := silk_bare₂.cm (hf.comp (cd_shift t))
  have e : onField bare₂ f ∘ shift t = bare₂ (t, 1) ∘ g :=
    funext fun _ => bare_shift₂ ..
  funext p
  apply inj_bare₁ (shift t p)
  rw [Function.comp_apply, bare_h₂, bare_shift₁, bare_h₂, lag_shift, e]
  exact h.maps₂ (bare₀ (t, 1)) hg p

theorem quiet₃ : Quiet (kit s).h₃ := by
  intro f hf t
  let g := onField bare₁ (f ∘ shift t)
  have hg : Cm ESU ∞ g := silk_bare₁.cm (hf.comp (cd_shift t))
  have e : onField bare₁ f ∘ shift t = bare₁ (t, 1) ∘ g :=
    funext fun _ => bare_shift₁ ..
  funext p
  apply inj_bare₂ (shift t p)
  rw [Function.comp_apply, bare_h₃, bare_shift₂, bare_h₃, lag_shift, e]
  exact h.maps₃ (bare₀ (t, 1)) hg p

theorem exact₀ {f} (hf : Cm ESU ∞ f) :
    (kit s).h₁ (connDiff₀ f) = f - mean₀ s.φ f := by
  have d : onField bare₁ (connDiff₀ f) = Ed (onField bare₀ f) :=
    funext fun p => bare_connDiff₀ ((hf p).of_le (by simp))
  funext p
  apply inj_bare₀ p
  rw [bare_h₁, d, Pi.sub_apply, map_sub, bare_mean₀]
  exact h.cartan₀ (silk_bare₀.cm hf) p

theorem exact₁ (k : (kit s).Calm) {f} (hf : Cm ESU ∞ f) :
    connDiff₀ ((kit s).h₁ f) + (kit s).h₂ (connDiff f) = f - mean₁ s.φ f := by
  have d : onField bare₂ (connDiff f) = Ed₁ (onField bare₁ f) :=
    funext fun p => bare_connDiff ((hf p).of_le (by simp))
  have e : onField bare₀ ((kit s).h₁ f) = s.h₁.act (onField bare₁ f) :=
    funext (bare_h₁ s f)
  funext p
  apply inj_bare₁ p
  rw [Pi.add_apply, map_add, bare_h₂, d, Pi.sub_apply, map_sub, bare_mean₁,
    bare_connDiff₀ ((k.t₁.cm hf p).of_le (by simp)), e]
  exact h.cartan₁ (silk_bare₁.cm hf) p

theorem exact₂ (k : (kit s).Calm) {f} (hf : Cm ESU ∞ f) :
    connDiff ((kit s).h₂ f) + (kit s).h₃ (connDiff₂ f) = f := by
  have d : onField bare₁ (connDiff₂ f) = Ed₂ (onField bare₂ f) :=
    funext fun p => bare_connDiff₂ ((hf p).of_le (by simp))
  have e : onField bare₁ ((kit s).h₂ f) = s.h₂.act (onField bare₂ f) :=
    funext (bare_h₂ s f)
  funext p
  apply inj_bare₂ p
  rw [Pi.add_apply, map_add, bare_h₃, d,
    bare_connDiff ((k.t₂.cm hf p).of_le (by simp)), e]
  exact h.cartan₂ (silk_bare₂.cm hf) p

theorem timed : Timed s.b (kit s).h₁ := by
  intro f hf ht p
  have e : onField bare₁ (onField (fun _ => timePut) f) =
      fun q => timePut (axis f q.1) := by
    funext q
    exact (lift_put (bare₀ q) _).trans (congrArg timePut (ht q))
  rw [bare_h₁, e, average]
  exact h.temporal (axis_smooth hf) p

theorem equations [StabilizerAPI] (k : (kit s).Calm) :
    (kit s).Equations s.φ s.b where
  exact₀ := exact₀ h
  exact₁ := exact₁ h k
  exact₂ := exact₂ h k
  timed := timed h
  stab₁ {f} hf := by
    have e : onField bare₁ (onField pr₁ f) = pr₁ basePt ∘ onField bare₁ f :=
      funext fun _ => bare_pr₁ ..
    funext p
    apply inj_bare₀ p
    change _ = bare₀ p (pr₀ p _)
    rw [bare_pr₀, bare_h₁, bare_h₁, e]
    exact h.maps₁ (pr₀ basePt) (silk_bare₁.cm hf) p
  stab₂ {f} hf := by
    have e : onField bare₂ (onField pr₂ f) = pr₂ basePt ∘ onField bare₂ f :=
      funext fun _ => bare_pr₂ ..
    funext p
    apply inj_bare₁ p
    change _ = bare₁ p (pr₁ p _)
    rw [bare_pr₁, bare_h₂, bare_h₂, e]
    exact h.maps₂ (pr₀ basePt) (silk_bare₂.cm hf) p

end Starting

end

end

open Action Reflection CEFE
open Micro Ultra
open scoped ContDiff Matrix FastInstances FastInstances.Normed

/-! ## Inversion of identity plus smoothing -/

variable {I J K : Type}

@[expose] public def Softens (T : PerOp I J) : Prop := ∀ m, Station m T

section
variable [Fintype I] [Fintype J] [Fintype K] [StationAPI]

namespace Softens

variable {A B : PerOp I J} {m : ℝ}

theorem congr (h : Softens A) (he : ∀ [Period], A = B) : Softens B :=
  fun n => (h n).congr he

theorem add (h : Softens A) (k : Softens B) : Softens (A + B) :=
  fun n => (h n).add (k n)

theorem sub (h : Softens A) (k : Softens B) : Softens (A - B) :=
  fun n => (h n).sub (k n)

theorem mul (h : Softens A) {B : PerOp K I} (k : Station m B) :
    Softens (A ⊚ B) :=
  fun n => (sub_add_cancel n m) ▸ (h (n - m)).mul k

theorem mul_left (h : Softens A) {B : PerOp J K} (k : Station m B) :
    Softens (B ⊚ A) :=
  fun n => (add_sub_cancel m n) ▸ k.mul (h (n - m))

end Softens

variable {A : PerOp I I}

theorem station_normal {T : PerOp I I}
    (h : Station 0 T) (s : Station (-1) (1 - T)) :
    Station (-1) (1 - T† ⊚ T) := by
  refine (s.dag.add ((h.dag.mul s).mono (by norm_num))).congr ?_
  intro
  rw [MatOp.dag_sub, MatOp.dag_one, MatOp.mul_sub, MatOp.mul_one,
    sub_add_sub_cancel]

omit [Fintype I] [Fintype J] [StationAPI] in
theorem kernel_normal [Period] {T : COp I J} (h : Rigid T)
    {x} (hx : SwiftC x) (hz : (T† ⊚ T) x = 0) : T x = 0 := by
  rw [h.dag.mul_ap h hx] at hz
  have hf := (h.ap hx).fits_one
  have p := h.law hx (h.ap hx)
  rw [hz, pair_zero_right, hf.pair_self, Complex.ofReal_eq_zero, sq_eq_zero_iff] at p
  exact Ball.eq_zero (p ▸ hf.self)

public theorem station_inverse [BaseAPI] (h : Station 0 A) (s : Station (-1) (1 - A))
    (hinj : ∀ [Period] x, SwiftC x → A x = 0 → x = 0) :
    ∃ B : PerOp I I, Station 0 B ∧ ∀ [Period], A ⊚ B = 1 ∧ B ⊚ A = 1 := by
  have hn : Station 0 (A† ⊚ A) := (h.dag.mul h).mono (by norm_num)
  have he : Station (-1) (1 - 1 ⊚ (A† ⊚ A)) :=
    (station_normal h s).congr (by intro; rw [MatOp.one_mul])
  obtain ⟨V, hv, eq⟩ := hn.exists_inverse
    (by intro; rw [MatOp.dag_mul, MatOp.dag_dag])
    (fun [_] => ⟨1, StationAPI.one.smooth, he.smooth⟩)
    (fun x hx hz => hinj x hx (kernel_normal h.rigid hx hz))
  have hb : Station 0 (V ⊚ A†) := (hv.mul h.dag).mono (by norm_num)
  refine ⟨_, hb, ?_⟩
  intro
  have l : (V ⊚ A†) ⊚ A = 1 :=
    (hv.rigid.mul_assoc h.dag.rigid h.rigid).trans eq.2.2
  have bm := hb.maps 0
  rw [add_zero, full.zero] at bm
  have sm := s.maps 1
  rw [add_neg_cancel, full.zero] at sm
  have hc := compactWt_full (I := I) zero_lt_one
  rw [full.zero] at hc
  exact ⟨MatOp.one_of_left bm l sm hc, l⟩

end

/-! ## Uniqueness on a closed subspace -/

section
variable [Period] {D : COp I K} {H : COp I J}

structure Separates (D : COp I K) (H : COp I J) : Prop where
  rigidD : Rigid D
  rigidH : Rigid H
  inj {x} : SwiftC x → D x = 0 → H x = 0 → x = 0

theorem separates [BaseAPI] [Fintype I] [Fintype J] [Fintype K]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {k : G ≃ₗ[ℝ] (K → ℝ)}
    {v w} (hv : Enacts d k v D) (hw : Enacts d e w H)
    (hz : ∀ {f}, Per f → Cm ESU ∞ f → v f = 0 → w f = 0 → f = 0) :
    Separates D H where
  rigidD := hv.rigid
  rigidH := hw.rigid
  inj hx hvx hwx := by
    have step {x} (sx : SwiftC x) (dv : D x = 0) (dw : H x = 0) :
        Pack.rfn d x = 0 :=
      hz (Pack.per_rfn d x) (Pack.smooth_rfn d sx)
        (by rw [← hv.rfn sx, dv, Pack.rfn_zero]) (by rw [← hw.rfn sx, dw, Pack.rfn_zero])
    refine Pack.rfn_ext d hx .zero (by rw [Pack.rfn_zero]; exact step hx hvx hwx) ?_
    rw [smul_zero, Pack.rfn_zero]
    exact step (hx.smul _) (by rw [MatOp.ap_smul, hvx, smul_zero])
      (by rw [MatOp.ap_smul, hwx, smul_zero])

theorem Separates.ext (h : Separates D H) {N : Type} {X Y : COp N I}
    (hx : Rigid X) (hy : Rigid Y)
    (hd : D ⊚ X = D ⊚ Y) (hh : H ⊚ X = H ⊚ Y) : X = Y := by
  rw [← sub_eq_zero]
  refine ext_swiftC fun _ s => ?_
  rw [MatOp.zero_ap]
  have r := hx.sub hy
  exact h.inj (r.ap s)
    (by rw [← h.rigidD.mul_ap r s, MatOp.mul_sub, hd, sub_self, MatOp.zero_ap])
    (by rw [← h.rigidH.mul_ap r s, MatOp.mul_sub, hh, sub_self, MatOp.zero_ap])

structure Slice (D : COp I K) (H : COp I J) (L : COp J I) : Prop
    extends Separates D H where
  rigid : Rigid L
  closed : D ⊚ L = 0
  right : H ⊚ L = 1

namespace Slice
variable {L : COp J I} (h : Slice D H L)
include h

theorem bar [BaseAPI] (hd : barMat D = D) (hh : barMat H = H) :
    barMat L = L :=
  h.toSeparates.ext h.rigid.bar h.rigid
    (by rw [h.closed, ← hd, ← barMat_mul (h.rigidD.compOK h.rigid), h.closed, map_zero])
    (by rw [h.right, ← hh, ← barMat_mul (h.rigidH.compOK h.rigid), h.right, barMat_one])

theorem intertwine {U : COp I I} {V : COp J J} {W : COp K K}
    (hu : Rigid U) (hv : Rigid V) (hw : Rigid W)
    (hd : D ⊚ U = W ⊚ D) (hh : H ⊚ U = V ⊚ H) :
    L ⊚ V = U ⊚ L := by
  apply h.toSeparates.ext (h.rigid.mul hv) (hu.mul h.rigid)
  · rw [← h.rigidD.mul_assoc h.rigid hv, h.closed, MatOp.zero_mul,
      ← h.rigidD.mul_assoc hu h.rigid, hd, hw.mul_assoc h.rigidD h.rigid, h.closed,
      MatOp.mul_zero]
  · rw [← h.rigidH.mul_assoc h.rigid hv, h.right, MatOp.one_mul,
      ← h.rigidH.mul_assoc hu h.rigid, hh, hv.mul_assoc h.rigidH h.rigid, h.right,
      MatOp.mul_one]

theorem closed_proj : D ⊚ (1 - L ⊚ H) = D := by
  rw [MatOp.mul_sub, MatOp.mul_one, ← h.rigidD.mul_assoc h.rigid h.rigidH,
    h.closed, MatOp.zero_mul, sub_zero]

theorem right_proj : H ⊚ (1 - L ⊚ H) = 0 := by
  rw [MatOp.mul_sub, MatOp.mul_one, ← h.rigidH.mul_assoc h.rigid h.rigidH,
    h.right, MatOp.one_mul, sub_self]

theorem split {G : COp K I} (hg : Rigid G) (hd : D ⊚ (G ⊚ D) = D) :
    (1 - L ⊚ H) ⊚ G ⊚ D = 1 - L ⊚ H := by
  have hp := Rigid.one.sub (h.rigid.mul h.rigidH)
  apply h.toSeparates.ext (hp.mul (hg.mul h.rigidD)) hp
  · rw [← h.rigidD.mul_assoc hp (hg.mul h.rigidD), h.closed_proj, hd]
  · rw [← h.rigidH.mul_assoc hp (hg.mul h.rigidD), h.right_proj, MatOp.zero_mul]

end Slice
end

section
variable [Fintype I] [Fintype J] [StationAPI] [BaseAPI]
  {D : PerOp I K} {H : PerOp I J} {F : PerOp J I}

/-- Invert by correcting an approximate section `F`. -/
theorem exists_slice
    (sep : ∀ [Period], Separates D H)
    (hh : Station (-1) H) (hf : Station 1 F)
    (hc : ∀ [Period], D ⊚ F = 0)
    (hs : Softens (1 - H ⊚ F))
    (hi : ∀ [Period] x, SwiftC x → (H ⊚ F) x = 0 → x = 0) :
    ∃ L : PerOp J I, Station 1 L ∧ Softens (L - F) ∧ ∀ [Period], Slice D H L := by
  have ha : Station 0 (H ⊚ F) := (hh.mul hf).mono (by norm_num)
  obtain ⟨B, hb, eq⟩ := station_inverse ha (hs (-1)) hi
  refine ⟨F ⊚ B, (hf.mul hb).mono (by norm_num), ?_, ?_⟩
  · refine ((hs.mul hb).mul_left hf).congr ?_
    intro
    rw [MatOp.sub_mul, eq.1, MatOp.one_mul, MatOp.mul_sub, MatOp.mul_one]
  · intro
    refine ⟨sep, hf.rigid.mul hb.rigid, ?_, ?_⟩
    · rw [← sep.rigidD.mul_assoc hf.rigid hb.rigid, hc, MatOp.zero_mul]
    · rw [← sep.rigidH.mul_assoc hf.rigid hb.rigid, eq.1]

end

/-! ## Flat side on the cylinder -/

public theorem Respects.transfer [BaseAPI] [Period] [Fintype I] [Fintype J]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
    {A B} {U : Raw E F} {T} (h : Respects A B U)
    (ht : Enacts d e U T) {m n} (ha : Turns A m) (hb : Turns B n) (r) :
    T ⊚ turnOp d A r = turnOp e B r ⊚ T :=
  (ht.comp (.turnOp d ha r)).transfer ((Enacts.turnOp e hb r).comp ht) (fun _ _ => h r)

local notation "A₁" => Pack.one Pack.alg
local notation "A₂" => Pack.two Pack.alg
local notation "turn₁" => turnOne turnAlg

@[expose] public section

def defect₀ [Period] (H : COp Ix.a Ix.Alg) : COp Ix.Alg Ix.Alg :=
  1 - H ⊚ connDiff₀Op

def defect₁ [Period] (H : COp Ix.a Ix.Alg) (G : COp Ix.b Ix.a) : COp Ix.a Ix.a :=
  1 - (connDiff₀Op ⊚ H + G ⊚ connDiffOp)

variable [GeoCart] [StabilizerAPI]

structure Pictures (a : Kit) (φ b : ℝ → ℝ)
    (H : PerOp Ix.a Ix.Alg) (G : PerOp Ix.b Ix.a) (F : PerOp Ix.a Ix.b) : Prop where
  good : a.Good φ b
  first [Period] : Enacts A₁ Pack.alg a.h₁ H
  second [Period] : Enacts A₂ A₁ a.h₂ G
  third [Period] : Enacts A₁ A₂ a.h₃ F

structure Pole (H : PerOp Ix.a Ix.Alg) (G : PerOp Ix.b Ix.a)
    (L : PerOp Ix.Alg Ix.a) : Prop where
  station : Station 1 L
  sub : Softens (L - connDiff₀Op)
  principal [HPeriod] :
    Principal .base 1 1 L (fun _ ξ => Complex.I • wedge₀ (Icon.cx ξ))
  bar [Period] : barMat L = L
  reflect [Period] (r : Reflection) :
    L ⊚ turnOp Pack.alg turnAlg r = turnOp A₁ turn₁ r ⊚ L
  project [Period] : L ⊚ project₀Op = project₁Op ⊚ L
  closed [Period] : connDiffOp ⊚ L = 0
  right [Period] : H ⊚ L = 1
  split [Period] : (1 - L ⊚ H) ⊚ G ⊚ connDiffOp = 1 - L ⊚ H

end

theorem odd_zero [Period] {D R P : COp I I}
    (hd : Rigid D) (hr : Rigid R) (hp : Rigid P)
    (he : D ⊚ R ⊚ P = D ⊚ P) {x} (hx : MildC x) (p : P x = x) (o : R x = -x) :
    D x = 0 := by
  have t := congrArg (fun T : COp I I => T x) he
  rw [hd.mul_ap_mild (hr.mul hp) hx, hd.mul_ap_mild hp hx, hr.mul_ap_mild hp hx, p, o,
    map_neg] at t
  exact neg_eq_self.mp t

namespace Pictures

variable [GeoCart] [StabilizerAPI] [BaseAPI]
  {H : PerOp Ix.a Ix.Alg} {G : PerOp Ix.b Ix.a} {F : PerOp Ix.a Ix.b} {a : Kit} {φ b}
  (h : Pictures a φ b H G F)
include h

public theorem stab₁ [GeoExterior] [Period] :
    H ⊚ project₁Op = project₀Op ⊚ H :=
  (h.first.comp enacts_pr₁).transfer (enacts_pr₀.comp h.first) (fun _ _ => h.good.stab₁)

public theorem stab₂ [GeoExterior] [Period] :
    G ⊚ project₂Op = project₁Op ⊚ G :=
  (h.second.comp enacts_pr₂).transfer (enacts_pr₁.comp h.second) (fun _ _ => h.good.stab₂)

variable [StationAPI] [ExtOpAPI]

section
variable [Period]

theorem mean₀Op : Enacts Pack.alg Pack.alg (mean₀ φ) (defect₀ H) :=
  ((Enacts.one _).sub (h.first.comp first_connDiff₀.enacts)).congr
    (fun _ _ hf => (h.good.defect₀ hf).symm)

theorem mean₁Op : Enacts A₁ A₁ (mean₁ φ) (defect₁ H G) :=
  ((Enacts.one _).sub ((first_connDiff₀.enacts.comp h.first).add
    (h.second.comp first_connDiff.enacts))).congr
    (fun _ _ hf => (h.good.defect₁ hf).symm)

public theorem exact₂ : connDiffOp ⊚ G + F ⊚ connDiff₂Op = 1 :=
  ((first_connDiff.enacts.comp h.second).add (h.third.comp first_connDiff₂.enacts)).transfer
    (.one _) (fun _ _ => h.good.exact₂)

variable [GeoExterior] [ReflectionAPI]

public theorem defect₀_zero {x} (hx : MildC x)
    (p : project₀Op x = x) (o : turnOp Pack.alg turnAlg .wall x = -x) :
    defect₀ H x = 0 :=
  let t := Enacts.turnOp Pack.alg turns_A₀ .wall
  odd_zero h.mean₀Op.rigid t.rigid enacts_pr₀.rigid
    ((h.mean₀Op.comp (t.comp enacts_pr₀)).transfer (h.mean₀Op.comp enacts_pr₀)
      (fun _ _ _ => mean₀_wall_pr φ _)) hx p o

public theorem defect₁_zero {x} (hx : MildC x)
    (p : project₁Op x = x) (o : turnOp A₁ turn₁ .wall x = -x) :
    defect₁ H G x = 0 :=
  let t := Enacts.turnOp A₁ turns_A₁ .wall
  odd_zero h.mean₁Op.rigid t.rigid enacts_pr₁.rigid
    ((h.mean₁Op.comp (t.comp enacts_pr₁)).transfer (h.mean₁Op.comp enacts_pr₁)
      (fun _ _ _ => mean₁_wall_pr φ _)) hx p o

end

public theorem softens_defect₀ {D : PerOp Ix.Alg Ix.Alg} (s : Softens D)
    (e : ∀ [Period], Enacts Pack.alg Pack.alg (mean₀ φ) D) :
    Softens (defect₀ H) :=
  s.congr (e.transfer h.mean₀Op (fun _ _ _ => rfl))

end Pictures

def put [Period] : COp Ix.Alg Ix.a :=
  matrixOp (fun _ => Pack.matrix Pack.alg A₁ timePut)

def modified [Period] (H : COp Ix.a Ix.Alg) : COp Ix.Alg Ix.a :=
  connDiff₀Op + put ⊚ defect₀ H

variable [StationAPI] [ExtOpAPI]
  {H : PerOp Ix.a Ix.Alg} {G : PerOp Ix.b Ix.a} {F : PerOp Ix.a Ix.b}

omit [ExtOpAPI] in
theorem soft_put (s : Softens (defect₀ H)) : Softens (put ⊚ defect₀ H) :=
  s.mul_left (show Station 0 put from station_const _)

theorem station_modified (s : Softens (defect₀ H)) : Station 1 (modified H) :=
  first_connDiff₀.station.add (soft_put s 1)

omit [ExtOpAPI] in
theorem soft_error (s : Softens (defect₀ H)) (st : Station (-1) H) :
    Softens (1 - H ⊚ modified H) := by
  refine (s.sub ((soft_put s).mul_left st)).congr ?_
  intro
  rw [modified, MatOp.mul_add, ← sub_sub]
  rfl

omit [ExtOpAPI] in
theorem soft_residue (s : Softens (defect₀ H))
    {L : PerOp Ix.Alg Ix.a} (t : Softens (L - modified H)) :
    Softens (L - connDiff₀Op) := by
  refine (t.add (soft_put s)).congr ?_
  intro
  rw [modified, ← sub_sub, sub_add_cancel]

omit [StationAPI] in
theorem principal_residue [SymbolAPI] {L : PerOp Ix.Alg Ix.a}
    (t : Softens (L - connDiff₀Op)) [HPeriod] :
    Principal .base 1 1 L (fun _ ξ => Complex.I • wedge₀ (Icon.cx ξ)) :=
  ((t (1 - 1)).smooth.principal_zero.add first_connDiff₀.principal).congr
    (.of_forall (sub_add_cancel _ _))
    (.of_forall (fun _ _ _ => zero_add _))

namespace Pictures

variable [BaseAPI] [GeoCart] [StabilizerAPI]
  {a : Kit} {φ b} (h : Pictures a φ b H G F)
include h

theorem modified_enacts [Period] :
    Enacts Pack.alg A₁ (dPlus φ) (modified H) :=
  first_connDiff₀.enacts.add ((Enacts.const Pack.alg A₁ timePut.isLinear).comp h.mean₀Op)

variable [IconAPI]

theorem separates_closed [Period] : Separates connDiffOp H :=
  separates first_connDiff.enacts h.first h.good.closed_zero

variable [GeoExterior]

theorem closed_modified [Period] : connDiffOp ⊚ modified H = 0 :=
  (first_connDiff.enacts.comp h.modified_enacts).transfer (.zero ..)
    (fun _ _ => h.good.dPlus_closed)

theorem inject_modified [Period] (x) (hx : SwiftC x) : (H ⊚ modified H) x = 0 → x = 0 :=
  (h.first.comp h.modified_enacts).inject (fun _ => h.good.plus_zero) hx

theorem right₂ [Period] : connDiffOp ⊚ G ⊚ connDiffOp = connDiffOp :=
  (first_connDiff.enacts.comp (h.second.comp first_connDiff.enacts)).transfer
    first_connDiff.enacts (by
      intro f _ hf
      simp only [Function.comp_apply]
      exact h.good.right₂ hf)

omit [StationAPI] [ExtOpAPI] [IconAPI] [GeoExterior] in
theorem reflect_H [ReflectionAPI] [Period] (r : Reflection) :
    H ⊚ turnOp A₁ turn₁ r = turnOp Pack.alg turnAlg r ⊚ H :=
  Respects.transfer h.good.symm.h₁ h.first turns_A₁ turns_A₀ r

/-- Existence of the pole operator. -/
public theorem exists_pole [ReflectionAPI] [SymbolAPI]
    (st : Station (-1) H) (s : Softens (defect₀ H)) :
    ∃ L : PerOp Ix.Alg Ix.a, Pole H G L := by
  obtain ⟨L, l, m, sl⟩ := exists_slice
    h.separates_closed st (station_modified s) h.closed_modified (soft_error s st)
      h.inject_modified
  have t := soft_residue s m
  exact ⟨L, {
    station := l
    sub := t
    principal := principal_residue t
    bar := sl.bar first_connDiff.bar h.first.bar
    reflect r := sl.intertwine (Enacts.turnOp A₁ turns_A₁ r).rigid
      (Enacts.turnOp Pack.alg turns_A₀ r).rigid
      (Enacts.turnOp A₂ turns_A₂ r).rigid
      (first_connDiff.reflect r) (h.reflect_H r)
    project := sl.intertwine enacts_pr₁.rigid enacts_pr₀.rigid enacts_pr₂.rigid
      connDiff_project₁_op h.stab₁
    closed := sl.closed
    right := sl.right
    split := sl.split h.second.rigid h.right₂
  }⟩

end Pictures

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim
