module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half.Point
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Box energy and Picard iteration

Spacetime weighted L² bounds, and change of variables across
links. Integrals along coordinate fibers. Sobolev. Energy inequality
and higher derivative estimates with exponential time weight. Then, using the resulting
weighted gain, the iteration proof of our main theorem modulo smooth
linear solvability (`iterate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Ultra.Extensions
open Filter Set Ultra CEFE
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed FastCLM

open MeasureTheory Gauge

variable {E F I : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {σ τ β : Hy ℝ} {T b : ℝ} {m : ℕ}
  {p : Hy (V 4)}
  {f g : Hy (V 4 → E)} {h : Hy (V 4 → F)}

abbrev vol (T : ℝ) := volume.restrict (box T)

lemma finite_vol : Ev (IsFiniteMeasure (vol T)) :=
  .of_forall (isFiniteMeasure_restrict.mpr isCompact_box.measure_lt_top.ne)

lemma ae_box : Ev (∀ᵐ p ∂vol T, p ∈ box T) :=
  .of_forall (ae_restrict_mem isCompact_box.measurableSet)

def wt (b : ℝ) (p : V 4) := Real.exp (-(b * |p 0|))

lemma wt_ct : Continuous (wt b) :=
  ((continuous_const.mul (continuous_apply _).abs).neg).rexp

lemma wt_pos (b p) : 0 < wt b p := Real.exp_pos _

@[simp] lemma wt_zero (p) : wt 0 p = 1 := by simp [wt]

lemma wt_upper (hb : Ev (0 ≤ β)) : wt β p ≲ 1 := by
  refine .of_le (.of_forall (wt_pos ..).le) (hb.mono fun h =>
    Real.exp_le_one_iff.mpr (neg_nonpos_of_nonneg (mul_nonneg h (abs_nonneg _))))

lemma wt_std (hp : Ev (p ∈ box T)) (b : ℝ) :
    wt b p ≲ 1 ∧ 1 ≲ wt b p := by
  obtain ⟨x, _, hn⟩ := isCompact_box.exists_near hp
  have g := hn.map_nhds (wt_ct (b := b)).continuousAt
  refine ⟨of_real (nnear g), ?_⟩
  refine Bound.trans (.of_ev_eq (.of_forall (inv_mul_cancel₀ (wt_pos b p).ne').symm)) ?_
  exact mulL (of_real (nnear (g.inv (wt_pos b x).ne'))) (.refl _)

/-- The weighted scalar norm-integrand. -/
def wn (b : ℝ) (f : V 4 → E) (p : V 4) : ℝ := wt b p * ‖f p‖

lemma wn_ct {u : V 4 → E} (hu : ContinuousOn u (box T)) :
    ContinuousOn (wn b u) (box T) :=
  wt_ct.continuousOn.mul hu.norm

lemma wn_nonneg (b) (f : V 4 → E) (p) : 0 ≤ wn b f p :=
  mul_nonneg (wt_pos ..).le (norm_nonneg _)

/-- Weighted L² norm on the box. -/
def N (T b : ℝ) (f : V 4 → E) := (L2 (vol T)).norm (wn b f)

lemma N_nonneg (T b) (f : V 4 → E) : 0 ≤ N T b f :=
  L_valid.norm_nonneg _

/-- L² bound, `N ... ≲ σ` for continuous functions. -/
def Mass (T : ℝ) (β : Hy ℝ) (f : Hy (V 4 → E)) (σ : Hy ℝ) : Prop :=
  wn β f ≲g[L2 (vol T)] σ

namespace Mass

lemma out (hf : Mass T β f σ) : wn β f ≲g[L2 (vol T)] σ := hf

lemma cost (hf : Mass T β f σ) : N T β f ≲ σ :=
  Budget.bound_base.mp (L_ev.norm hf)

lemma mono (hf : Mass T β f σ) (hs : σ ≲ τ) : Mass T β f τ :=
  hf.out.trans_base hs

lemma iff (hc : Ev (ContinuousOn f (box T))) :
    Mass T β f σ ↔ N T β f ≲ σ := by
  refine ⟨cost, fun h => L_ev.iff.mpr ⟨?_, Budget.bound_base.mpr h⟩⟩
  filter_upwards [hc] with i hc
  exact ⟨_, ball.lof_integrable_sq
    (((wn_ct hc).norm.pow 2).integrableOn_compact isCompact_box)⟩

lemma via {u : Hy (V 4 → ℝ)} (hu : u ≲g[L2 (vol T)] σ)
    (hv : ∀ p : Hy (V 4), Ev (p ∈ box T) → wn β f p ≲ u p) :
    Mass T β f σ :=
  hu.ldomOn _ ae_box fun p hp =>
    Budget.bound_base.mpr ((to_real (hv p hp)).trans (abs_same _).2)

lemma dom (hf : Mass T β f σ)
    (hh : ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖h p‖ ≲ ‖f p‖) :
    Mass T β h σ :=
  via hf.out fun p hp => (Bound.refl _).mul (hh p hp)

lemma congr (hf : Mass T β f σ) (he : Ev (EqOn g f (box T))) :
    Mass T β g σ :=
  hf.dom fun _ hp => ncongr (.refl _) ((he.and hp).mono fun hj => hj.1 hj.2)

lemma zero : Mass T β (fun _ => (0:E)) σ :=
  via GBound.lzero fun _ _ => .of_ev_eq (.of_forall (by simp [wn]))

lemma norm (hf : Mass T β f σ) : Mass T β (fun p => ‖f p‖) σ :=
  hf.dom fun _ _ => to_real (.refl _)

lemma add (hf : Mass T β f σ) (hg : Mass T β g σ) :
    Mass T β (fun p => f p + g p) σ := by
  refine via (hf.out.ladd hg.out) (fun p _ => ?_)
  simpa only [wn, ← mul_add] using
    (Bound.refl (wt β p)).mul (nle (.of_forall (norm_add_le (f p) (g p))))

lemma sub (hf : Mass T β f σ) (hg : Mass T β g σ) :
    Mass T β (fun p => f p - g p) σ := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.dom fun _ _ => .of_ev_eq (.of_forall (norm_neg _)))

lemma sum {s : Finset I} {u : Hy (I → V 4 → E)} (hu : ∀ i ∈ s, Mass T β (u i) σ) :
    Mass T β (fun p => ∑ i ∈ s, u i p) σ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hu
    obtain ⟨ha, hb⟩ := hu
    exact ha.add (ih hb)

lemma dom_real {r : Hy (V 4 → ℝ)} (hr : Mass T β r σ)
    (hh : ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖h p‖ ≲ r p) :
    Mass T β h σ :=
  hr.dom fun p hp => (hh p hp).trans (abs_same _).2

lemma prod (hf : Mass T β f σ) (hg : Mass T β h σ) :
    Mass T β (fun p => (f p, h p)) σ := by
  refine (hf.norm.add hg.norm).dom_real fun _ _ =>
    nle (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))))

lemma shift (hf : Mass T σ f τ)
    (hwt : ∀ p : Hy (V 4), Ev (p ∈ box T) → wt β p ≲ wt σ p) :
    Mass T β f τ :=
  via hf.out fun p hp => (hwt p hp).mul (.refl _)

lemma shift_std (hf : Mass T b f τ) (hb : Ev (0 ≤ β)) :
    Mass T β f τ :=
  hf.shift fun _ hp => (wt_upper hb).trans (wt_std hp b).2

lemma wt_bound
    (hwt : ∀ p : Hy (V 4), Ev (p ∈ box T) → wn β f p ≲ σ) :
    Mass T β f σ := by
  refine GBound.trans_base (GBound.lboundOn (r := σ) finite_vol _ ae_box ?_)
    (mulR (.refl _) (.const _))
  exact fun p hp => Budget.bound_base.mpr (to_real (hwt p hp))

lemma point (hb : Ev (0 ≤ β))
    (hp : ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖f p‖ ≲ σ) :
    Mass T β f σ :=
  wt_bound fun p h => mulL (wt_upper hb) (hp p h)

lemma l1 (hf : Mass T 0 f σ) : ∫ p, ‖f p‖ ∂vol T ≲ σ := by
  have h := (Budget.bound_base.mp (hf.out.lto1 finite_vol).lintegral_real).trans
    (mulL (.const _) (.refl _))
  simpa only [wn, wt_zero, one_mul] using h

end Mass

lemma Mass.unweight (hf : Mass T β f σ) (hb : Ev (0 ≤ β)) :
    Mass T 0 f (Real.exp (β*T)*σ) := by
  refine hf.out.lscaleOn _ ae_box (fun p hp => Budget.bound_base.mpr (nle ?_))
  filter_upwards [hp, hb] with i hp hb
  simp only [Real.norm_of_nonneg (wn_nonneg ..)]
  simp only [wn, wt_zero, one_mul]
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  unfold wt
  rw [← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg, sub_nonneg]
  exact mul_le_mul_of_nonneg_left (mem_box.mp hp).1 hb

/-! ## Degeneracy and limits -/

lemma vol_pos (hT : 0 < T) : 0 < (vol T).real univ := by
  simp only [Measure.real, vol, Measure.restrict_apply_univ]
  refine ENNReal.toReal_pos ?_ isCompact_box.measure_lt_top.ne
  exact ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume (box_interior hT))
    (measure_mono interior_subset))

section
open SmoothBranching.Extensions
variable [NormedSpace ℝ E]

lemma of_diff {x y : V 4 → E} (hT : 0 < T) (hf : Limit T f x) (hg : Limit T g y)
    (hs : σ ≺ 1) (h : Mass T 0 (f-g) σ) :
    EqOn x y (box T) := by
  let d : Hy (V 4 → E) := (f-g) - (x-y)
  obtain ⟨p, hp⟩ : ∃ p : Hy (V 4), Ev (p ∈ box T ∧ IsMaxOn (fun p => ‖d p‖) (box T) p) :=
    ev_exists.mp ((hf.approx.and hg.approx).mono fun k =>
      isCompact_box.exists_isMaxOn ((box_interior hT).mono interior_subset)
        (((k.1.sub k.2).sub (hf.nice.sub hg.nice)).continuousOn.norm))
  have sm : ‖d p‖ ≺ 1 := by
    refine Bound.trans_strict (nle ?_) ((hf.diff 0 p hp.left).add (hg.diff 0 p hp.left))
    apply Ev.of_forall
    intro i
    rw [show d p = (f-x) p - (g-y) p from sub_sub_sub_comm ..]
    exact (norm_sub_le ..).trans (add_le_add (norm_le_jnorm ..) (norm_le_jnorm ..))
  have dm : Mass T 0 d (‖d p‖ + |σ|) :=
    .point (.of_forall le_rfl) fun _ hq =>
      nle ((hp.and hq).mono fun k => (k.1.2 k.2).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have im : Mass T 0 (fun q => x q-y q) (‖d p‖+|σ|) := by
    refine ((h.mono ((abs_same _).2.trans ?_)).sub dm).congr (.of_forall (?_))
    · exact .of_le (.of_forall (abs_nonneg _))
        (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))
    · simp [d, EqOn]
  have io : ∫ q, ‖x q-y q‖ ∂vol T = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (near_zero.mpr
        ((to_real im.l1).trans_strict (sm.add ((abs_same _).1.trans_strict hs)))).tendsto
  have hk := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    ((hf.nice.sub hg.nice).continuousOn.norm.integrableOn_compact isCompact_box)).mp io
  exact Measure.eqOn_of_ae_eq
    (hk.mono (fun _ k => sub_eq_zero.mp (norm_eq_zero.mp k)))
    hf.nice.continuousOn hg.nice.continuousOn (closure_interior_box hT).ge

/-! ## Jets -/

lemma Mass.jet (hf : Mass T β (jnorm m f) σ) (hc : Ev (Nice T f))
    (l : Word) (hl : l.length ≤ m) : Mass T β (pds l f) σ :=
  hf.dom_real fun _ hp => (jet_iff (at_box hc hp)).mp (.refl (jnorm m f _)) l hl

lemma Mass.of_jet (hc : Ev (Nice T f))
    (h : ∀ l : Word, l.length ≤ m → Mass T β (pds l f) σ) :
    Mass T β (jnorm m f) σ := by
  have s := Mass.sum (s := words m) (fun l hl => (h l ((mem_words _).mp hl)).norm)
  refine s.dom_real fun p hp => to_real ((jet_iff (at_box hc hp)).mpr fun l hl => nle ?_)
  exact .of_forall (Finset.single_le_sum (fun l _ => norm_nonneg (pds l f p))
    ((mem_words _).mpr hl))

lemma nice_jet (hc : Ev (Nice T f)) : Ev (ContinuousOn (jnorm m f) (box T)) :=
  hc.mono fun k _ hp => (k.finite hp).continuousAt_jnorm.continuousWithinAt

lemma Uniform.mass (h : Uniform T m f σ) (hb : Ev (0 ≤ β)) :
    Mass T β (jnorm m f) σ :=
  .point hb fun p hp => to_real (h p hp)

lemma mass_zero_jet :
    Mass T β (jnorm 0 f) σ ↔ Mass T β f σ := by
  constructor <;> intro h <;> exact h.dom fun _ _ => .of_ev_eq (.of_forall (by simp [jnorm_zero]))

lemma jet_ready (hf : Ev (Nice T f)) (hp : Ev (p ∈ box T)) (m : ℕ) :
    JetAt .base m (jnorm m f p) f p :=
  ⟨at_box hf hp, .refl _⟩

lemma jbound (j : JetAt .base m σ f p) : jnorm m f p ≲ σ :=
  Budget.bound_base.mp j.bound

section
variable [NormedSpace ℝ F]

lemma jet_post (j : JetAt .base m σ f p) (L : E →L[ℝ] F) :
    JetAt .base m σ (fun x => L (f x)) p := by
  simpa using j.clm_comp (L := L) (Budget.bound_base.mpr (.const _))

lemma Mass.post (hf : Mass T β (jnorm m f) σ) (hc : Ev (Nice T f))
    (L : E →L[ℝ] F) :
    Mass T β (jnorm m (fun x => L (f x))) σ :=
  hf.dom_real fun _ hp => to_real (jbound (jet_post (jet_ready hc hp m) L))

lemma Uniform.post (hf : Uniform T m f σ) (hc : Ev (Nice T f))
    (L : E →L[ℝ] F) :
    Uniform T m (fun x => L (f x)) σ :=
  fun _ hp => jbound (jet_post (hf.jet hc hp) L)

lemma Mass.jet_pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : Hy (V 4 → G)}
    (hf : Mass T β (jnorm m f) σ) (hh : Mass T β (jnorm m h) σ)
    (fc : Ev (Nice T f)) (hc : Ev (Nice T h))
    (mk : ∀ (p : Hy (V 4)) (r : Hy ℝ), JetAt .base m r f p → JetAt .base m r h p →
      JetAt .base m r k p) :
    Mass T β (jnorm m k) σ := by
  refine (hf.add hh).dom_real fun p hp => to_real (jbound (mk p _ ?_ ?_))
  · exact (jet_ready fc hp m).mono (Budget.bound_base.mpr
      (.of_le (.of_forall (jnorm_nonneg ..))
        (.of_forall (le_add_of_nonneg_right (jnorm_nonneg ..)))))
  · exact (jet_ready hc hp m).mono (Budget.bound_base.mpr
      (.of_le (.of_forall (jnorm_nonneg ..))
        (.of_forall (le_add_of_nonneg_left (jnorm_nonneg ..)))))
end

lemma Mass.jet_pi [Fintype I] {u : Hy (V 4 → I → E)}
    (hc : ∀ i, Ev (Nice T (fun p => u p i)))
    (hu : ∀ i, Mass T β (jnorm m (fun p => u p i)) σ) :
    Mass T β (jnorm m u) σ := by
  refine (sum (s := Finset.univ) (fun i _ => hu i)).dom_real fun p hp =>
    to_real (jbound (.pi (fun i => (jet_ready (hc i) hp m).mono (Budget.bound_base.mpr
      (.of_le (.of_forall (jnorm_nonneg ..)) ?_)) )))
  exact .of_forall (Finset.single_le_sum
    (fun i _ => jnorm_nonneg m (fun p => u p i) p) (Finset.mem_univ i))

/-! ## Pullback across links -/
namespace Link
variable {l : Link} (hl : l.Valid T)
include hl

lemma volume_charge :
    AEMeasurable l.map (volume.restrict (l.live T)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (volume.restrict (l.live T)).map l.map ≤
      ENNReal.ofReal C • vol T := by
  classical
  have hm : MeasurableSet (l.live T) := compact_live.measurableSet
  have hc : ContinuousOn l.map (l.live T) :=
    fun p hp => (hl.cd p hp).continuousAt.continuousWithinAt
  have ha : AEMeasurable l.map (volume.restrict (l.live T)) := hc.aemeasurable hm
  have det_ct : ContinuousOn (fun p => |(fderiv ℝ l.map p).det|) (l.live T) := fun p hp =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hl.cd p hp).continuousAt_fderiv (by simp))).abs.continuousWithinAt
  obtain ⟨r, hr, hd⟩ := compact_live.exists_forall_le' det_ct
    (fun p hp => abs_pos.mpr (hl.det p hp))
  refine ⟨ha, r⁻¹, by positivity, Measure.le_iff.mpr fun s hs => ?_⟩
  rw [Measure.map_apply_of_aemeasurable ha hs, Measure.restrict_apply' hm,
    Measure.smul_apply, smul_eq_mul, vol, Measure.restrict_apply hs]
  let u := l.map ⁻¹' s ∩ l.live T
  have mu : MeasurableSet u := by
    have hp := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const hm
    refine (Eq.mp (congrArg MeasurableSet ?_) ((hp hs).inter hm))
    ext p
    by_cases hp : p ∈ l.live T <;> simp [u, hp]
  suffices hh : ENNReal.ofReal r * volume u ≤ volume (s ∩ box T) by
    have := mul_le_mul_right hh (ENNReal.ofReal r⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne',
      ENNReal.ofReal_one, one_mul] at this
  have dd p (hp : p ∈ u) := ((hl.cd p hp.2).differentiableAt (by simp)).hasFDerivAt
  have hs' : l.map '' u ⊆ s ∩ box T := image_subset_iff.mpr fun _ hp => ⟨hp.1, hl.maps hp.2⟩
  refine le_trans ?_ (measure_mono hs')
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image _ mu
    (fun p hp => (dd p hp).hasFDerivWithinAt) (hl.inj.mono inter_subset_right),
    ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem mu).mono fun p hp =>
    ENNReal.ofReal_le_ofReal (hd p hp.2))

lemma Valid.mass_jet {z : Hy (V 4 → State)}
    (hc : Ev (Nice T z)) (h : Mass T β (jnorm m z) σ) :
    Mass T β (jnorm m (l.transmit z)) σ := by
  obtain ⟨ha, C, hC, hm⟩ := volume_charge hl
  have h₁ := (h.out.lmap_scale (.of_forall hC) (.of_forall ha) (.of_forall hm)).trans_base
    (mulL (.const _) (.refl _))
  have h₂ := h₁.lindicator (.of_forall compact_live.measurableSet)
  refine Mass.via (h₂.lrestrict) fun p hp => ?_
  unfold wn
  by_cases hj : Ev (p ∈ l.live T)
  · have k := hl.linked hj (jet_ready hc (hj.mono fun g => hl.maps g) m)
    refine Bound.trans ((Bound.refl (wt β p)).mul ((to_real (jbound k)).trans (abs_same _).2))
      (.of_ev_eq ?_)
    filter_upwards [hj] with i hj
    simp [hj, wt, hl.time _ hj]
  · have k := linked_zero (z := z) (m := m) (σ := 0) hp hj
    have a := (Bound.refl (wt β p)).mul (to_real (jbound k))
    simp only [mul_zero] at a
    exact a.trans .zero

end Link

lemma view_mass [Fintype I] {l : I → I → Link} {z : Hy (Many I)}
    (hl : ∀ i j, (l i j).Valid T)
    (hc : ∀ j, Ev (Nice T (z j))) (h : ∀ j, Mass T β (jnorm m (z j)) σ)
    (i : I) : Mass T β (jnorm m (view l i z)) σ :=
  Mass.jet_pi (fun j => (hc j).mono fun g => (hl i j).apply g)
    (fun j => (hl i j).mass_jet (hc j) (h j))

/-! ## One coordinate at a time -/
section Fiber
open Function
variable {u v : V 4 → ℝ} {x : V 4}

abbrev span1 (T : ℝ) (i : Fin 4) := Icc (low T i) (high T i)

def fiber (T : ℝ) (i : Fin 4) (x : V 4) (u : V 4 → ℝ) :=
  ∫ r in span1 T i, u (update x i r)

lemma fiber_nonneg (i : Fin 4) (hu : Integrable u (vol T))
    (h : ∀ x ∈ box T, 0 ≤ fiber T i x u) :
    0 ≤ ∫ x, u x ∂vol T := by
  classical
  let e : ℝ × V 3 ≃ᵐ V 4 := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have mp : MeasurePreserving e (volume.prod volume) volume :=
    MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  have hm := isCompact_box (T := T) |>.measurableSet
  have big := (mp.integrable_comp_emb e.measurableEmbedding).mpr
    ((integrable_indicator_iff hm).mpr hu)
  unfold Function.comp at big
  rw [vol, ← integral_indicator hm, ← mp.integral_comp e.measurableEmbedding,
    integral_prod_symm _ big]
  refine integral_nonneg fun y => ?_
  by_cases hy : ∃ r, e (r, y) ∈ box T
  swap
  · push Not at hy
    simp [hy]
  obtain ⟨s, hs⟩ := hy
  refine (h _ hs).trans (le_of_eq ?_)
  rw [fiber, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have eq : update (e (s, y)) i r = e (r, y) := by
    apply e.symm.injective
    simp [e]
    exact congrArg Prod.snd (e.symm_apply_apply (s, y))
  have iff : e (r, y) ∈ box T ↔ r ∈ span1 T i := by
    rw [← eq]
    exact ⟨fun g => by simpa using mem_box_iff.mp g i, update_box hs⟩
  simp [indicator, iff, eq, span1]

lemma fiber_ct (i) (hx : x ∈ box T) (hc : ContinuousOn u (box T)) :
    ContinuousOn (fun r => u (update x i r)) (span1 T i) :=
  hc.comp (((cd_update i).continuous).comp (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hr => update_box hx hr

lemma fiber_int (i) (hx : x ∈ box T) (hc : ContinuousOn u (box T)) :
    IntegrableOn (fun r => u (update x i r)) (span1 T i) :=
  (fiber_ct i hx hc).integrableOn_compact isCompact_Icc

lemma fiber_mono (i : Fin 4) (hu : ContinuousOn u (box T))
    (hv : ContinuousOn v (box T))
    (h : ∀ x ∈ box T, fiber T i x u ≤ fiber T i x v) :
    ∫ x, u x ∂vol T ≤ ∫ x, v x ∂vol T := by
  rw [← sub_nonneg, ← integral_sub (hv.integrableOn_compact isCompact_box)
    (hu.integrableOn_compact isCompact_box)]
  refine fiber_nonneg i ((hv.sub hu).integrableOn_compact isCompact_box) fun x hx => ?_
  unfold fiber
  rw [integral_sub (fiber_int i hx hv) (fiber_int i hx hu)]
  exact sub_nonneg.mpr (h x hx)

lemma fiber_ivl (hT : 0 < T) (i : Fin 4) :
    fiber T i x u = ∫ r in low T i..high T i, u (update x i r) := by
  rw [fiber, span1, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le
    (low_lt_high hT i).le]

end Fiber

/-! ## Sobolev -/
namespace Freeze
open Function
variable [CompleteSpace E]

lemma line {a b s : ℝ} {u v : ℝ → E}
    (hd : ∀ r ∈ Icc a b, HasDerivAt u (v r) r)
    (hv : ContinuousOn v (Icc a b)) (hs : s ∈ Icc a b) :
    ∫ _r in Icc a b, ‖u s‖ ≤ ∫ r in Icc a b,
      ‖u r‖ + volume.real (Icc a b) * ‖v r‖ := by
  let D := ∫ r in Icc a b, ‖v r‖
  have hu : ContinuousOn u (Icc a b) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have iD := hv.norm.integrableOn_compact (μ := volume) isCompact_Icc
  have iu := hu.norm.integrableOn_compact (μ := volume) isCompact_Icc
  have c (d : ℝ) : IntegrableOn (fun _ => d) (Icc a b) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [integral_add iu (iD.const_mul _), integral_const_mul,
    ← smul_eq_mul, ← setIntegral_const, ← integral_add iu (c D)]
  refine setIntegral_mono_on (c _) (iu.add (c D)) measurableSet_Icc fun r hr => ?_
  refine (norm_le_norm_add_norm_sub' (u s) (u r)).trans (add_le_add le_rfl ?_)
  have sub : uIcc r s ⊆ Icc a b :=
    Icc_subset_Icc (le_min hr.1 hs.1) (max_le hr.2 hs.2)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (sub ht)) (hv.mono sub).intervalIntegrable]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set iD (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ ht => sub (Ioc_subset_Icc_self ht)))

def pin (l : Word) (y x : V 4) : V 4 :=
  fun i => if i ∈ l then y i else x i

lemma pin_ct (l : Word) (y : V 4) : Continuous (pin l y) :=
  continuous_pi fun i => by by_cases h : i ∈ l <;> simp [pin, h, continuous_apply, continuous_const]

variable {l : Word} {i : Fin 4} {x y : V 4} {u : V 4 → E}

lemma pin_box (l : Word) (hy : y ∈ box T) (hx : x ∈ box T) :
    pin l y x ∈ box T := by
  rw [mem_box_iff]
  intro i
  unfold pin
  split
  · exact mem_box_iff.mp hy i
  · exact mem_box_iff.mp hx i

lemma turn (hi : i ∉ l) (r : ℝ) :
    pin l y (update x i r) = update (pin l y x) i r := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [pin, hi]
  · simp [pin, h]

lemma stop (r : ℝ) :
    pin (i::l) y (update x i r) = update (pin l y x) i (y i) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [pin]
  · simp [pin, h]

def q (T : ℝ) (l : Word) (y) (u : V 4 → E) :=
  ∫ x, ‖u (pin l y x)‖ ∂vol T

lemma step (hi : i ∉ l) (hy : y ∈ box T) (hu : Nice T u) :
    q T (i::l) y u ≤ q T l y u + volume.real (span1 T i) * q T l y (pd i u) := by
  let c := volume.real (span1 T i)
  have ct (l) {u : V 4 → E} (h : Nice T u) :
      ContinuousOn (fun x => ‖u (pin l y x)‖) (box T) :=
    h.continuousOn.norm.comp (pin_ct l y).continuousOn (fun _ => pin_box l hy)
  have ct' : ContinuousOn (fun x => c * ‖pd i u (pin l y x)‖) (box T) :=
    continuousOn_const.mul (ct l (hu.pd i))
  unfold q
  rw [← integral_const_mul,
    ← integral_add ((ct l hu).integrableOn_compact isCompact_box)
      (ct'.integrableOn_compact isCompact_box)]
  refine fiber_mono i (ct _ hu) ((ct l hu).add ct') fun x hx => ?_
  have here := pin_box l hy hx
  unfold fiber
  simp only [stop, turn hi]
  exact line (fun _ hr => hu.deriv (update_box here hr))
    ((hu.pd i).continuousOn.comp
      ((cd_update i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hr => update_box here hr))
    (mem_box_iff.mp hy i)

lemma loop (hp : Ev (p ∈ box T)) (hf : Ev (Nice T f)) (hl : l.Nodup)
    (hm : ∀ t : Word, t.Nodup → t ⊆ l → Mass T 0 (pds t f) σ) :
    q T l p f ≲ σ := by
  induction l generalizing f with
  | nil =>
    have eq (y x) : pin [] y x = x := by funext j; simp [pin]
    simpa [q, eq] using (hm [] (by simp) (fun _ h => h)).l1
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have d := ih (hf.mono (fun k => k.pd i)) hl (by
      intro t ht htl
      have hii : i ∉ t := fun e => hi (htl e)
      have m := hm (t ++ [i]) (by
        simp [List.nodup_append, ht]
        rintro _ h rfl
        exact hii h) (by
        intro j hj
        simp only [List.mem_append, List.mem_singleton] at hj
        exact List.mem_cons.mpr (hj.symm.imp_right (fun h => htl h)))
      simp only [pds_append] at m
      exact m)
    have a := ih hf hl (fun t ht htl => hm t ht
      (fun _ h => List.mem_cons.mpr (Or.inr (htl h))))
    refine Bound.trans (.of_le (.of_forall (integral_nonneg (fun _ => norm_nonneg _))) ?_)
      (a.add (d.const_mul (volume.real (span1 T i))))
    exact (hp.and hf).mono fun h => step hi h.1 h.2

end Freeze

variable [CompleteSpace E]

lemma sobolev (hT : 0 < T) (hp : Ev (p ∈ box T)) (hf : Ev (Nice T f))
    (hm : ∀ t : Word, t.Nodup → Mass T 0 (pds t f) σ) :
    ‖f p‖ ≲ σ := by
  have h := Freeze.loop hp hf (l := List.finRange 4) (by decide) (fun t ht _ => hm t ht)
  apply Bound.trans _ (h.const_mul ((vol T).real univ)⁻¹)
  refine .of_ev_eq (.of_forall ?_)
  intro k
  have eq (x) : Freeze.pin (List.finRange 4) p x = p := by funext j; simp [Freeze.pin]
  simp only [Freeze.q, eq, integral_const, smul_eq_mul, inv_mul_cancel_left₀ (vol_pos hT).ne']

lemma short {l : Word} (hl : l.Nodup) : l.length ≤ 4 := by
  simpa using hl.length_le_card

lemma Mass.uniform (hT : 0 < T) (hf : Ev (Nice T f))
    (hm : Mass T b (jnorm m f) σ) {k : ℕ} (hk : k+4 ≤ m) :
    Uniform T k f σ := by
  intro p hp
  refine (jet_iff (at_box hf hp)).mpr fun l hl =>
    sobolev hT hp (hf.mono (fun g => g.pds l)) fun t ht => ?_
  simpa only [pds_append] using (hm.jet hf (t++l)
    (by simp; have := short ht; omega)).shift_std (β := 0) (.of_forall le_rfl)

end

/-! ## The energy inequality, in current form

Clocks can run away from zero in either direction.
-/

abbrev Current := Fin 4 → V 4 → ℝ

structure Flows (T : ℝ) (c : Current) : Prop where
  nice (i) : Nice T (c i)
  pos : ∀ x ∈ box T, 0 ≤ c 0 x
  bottom : ∀ x ∈ box T, x 0 = 0 → c 0 x = 0 ∧ pd 0 (c 0) x = 0
  side (i) : i ≠ 0 → ∀ x ∈ box T, x i = low T i ∨ x i = high T i → c i x = 0

def divc (c : Current) (x : V 4) := ∑ i, pd i (c i) x

namespace Flows
open Function

def dir (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma dir_small (t : Hy ℝ) : dir t ≲ 1 :=
  (abs_same _).2.trans (.of_ev_eq (.of_forall (by intro; unfold dir; split <;> simp)))

lemma mul_dir {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u t : X → ℝ} (ht : Measurable t) (hu : Integrable u μ) :
    Integrable (fun x => dir (t x) * u x) μ := by
  have hm : MeasurableSet {x | 0 ≤ t x} := ht measurableSet_Ici
  refine ((hu.indicator hm).sub (hu.indicator hm.compl)).congr (ae_of_all _ fun x => ?_)
  by_cases h : 0 ≤ t x <;> simp [indicator, dir, h]

def source (b : ℝ) (c : Current) (i) (x : V 4) :=
  dir (x 0) * (wt b x^2 * pd i (c i) x)

variable {c : Current} (hc : Flows T c)
include hc

lemma source_int (b) (i) : Integrable (source b c i) (vol T) :=
  mul_dir (measurable_pi_apply _)
    (((wt_ct.continuousOn.pow 2).mul ((hc.nice i).pd i).continuousOn).integrableOn_compact
      isCompact_box)

lemma space (hT : 0 < T) (b) (i) (hi : i ≠ 0) :
    0 ≤ ∫ x, source b c i x ∂vol T := by
  refine fiber_nonneg i (hc.source_int b i) fun x hx => ?_
  have hab := (low_lt_high hT i).le
  rw [fiber_ivl hT]
  simp only [source, wt, update_of_ne (Ne.symm hi), intervalIntegral.integral_const_mul]
  have sub := (uIcc_of_le hab).subset
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => (hc.nice i).deriv (update_box hx (sub hr)))
    (((fiber_ct i hx ((hc.nice i).pd i).continuousOn).mono sub).intervalIntegrable)]
  rw [hc.side i hi _ (update_box hx (right_mem_Icc.mpr hab)) (.inr (by simp)),
    hc.side i hi _ (update_box hx (left_mem_Icc.mpr hab)) (.inl (by simp))]
  simp

def cost (b : ℝ) (c : Current) (x : V 4) := 2*b * (wt b x^2 * c 0 x)

lemma cost_ct (b) : ContinuousOn (cost b c) (box T) :=
  continuousOn_const.mul ((wt_ct.continuousOn.pow 2).mul (hc.nice 0).continuousOn)

def prim (b d : ℝ) (c : Current) (x : V 4) (r : ℝ) :=
  d * Real.exp (-(b*(d*r)))^2 * c 0 (update x 0 r)

lemma derivative {d r : ℝ} {x : V 4} (hd : d=1 ∨ d=(-1))
    (hr : 0 ≤ d*r) (hx : update x 0 r ∈ box T) :
    HasDerivAt (prim b d c x)
      (source b c 0 (update x 0 r) - cost b c (update x 0 r)) r := by
  have hd₁ := (hc.nice 0).deriv hx
  have hd₂ := (((((hasDerivAt_id' r).const_mul d).const_mul b).neg.exp.pow
    2).const_mul d)
  refine (hd₂.mul hd₁).congr_deriv ?_
  simp only [source, cost, wt, update_self]
  have dd : dir r * pd 0 (c 0) (update x 0 r) = d * pd 0 (c 0) (update x 0 r) := by
    rcases eq_or_ne r 0 with rfl|h
    · rw [(hc.bottom _ hx (by simp)).2]
      simp
    rcases hd with rfl|rfl <;> unfold dir <;> split <;>
      first | rfl | exfalso; rcases lt_or_gt_of_ne h <;> linarith
  have dr : |r| = d*r := by
    rw [← abs_of_nonneg hr]
    rcases hd with rfl | rfl <;> simp
  rw [mul_left_comm (dir _), dd, dr]
  simp only [Pi.pow_apply, Pi.neg_apply]
  rcases hd with rfl|rfl <;> ring

lemma clock_face (hT : 0 < T) (b) :
    ∫ x, cost b c x ∂vol T ≤ ∫ x, source b c 0 x ∂vol T := by
  have is := hc.source_int b 0
  have ik := (hc.cost_ct b).integrableOn_compact (μ := volume) isCompact_box
  rw [← sub_nonneg, ← integral_sub is ik]
  refine fiber_nonneg 0 (is.sub ik) fun x hx => ?_
  let v r := source b c 0 (update x 0 r) - cost b c (update x 0 r)
  rw [fiber_ivl hT]
  change 0 ≤ ∫ r in -T..T, v r
  have iv : IntegrableOn v (Icc (-T) T) := by
    apply Integrable.sub _ (fiber_int 0 hx (hc.cost_ct b))
    apply mul_dir _ (fiber_int 0 hx
      (((wt_ct (b:=b)).continuousOn.pow 2).mul ((hc.nice 0).pd 0).continuousOn))
    simp
    exact measurable_id
  have lo := (neg_nonpos.mpr hT.le)
  have sub₁ : uIcc (-T) 0 ⊆ Icc (-T) T := by
    rw [uIcc_of_le lo]
    exact Icc_subset_Icc le_rfl hT.le
  have sub₂ : uIcc 0 T ⊆ Icc (-T) T := by
    rw [uIcc_of_le hT.le]
    exact Icc_subset_Icc lo le_rfl
  have i₁ := (iv.mono_set sub₁).intervalIntegrable
  have i₂ := (iv.mono_set sub₂).intervalIntegrable
  have boxr {r} (hr : r ∈ Icc (-T) T) : update x 0 r ∈ box T :=
    update_box (i := 0) hx hr
  have d₁ r (hr : r ∈ uIcc (-T) 0) : HasDerivAt (prim b (-1) c x) (v r) r :=
    hc.derivative (.inr rfl) (by simpa using ((uIcc_of_le lo).subset hr).2)
      (boxr (sub₁ hr))
  have d₂ r (hr : r ∈ uIcc 0 T) : HasDerivAt (prim b 1 c x) (v r) r :=
    hc.derivative (.inl rfl) (by simpa using ((uIcc_of_le hT.le).subset hr).1)
      (boxr (sub₂ hr))
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d₁ i₁,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d₂ i₂]
  unfold prim
  rw [(hc.bottom _ (boxr ⟨lo, hT.le⟩) (by simp)).1]
  have a := hc.pos _ (boxr (left_mem_Icc.mpr (lo.trans hT.le)))
  have b' := hc.pos _ (boxr (right_mem_Icc.mpr (lo.trans hT.le)))
  simp only [mul_zero, zero_sub, sub_zero, neg_mul, neg_neg]
  exact add_nonneg (mul_nonneg (by positivity) a) (mul_nonneg (by positivity) b')

def flux (b : ℝ) (c : Current) (x : V 4) :=
  dir (x 0) * (wt b x^2 * divc c x)

/-- Divergence with weight and boundaries: the favorable bulk term `cost`
comes from differentiating the exponential in time. Other derivatives of
the test density are avoided by splitting time; the current is flat
at the split as needed. -/
lemma energy (hT : 0 < T) (b) :
    ∫ x, cost b c x ∂vol T ≤ ∫ x, flux b c x ∂vol T := by
  have eq : flux b c = fun x => ∑ i, source b c i x := by
    funext x
    simp only [flux, source, divc, Finset.mul_sum]
  rw [eq, integral_finsetSum _ (fun i _ => hc.source_int b i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  exact le_add_of_le_of_nonneg (hc.clock_face hT b)
    (Finset.sum_nonneg fun i hi => hc.space hT b i (Finset.mem_erase.mp hi).1)

end Flows

/-- A gain at least of inverse square-root size. -/
def dip (b : ℝ) := Real.sqrt b⁻¹

open Flows

/-- A current controlling the solution squared, with L¹-control of its
divergence via a product of two factors with known size, improves the
solution estimate. -/
lemma energy_gain {c : Hy Current} (hT : 0 < T) (hb : Ev (0 < β)) (hc : Ev (Flows T c))
    (hf : Mass T β f σ) (hg : Mass T β h σ)
    (upper : ∀ p : Hy (V 4), Ev (p ∈ box T) → divc c p ≲ ‖f p‖ * ‖h p‖)
    (lower : ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖f p‖^2 ≲ c 0 p) :
    Mass T β f (dip β * σ) := by
  have hflux : flux β c ≲g[L1 (vol T)] (σ*σ) := by
    refine (hf.out.lprod hg.out).ldomOn _ ae_box fun p hp =>
      Budget.bound_base.mpr ((to_real ?_).trans (abs_same _).2)
    simp only [Real.norm_of_nonneg (wn_nonneg ..)]
    unfold wn flux
    refine mulL (dir_small _) (Bound.trans ((Bound.refl _).mul (upper p hp))
      (.of_ev_eq (.of_forall ?_)))
    intro; ring
  have hn : Ev (∀ᵐ p ∂vol T, 0 ≤ cost β c p) := by
    filter_upwards [hc, hb, ae_box] with i hc hb g
    exact g.mono fun p hp =>
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hc.pos p hp))
  have hcost : cost β c ≲g[L1 (vol T)] (σ*σ) := by
    refine GBound.lof_integral (hc.mono fun k =>
      (k.cost_ct β).norm.integrableOn_compact isCompact_box)
      (Budget.bound_base.mpr (Bound.trans (.of_le
        (.of_forall (integral_nonneg (fun _ => norm_nonneg _))) ?_)
        (Budget.bound_base.mp hflux.lintegral_real)))
    filter_upwards [hc, hn] with i hc hn
    exact le_trans (integral_congr_ae
      (hn.mono fun _ g => Real.norm_of_nonneg g)).le (hc.energy hT β)
  refine GBound.lof_sq ((hcost.lscaleOn (s := β⁻¹) _ ae_box ?_).trans_base ?_)
  · intro p hp
    refine Budget.bound_base.mpr ((to_real ?_).trans ((Bound.refl _).mul (abs_same _).2))
    simp only [Real.norm_of_nonneg (wn_nonneg ..)]
    unfold wn
    simp only [mul_pow]
    refine ((Bound.refl _).mul (lower p hp)).trans ?_
    refine Bound.trans (.of_ev_eq ?_) ((Bound.refl _).const_mul 2⁻¹)
    filter_upwards [hb] with i hb
    unfold cost
    field_simp
  · refine .of_ev_eq ?_
    filter_upwards [hb] with i hb
    rw [mul_pow, dip, Real.sq_sqrt (by positivity), sq]

variable [NormedSpace ℝ E] {u v : V 4 → E} {x : V 4}

lemma pair_bound (L : Pairing E) (x : Hy E) {y : Hy E}
    (hy : ‖y‖ ≲ σ) : L x y ≲ ‖x‖ * σ :=
  of_real (napp ((napply (.const _) (.refl _)).mul hy))

lemma Nice.pair (hu : Nice T u) (hv : Nice T v) (L : Pairing E) :
    Nice T (fun x => L (u x) (v x)) :=
  fun _ hx => ((hu.map L) _ hx).clm_apply (hv _ hx)

lemma Nice.pair_pd (hu : Nice T u) (hv : Nice T v) (hx : x ∈ box T)
    (L : Pairing E) (i) :
    pd i (fun x => L (u x) (v x)) x =
      L (pd i u x) (v x) + L (u x) (pd i v x) := by
  rw [pd_clm_apply ((hu.map L).diff hx) (hv.diff hx),
    pd_clm_comp L (hu.diff hx)]

structure Bottom (T : ℝ) (u : V 4 → E) : Prop where
  nice : Nice T u
  zero : ∀ x ∈ box T, x 0 = 0 → u x = 0

lemma Vanishes.bot (h : Vanishes T u) : Bottom T u :=
  ⟨h.nice, fun _ => h.val⟩

/-! ## Pure transport -/

namespace Clock

def c (L : Pairing E) (u : V 4 → E) : Current :=
  fun i => if i=0 then fun x => L (u x) (u x) else fun _ => 0

lemma flows {L : Pairing E} (he : PDE.IsEnergy L) (hu : Bottom T u) :
    Flows T (c L u) where
  nice := by intro i; unfold c; split; exact hu.nice.pair hu.nice L; exact .const _
  pos := by intro x _; simpa [c] using he.nonneg (u x)
  bottom := by
    intro x hx ht
    simp [c, hu.nice.pair_pd hu.nice hx, hu.zero x hx ht]
  side := by intro i hi; simp [c, hi]

lemma div {L : Pairing E} (he : PDE.IsEnergy L) (hu : Nice T u) (hx : x ∈ box T) :
    divc (c L u) x = 2 * L (u x) (pd 0 u x) := by
  unfold divc
  rw [Finset.sum_eq_single 0]
  · simp [c, hu.pair_pd hu hx, two_mul, he.1 (pd 0 u x)]
  · intro i _ hi; simp [c, hi, pd]
  · simp

end Clock

lemma clock_gain [FiniteDimensional ℝ E]
    (hT : 0 < T) (hb : Ev (0 < β)) (hc : Ev (Bottom T f))
    (hf : Mass T β f σ) (hg : Mass T β (pd 0 f) σ) :
    Mass T β f (dip β * σ) := by
  obtain ⟨L, he⟩ := PDE.exists_isEnergy (E:=E)
  refine energy_gain hT hb (hc.mono (Clock.flows he)) hf hg (fun p hp => ?_) (fun p _ => ?_)
  · refine Bound.trans (.of_ev_eq ?_)
      ((pair_bound L (f p) (.refl ‖pd 0 f p‖)).const_mul 2)
    filter_upwards [hc, hp] with i hi hp
    exact Clock.div he hi.nice hp
  · simp only [Clock.c, ite_true]
    exact quad_low L (a := ContinuousLinearMap.id ℝ E) he.2 (.const _) _

/-! ## Spin -/
open Symbol
namespace Principal
variable {A : V 4 → Coeff} {R : EndS} {w : V 4 → Spin}
    (ha : Principal T R A)

def c (A : V 4 → Coeff) (w : V 4 → Spin) : Current :=
  fun i x => pairSpin (w x) (A x i (w x))

def lower (A : V 4 → Coeff) (w : V 4 → Spin) (x : V 4) : Spin :=
  ∑ i, pd i A x i (w x)

include ha

lemma curr (hw : Nice T w) (i) :
    Nice T (fun x => A x i (w x)) :=
  fun _ hx => (ha.nice.eval i _ hx).clm_apply (hw _ hx)

lemma formula (hw : Nice T w) (hx : x ∈ box T) (i) :
    pd i (c A w i) x = pairSpin (w x)
      (A x i (pd i w x) + A x i (pd i w x) + pd i A x i (w x)) := by
  unfold c
  rw [hw.pair_pd (ha.curr hw i) hx, pd_clm_apply ((ha.nice.eval i).diff hx) (hw.diff hx),
    pd_apply (ha.nice.diff hx), ← ha.sym x hx i (pd i w x),
    pdSpin.symm _ (w x), add_assoc, ← map_add (pairSpin (w x)),
    add_comm (A x i _) (pd i A x i _)]

lemma div (hw : Nice T w) (hx : x ∈ box T) :
    divc (c A w) x = pairSpin (w x) (action A w x + action A w x + lower A w x) := by
  simp only [divc, ha.formula hw hx, ← map_sum, Finset.sum_add_distrib, action, lower]

lemma flows (hg : ∀ x ∈ box T, Good (A x)) (hw : Bottom T w)
    (hr : Reflects T R w) :
    Flows T (c A w) where
  nice i := hw.nice.pair (ha.curr hw.nice i) pairSpin
  pos x hx := (hg x hx).pos.nonneg _
  bottom := by
    intro x hx ht
    rw [ha.formula hw.nice hx]
    simp [c, hw.zero x hx ht]
  side := by
    intro i hi x hx hs
    unfold c
    rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    · have g : Wall x := hs
      exact (ha.wall _ hx g).flux ha.mirror (hr _ hx g)
    · have g := ha.edge _ hx (.inr (.inl (by
        change x 2 = -(1/2) ∨ x 2 = 1/2 at hs
        rcases hs with e|e <;> simp [e])))
      rw [g.two]; simp
    · have g := ha.edge _ hx (.inr (.inr (by
        change x 3 = -(1/2) ∨ x 3 = 1/2 at hs
        rcases hs with e|e <;> simp [e])))
      rw [g.three]; simp

end Principal

structure Hyper (T : ℝ) (R : Hy EndS) (A : Hy (V 4 → Coeff)) : Prop where
  time : 0 < T
  ok : Ev (Principal T R A)
  safe (p : Hy (V 4)) : Ev (p ∈ box T) → Safe (A p)
  dt : Bdd T (pd 0 A)
  diag (i) : Bdd T (fun p => pd i A p i)

namespace Hyper
variable {A : Hy (V 4 → Coeff)} {R : Hy EndS} {w : Hy (V 4 → Spin)}
  (ha : Hyper T R A)
include ha

lemma good : Ev (∀ x ∈ box T, Good (A x)) :=
  ev_forall.mpr fun p => ev_imp.mpr fun hp => (ha.safe p hp).good

lemma nice : Ev (Nice T A) := ha.ok.mono Principal.nice

lemma gain (hb : Ev (0 < β))
    (hc : Ev (Bottom T w)) (hr : Ev (Reflects T R w))
    (hm : Mass T β w σ) (hf : Mass T β (action A w) σ) :
    Mass T β w (dip β * σ) := by
  have fl : Ev (Flows T (Principal.c A w)) := by
    filter_upwards [ha.ok, ha.good, hc, hr] with k hk hg hc hr
    exact hk.flows hg hc hr
  have hl : Mass T β (Principal.lower A w) σ :=
    Mass.sum (fun i _ => hm.dom fun p hp => napply (ha.diag i p hp) (.refl _))
  refine energy_gain ha.time hb fl hm ((hf.add hf).add hl) ?_ (fun p hp => (ha.safe p hp).time _)
  intro p hp
  refine Bound.trans (.of_ev_eq ?_) (pair_bound pairSpin _ (.refl _))
  filter_upwards [ha.ok, hc, hp] with i hk hc hp
  exact hk.div hc.nice hp

end Hyper

/-! ## Higher order gain

Tangential derivatives obey the same trace condition as the original.
Normal derivatives are then recovered from the equation. It is useful
to allow a cutoff also on the *number* of normal derivatives (at
least one), even for solutions smooth to all orders.
-/

omit [NormedSpace ℝ E] in
lemma Mass.eq {g : Hy (V 4 → E)} (hf : Mass T β f σ)
    (h : ∀ p : Hy (V 4), Ev (p ∈ box T) → Ev (g p = f p)) : Mass T β g σ :=
  hf.dom fun p hp => ncongr (.refl _) (h p hp)

lemma clock_high [FiniteDimensional ℝ E]
    (hT : 0 < T) (hb : Ev (0 < β)) (hv : Ev (Vanishes T f))
    (hf : Mass T β (jnorm m f) σ) (hg : Mass T β (jnorm m (pd 0 f)) σ) :
    Mass T β (jnorm m f) (dip β * σ) := by
  have hc := hv.mono Vanishes.nice
  refine Mass.of_jet hc fun l hl =>
    clock_gain hT hb (hv.mono fun h => (h.pds l).bot) (hf.jet hc l hl)
      ((hg.jet (hc.mono (fun h => h.pd 0)) l hl).congr ?_)
  exact hc.mono fun h _ hp => (h.comm hp l 0).symm

def Layer (T : ℝ) (β : Hy ℝ) (m d : ℕ) (f : Hy (V 4 → E)) (σ : Hy ℝ) : Prop :=
  ∀ l : Word, l.length ≤ m → l.count 1 ≤ d → Mass T β (pds l f) σ

variable {d : ℕ}

lemma Mass.layer (hc : Ev (Nice T f)) (h : Mass T β (jnorm m f) σ) :
    Layer T β m d f σ :=
  fun l hl _ => h.jet hc l hl

lemma Layer.jet (hc : Ev (Nice T f)) (h : Layer T β m d f σ) (hd : m ≤ d) :
    Mass T β (jnorm m f) σ :=
  Mass.of_jet hc fun l hl => h l hl ((List.count_le_length ..).trans (hl.trans hd))

omit [NormedSpace ℝ E] in
lemma Mass.list {u : Hy (I → V 4 → E)} (l : List I) (h : ∀ i ∈ l, Mass T β (u i) σ) :
    Mass T β (fun p => (l.map fun i => u i p).sum) σ := by
  induction l with
  | nil => exact Mass.zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact h.1.add (ih h.2)

/-- The source layer propagated to the commuted equation. -/
lemma commute {A : Hy (V 4 → Coeff)} {w : Hy (V 4 → Spin)} (hT : 0 < T)
    (ha : Ev (Nice T A)) (hw : Ev (Nice T w))
    (hf : Layer T β m d (action A w) σ)
    (hq : ∀ r s : Word, r.length + s.length ≤ m → r.count 1 + s.count 1 ≤ d →
      0 < r.length → ∀ i, Mass T β (fun p =>
        pds r A p i (pd i (pds s w) p)) σ)
    (l : Word) (hl : l.length ≤ m) (hd : l.count 1 ≤ d) :
    Mass T β (action A (pds l w)) σ := by
  obtain ⟨D, hs, e⟩ := commutator l
  have k := Mass.list D (u := fun rs => action (pds rs.1 A) (pds rs.2 w)) (by
    intro rs h
    obtain ⟨hne, hp⟩ := hs rs h
    refine Mass.sum (fun i _ => hq _ _ ?_ ?_ ?_ i)
    · rwa [← List.length_append, hp.length_eq]
    · rwa [← List.count_append, hp.count_eq]
    · exact List.length_pos_iff.mpr hne)
  refine ((hf l hl hd).sub k).congr ?_
  exact (ha.and hw).mono fun g _ hp => eq_sub_iff_add_eq.mpr (e hT g.1 g.2 hp).symm

namespace Hyper
variable {A : Hy (V 4 → Coeff)} {R : Hy EndS} {w : Hy (V 4 → Spin)}
    (ha : Hyper T R A)
include ha

lemma recover (hf : Mass T β (action A w) σ)
    (ht : ∀ i : Fin 4, i ≠ 1 → Mass T β (pd i w) σ) :
    Mass T β (pd 1 w) σ := by
  have k := Mass.sum (s := Finset.univ.erase (1 : Fin 4))
    (u := fun i p => A p i (pd i w p)) fun i hi =>
      (ht i (Finset.mem_erase.mp hi).1).dom fun p hp =>
        napply ((ha.safe p hp).bd i) (.refl _)
  refine (hf.sub k).dom fun p hp => ?_
  simp only [← action_recover]
  exact (ha.safe p hp).normal _

lemma clock_action (hb : Ev (0 < β)) (hv : Ev (Vanishes T w))
    (hf : Mass T β (action A w) σ)
    (ht : Mass T β (action A (pd 0 w)) σ)
    (hall : ∀ i, Mass T β (pd i w) σ) :
    Mass T β (action A w) (dip β*σ) := by
  refine clock_gain ha.time hb ?_ hf ?_
  · filter_upwards [hv, ha.nice] with i hv ha
    refine ⟨ha.action hv.nice, fun x hx ht => Finset.sum_eq_zero (fun j _ => ?_)⟩
    rw [show pd j w x = 0 from hv.word hx ht [j], map_zero]
  · have k : Mass T β (action (pd 0 A) w) σ :=
      Mass.sum fun i _ =>
        (hall i).dom fun p hp => napply (neval (ha.dt p hp) i) (.refl _)
    exact (k.add ht).congr ((ha.nice.and hv).mono fun g _ hp => pd_action g.1 g.2.nice 0 hp)

/-- See module description and `Layer`. `hf` estimates are inputs to
zeroth-order gain for purely tangential words. For words shorter than
maximum length, `clock_action` also upgrades them (a transport energy
type of Poincaré) because we control the time derivative as well. Thus
the action equations recover normal derivatives at no loss by induction. -/
lemma high_gain (hb : Ev (0 < β))
    (hv : Ev (Vanishes T w)) (hr : Ev (Reflects T R w))
    (hw : Layer T β m (d+1) w σ)
    (hf : ∀ l : Word, l.length ≤ m → l.count 1 ≤ d → Mass T β (action A (pds l w)) σ) :
    Layer T β m (d+1) w (dip β * σ) := by
  intro l hl hc
  induction n : l.count 1 using Nat.strong_induction_on generalizing l with
  | h k ih =>
    by_cases hm : 1 ∈ l
    swap
    · refine ha.gain hb (hv.mono fun g => (g.pds l).bot)
        ((hr.and hv).mono fun g => g.1.pds ha.time g.2.nice hm)
        (hw l hl hc) (hf l hl ?_)
      simp [List.count_eq_zero.mpr hm]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
    let r := s ++ t
    have len : r.length + 1 ≤ m := by simpa [r, add_assoc] using hl
    have eq : (s ++ 1 :: t).count 1 = r.count 1 + 1 := by simp [r, add_assoc]
    rw [eq] at hc n
    have cnt : r.count 1 ≤ d := by omega
    have act := ha.clock_action hb (hv.mono fun g => g.pds r)
      (hf r (by omega) cnt) (hf (0::r) len (by simpa))
      (fun i => hw (i::r) len (by simp [List.count_cons]; split <;> omega))
    refine (ha.recover act ?_).congr ?_
    · intro i hi
      have cnti : (i::r).count 1 = r.count 1 := by simp [hi]
      exact ih (r.count 1) (by omega) (i::r) len (by omega) cnti
    · filter_upwards [hv] with i hv
      intro p hp
      unfold r
      rw [pds_append, pds_append]
      exact (hv.nice.pds t).comm hp s 1

end Hyper
end

/-!
# Picard iteration

Given smooth linear solvability, we solve the nonlinear network by
iteration, keeping low norms in an invariant set and propagating bounds
of all orders.
-/

open Filter Set Ultra CEFE Symbol
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed FastCLM

variable {I : Type} [Fintype I]
  {T b : ℝ} {k m : ℕ} {σ τ β : Hy ℝ}

lemma at_top_pos (hb : Near atTop β) : Ev (0 < β) :=
  hb (eventually_gt_atTop 0)

lemma inv_tiny (hb : Near atTop β) : β⁻¹ ≺ 1 :=
  (abs_same _).2.trans_strict
    (near_zero.mp (tendsto_inv_atTop_zero.comp hb.tendsto))

lemma dip_tiny (hb : Near atTop β) : dip β ≺ 1 := by
  have hd := (tendsto_inv_atTop_zero.comp hb.tendsto).sqrt
  rw [Real.sqrt_zero] at hd
  exact (abs_same _).2.trans_strict (near_zero.mp hd)

lemma absorb (hb : Near atTop β) (hs : Ev (0 ≤ σ))
    (h : τ ≲ dip β * max σ τ) :
    Ev (τ ≤ σ / 2) := by
  obtain ⟨C, hC, h⟩ := h
  have k := dip_tiny hb
  have kd : (2*C) * dip β ≺ 1 :=
    ((Bound.refl _).const_mul _).trans_strict k
  filter_upwards [hs, h, kd.lt] with i hs h hk
  have hp := hs.trans (le_max_left σ τ)
  have kl := (le_abs_self _).trans hk.le
  rw [abs_one] at kl
  change |τ| ≤ C * |dip β * max σ τ| at h
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ dip β from Real.sqrt_nonneg _) hp)] at h
  have hle : τ ≤ max σ τ / 2 := by
    calc
      _ ≤ _ := (le_abs_self _).trans h
      _ = (2*C*dip β) * (max σ τ/2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (div_nonneg hp (by norm_num)) kl
  rcases le_total σ τ with h|h
  · rw [max_eq_right h] at hle; linarith
  · rwa [max_eq_left h] at hle

lemma into_max (hs : Ev (0 ≤ σ)) : σ ≲ max σ τ :=
  .of_le hs (.of_forall (le_max_left ..))

lemma into_max' (hs : Ev (0 ≤ τ)) : τ ≲ max σ τ :=
  .of_le hs (.of_forall (le_max_right ..))

lemma fixed_rate (P : Hy (ℝ → Prop)) (h : ∀ β : Hy ℝ, Near atTop β → Ev (P β)) :
    ∃ b : ℝ, 0 < b ∧ Ev (P b) :=
  let ⟨_, hs, he⟩ := underspill atTop P h
  let ⟨b, hb, hb'⟩ := ((eventually_gt_atTop 0).and hs).exists
  ⟨b, hb, he.mono fun g => g b hb'⟩

variable {p : Hy (V 4)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Hy (V 4 → E)}

lemma Uniform.cut (h : Uniform T m f σ) (hc : Ev (Nice T f)) (hk : k ≤ m) :
    Uniform T k f σ :=
  fun _ hp => jbound ((h.jet hc hp).of_le (.of_forall hk))

lemma Uniform.word (h : Uniform T m f σ) (hc : Ev (Nice T f))
    (hp : Ev (p ∈ box T)) (l : Word) (hl : l.length ≤ m) :
    ‖pds l f p‖ ≲ σ :=
  (jet_iff (at_box hc hp)).mp (h p hp) l hl

lemma Uniform.one (h : Uniform T m f σ) (hc : Ev (Nice T f))
    (hp : Ev (p ∈ box T)) (i) (hm : 1 ≤ m) :
    ‖pd i f p‖ ≲ σ :=
  h.word hc hp [i] hm

lemma Uniform.std {u : V 4 → E} (h : Nice T u) :
    Uniform T m u 1 :=
  fun _ hp => jbound (JetAt.of_compact isCompact_box (fun _ g => h.finite g) hp)

lemma Mass.jet_congr (hT : 0 < T)
    (hf : Mass T β (jnorm m f) σ) (fc : Ev (Nice T f)) (gc : Ev (Nice T g))
    (he : Ev (EqOn g f (box T))) :
    Mass T β (jnorm m g) σ := by
  refine Mass.of_jet gc fun l hl => (hf.jet fc l hl).congr ?_
  filter_upwards [gc, fc, he] with i gc fc he
  exact gc.pds_congr fc hT he l

end

lemma Mass.variable_scale {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (hf : Mass T β f σ)
    (hg : ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖g p‖ ≲ τ * ‖f p‖) :
    Mass T β g (τ*σ) := by
  refine hf.out.lscaleOn _ ae_box (fun p hp => Budget.bound_base.mpr ?_)
  simp only [Real.norm_of_nonneg (wn_nonneg ..)]
  unfold wn
  simpa only [mul_left_comm] using (Bound.refl (wt β p)).mul (hg p hp)

namespace Network
variable {l : I → I → Link} {n : Hy (Network I)} {z w : Hy (Many I)}

def size (T b : ℝ) (m : ℕ) (u : Many I) :=
  ∑ i, N T b (jnorm m (u i))

def Fine (T : ℝ) (z : Hy (Many I)) : Prop := ∀ i, Ev (Nice T (z i))
def Sups (T : ℝ) (m : ℕ) (z : Hy (Many I)) (σ : Hy ℝ) : Prop :=
  ∀ i, Uniform T m (z i) σ

lemma size_pos (T b m) (u : Many I) : 0 ≤ size T b m u :=
  Finset.sum_nonneg fun _ _ => N_nonneg ..

lemma size_ev : Ev (0 ≤ size T β m z) :=
  .of_forall (size_pos ..)

lemma by_size (hc : Fine T z) (h : size T β m z ≲ σ) (i : I) :
    Mass T β (jnorm m (z i)) σ :=
  (Mass.iff (nice_jet (hc i))).mpr
    ((Bound.of_le (.of_forall (N_nonneg ..)) (.of_forall
      (Finset.single_le_sum (fun i _ => N_nonneg T β (jnorm m (z i)))
        (Finset.mem_univ i)))).trans h)

lemma sized (h : ∀ i, Mass T β (jnorm m (z i)) σ) : size T β m z ≲ σ :=
  Bound.sum fun i _ => (h i).cost

lemma sized_zero : size T β m (I := I) 0 ≲ σ := by
  refine sized fun i => Mass.of_jet (.of_forall (.const _)) fun _ _ =>
    Mass.zero.congr (.of_forall ?_)
  intro k x _
  exact pds_zero

lemma size_zero (T b : ℝ) (m : ℕ) : size T b m (I := I) 0 = 0 :=
  ev_const.mp (bound_zero_iff.mp sized_zero)

omit [Fintype I] in
lemma fine (h : Ev (n.Field T z)) : Fine T z :=
  fun i => h.mono fun g => (g.vanishes i).nice

omit [Fintype I] in
lemma Fine.sub (hf : Fine T z) (hg : Fine T w) : Fine T (z-w) :=
  fun i => ((hf i).and (hg i)).mono fun h => h.1.sub h.2

lemma sups (hT : 0 < T) (hc : Fine T z) (h : size T b m z ≲ σ) (hk : k+4 ≤ m) :
    Sups T k z σ :=
  fun i => (by_size hc h i).uniform hT (hc i) hk

lemma sups_exp (hT : 0 < T) (hc : Fine T z) (hb : Ev (0 ≤ β))
    (h : size T β m z ≲ σ) (hk : k+4 ≤ m) :
    Sups T k z (Real.exp (β*T)*σ) :=
  fun i => ((by_size hc h i).unweight hb).uniform hT (hc i) hk

lemma sized_down (hc : Fine T z) (hk : k ≤ m)
    (h : size T b m z ≲ σ) (hb : Ev (0 ≤ β)) :
    size T β k z ≲ σ :=
  sized fun i => (Mass.of_jet (hc i)
    (fun t ht => (by_size hc h i).jet (hc i) t (ht.trans hk))).shift_std hb

/-! ## Uniform coefficient estimates -/

structure Setup (T : ℝ) (l : I → I → Link) (m : ℕ) (n : Hy (Network I))
    (z : Hy (Many I)) : Prop where
  time : 0 < T
  order : 2 ≤ m
  link : ∀ i j, (l i j).Valid T
  reg : Regular T l m n z
  nice : Fine T z
  low : Sups T (m/2) z 1

namespace Setup
variable (h : Setup T l m n z)
include h

lemma pairs (hp : Ev (p ∈ box T)) (i : I) :
    Tame.Pair m (m/2+1) (jnorm m (view l i z) p) (n.A l z i) (n.static i) p ∧
    Tame.Pair m (m/2+1) (jnorm m (view l i z) p) (n.F l z i) (n.source i) p :=
  h.reg.tame hp i (view_low h.link h.nice h.low hp i)

lemma low_a (i : I) : Uniform T (m/2) (n.A l z i) 1 :=
  fun _ hp => jbound ((h.pairs hp i).1.low _ (by omega) (by omega))

lemma nice_f (i : I) : Ev (Nice T (n.F l z i)) :=
  h.reg.feed.mono fun g => (g.source i).nice

lemma hyper (i : I) : Hyper T (n.mirror i) (n.A l z i) :=
  have ok := h.reg.feed.mono fun g => (g.input i).toPrincipal
  have bd (j) : Bdd T (pd j (n.A l z i)) :=
    fun _ hp => (h.low_a i).one (ok.mono Principal.nice) hp j
      (Nat.le_div_iff_mul_le (by decide) |>.mpr h.order)
  ⟨h.time, ok, h.reg.safe i, bd 0, fun j p hp => neval (bd j p hp) j⟩

end Setup

/-! ## Single step gain

The high norm of the input is at scale σ. The output is provisionally
charged at a scale τ, possibly larger; allowing low output derivatives
pointwise of size L with Lσ charged at τ suffices.
-/

structure Run (T : ℝ) (l : I → I → Link) (m : ℕ) (n : Hy (Network I))
    (z w : Hy (Many I)) (β σ τ L : Hy ℝ) : Prop extends Setup T l m n z where
  rate : Ev (0 < β)
  step : Ev (n.Step T l z w)
  data (i) : Uniform T m (n.source i) τ
  input : size T β m z ≲ σ
  output : size T β m w ≲ τ
  slack : σ ≲ τ
  bottom : Sups T (m/2+1) w L
  cost : L * σ ≲ τ

namespace Run
variable {L : Hy ℝ} (h : Run T l m n z w β σ τ L) (i : I)
include h

lemma vm : Mass T β (jnorm m (view l i z)) σ :=
  view_mass h.link h.nice (by_size h.nice h.input) i

lemma forcing : Mass T β (jnorm m (n.F l z i)) τ := by
  have hc := h.reg.feed.mono fun g => (g.basic.vanishes i).nice
  have hs := (h.data i).mass (h.rate.mono le_of_lt)
  refine Mass.of_jet (h.nice_f i) fun t ht => ?_
  have diff : Mass T β (fun p => pds t (n.F l z i) p - pds t (n.source i) p) σ :=
    (h.vm i).dom_real fun _ hp => (h.pairs hp i).2.diff t ht
  exact ((diff.mono h.slack).add (hs.jet hc t ht)).congr
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma fields : Fine T w :=
  fine (h.step.mono Step.toField)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma van (P : State →L[ℝ] E) : Ev (Vanishes T (fun p => P (w i p))) :=
  h.step.mono fun g => (g.vanishes i).map P

lemma smooth (P : State →L[ℝ] E) : Ev (Nice T (fun p => P (w i p))) :=
  (h.van i P).mono Vanishes.nice

lemma emit (P : State →L[ℝ] E) :
    Mass T β (jnorm m (fun p => P (w i p))) τ :=
  (by_size h.fields h.output i).post (h.fields i) P

lemma rhs (P : State →L[ℝ] E) {g : Hy (V 4 → E)} (gc : Ev (Nice T g))
    (he : Ev (EqOn g (fun p => P (n.F l z i p)) (box T))) :
    Mass T β (jnorm m g) τ :=
  ((h.forcing i).post (h.nice_f i) P).jet_congr h.time
    ((h.nice_f i).mono fun k => k.map P) gc he

lemma product (r t : Word) (hr : r.length ≤ m) (ht : t.length ≤ m)
    (hlo : r.length + t.length ≤ m+1) (j : Fin 4) :
    Mass T β (fun p => pds r (n.A l z i) p j (pds t (fun q => projSpin (w i q)) p)) τ := by
  have gc := h.smooth i projSpin
  have money := (h.emit i projSpin).jet gc t ht
  by_cases hk : r.length ≤ m/2
  · exact money.dom fun p hp => napply
      (neval ((h.low_a i).word (h.hyper i).nice hp r hk) j) (.refl _)
  let y : Hy (V 4 → Spin) := pds t (fun q => projSpin (w i q))
  let a : Hy (V 4 → Coeff) := pds r (n.static i)
  have h₁ : Mass T β (fun p => a p j (y p)) τ := by
    refine money.dom fun p hp => napply (neval ?_ j) (.refl _)
    have k := (h.pairs hp i).1.base
    exact (jet_iff k.cd).mp (jbound k) r hr
  have h₂ : Mass T β (fun p => (pds r (n.A l z i) p - a p) j (y p)) (L*σ) := by
    refine (h.vm i).variable_scale fun p hp => napp ?_
    have hy := ((h.bottom i).post (h.fields i) projSpin).word gc hp t (by omega)
    have ha := (neval ((h.pairs hp i).1.diff r hr) j).trans (abs_same _).2
    exact (ha.mul hy).trans (.of_ev_eq (.of_forall (mul_comm ..)))
  refine ((h₂.mono h.cost).add h₁).congr (.of_forall ?_)
  intro k p _
  exact (sub_add_cancel ..).symm

lemma spin : Mass T β (jnorm m (fun p => projSpin (w i p))) (dip β * τ) := by
  have ha := h.hyper i
  have gc := h.smooth i projSpin
  have ac := (ha.nice.and gc).mono fun k => k.1.action k.2
  refine Layer.jet gc (ha.high_gain h.rate (h.van i projSpin)
    (h.step.mono (fun g => g.reflects i))
    ((h.emit i projSpin).layer gc) ?_) (Nat.le_succ _)
  refine commute h.time ha.nice gc
    ((h.rhs i projSpin ac (h.step.mono (fun g _ hp => g.spin i _ hp))).layer ac) ?_
  intro r s hlen _ hr j
  exact h.product i r (j::s) (by omega) (by simp; omega) (by simp; omega) j

lemma tr : Mass T β (jnorm m (fun p => projTr (w i p))) (dip β * τ) :=
  clock_high h.time h.rate (h.van i projTr) (h.emit i projTr)
    (h.rhs i projTr ((h.smooth i projTr).mono (fun g => g.pd 0))
      (h.step.mono (fun g _ hp => g.tr i _ hp)))

lemma gain : size T β m w ≲ dip β * τ :=
  sized fun j => (h.tr j).jet_pair (h.spin j)
    (h.smooth j projTr) (h.smooth j projSpin) (fun _ _ hf hg => hf.prodMk hg)

end Run

/-! ## Invariant region -/

/-- Invariant low norm ball and qualitative room for differentiating
as many times as desired. -/
structure Gate (T : ℝ) (l : I → I → Link) (n : Network I) (m : ℕ)
    (b r s : ℝ) : Prop where
  time : 0 < T
  link : ∀ i j, (l i j).Valid T
  order : 19 ≤ m
  rad : 0 < r
  bound : 0 < s
  room : n.Room T r
  allow (u : Many I) : n.Field T u → size T b m u ≤ s →
    Within T l r u ∧ n.Feed T l u ∧
    ∀ v, n.Step T l u v → size T b m v ≤ s

/-- By weighted gain, a step gives the desired bound if the rate is
infinite. In checking the hypotheses of gain, `sups_exp` uses Sobolev
after undoing the exponential weight. Thus we include an upper bound on
the rate: `exp(rate*T) * σ ≤ rate⁻¹`, automatic for standard
positive rate. Extract a standard working rate by underspill. -/
lemma gate (hT : 0 < T) (pos : Ev (0 < σ)) (small : σ ≺ 1)
    (h : Bounds T l n m σ) (hm : 19 ≤ m) :
    ∃ b r : ℝ, Ev (n.Gate T l m b r σ) := by
  obtain ⟨r, hr, room⟩ := h.room
  suffices g : ∃ b : ℝ, 0 < b ∧ Ev (Real.exp (b*T) * σ ≤ b⁻¹ → n.Gate T l m b r σ) by
    obtain ⟨b, hb, g⟩ := g
    have k : b * Real.exp (b*T) * σ ≺ 1 :=
      ((Bound.refl _).const_mul _).trans_strict small
    refine ⟨b, r, ?_⟩
    filter_upwards [g, k.lt] with i g hk
    rw [mul_assoc, abs_one] at hk
    apply g
    rw [← mul_le_mul_iff_right₀ hb, mul_inv_cancel₀ hb.ne']
    exact (le_abs_self _).trans hk.le
  refine fixed_rate _ (fun β hb => ev_imp.mpr fun he => ?_)
  have ht := at_top_pos hb
  have tiny : Real.exp (β*T)*σ ≺ 1 :=
    (Bound.of_le (pos.mono (fun g => mul_nonneg (Real.exp_pos _).le g.le)) he).trans_strict
      (inv_tiny hb)
  suffices allow : Ev (∀ z, n.Field T z → size T β m z ≤ σ →
      Within T l r z ∧ n.Feed T l z ∧ ∀ w, n.Step T l z w → size T β m w ≤ σ) by
    filter_upwards [pos, room, allow] with j p rm al
    exact ⟨hT, h.link, hm, hr, p, rm, al⟩
  refine ev_forall.mpr fun z => ev_imp.mpr fun hf => ev_imp.mpr fun hz => ?_
  have money := Bound.of_le size_ev hz
  have uw := sups_exp hT (fine hf) (ht.mono le_of_lt) money (k := m/2) (by omega)
  have tz (i) : Tiny T (z i) :=
    fun p hp => ((uw i).val hp).trans_strict tiny
  have a : Setup T l m n z :=
    ⟨hT, by omega, h.link, h.reg hf tz, fine hf, fun i => (uw i).mono tiny.bound⟩
  refine (within_of_tiny hr h.link tz).and (a.reg.feed.and
    (ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_))
  let τ : Hy ℝ := max σ (size T β m w)
  have slack : σ ≲ τ := into_max (pos.mono le_of_lt)
  have output : size T β m w ≲ τ := into_max' size_ev
  have run : Run T l m n z w β σ τ (Real.exp (β*T) * τ) :=
    ⟨a, ht, hw, fun i p hp => (jbound (h.source i p hp)).trans slack, money, output, slack,
      sups_exp hT (fine (hw.mono Step.toField)) (ht.mono le_of_lt) output (by omega),
      (Bound.of_ev_eq (.of_forall (mul_right_comm ..))).trans (mulL tiny.bound (.refl _))⟩
  filter_upwards [pos, absorb hb (pos.mono le_of_lt) run.gain] with j p g
  exact g.trans (half_le_self p.le)

/-! ## Standard sequences of iterates -/

structure Path (T : ℝ) (l : I → I → Link) (n : Network I)
    (u : ℕ → Many I) : Prop where
  zero : u 0 = 0
  step (j) : n.Step T l (u j) (u (j+1))

namespace Gate
variable {N : Network I} {r s : ℝ} {u : ℕ → Many I}
  (g : Gate T l N m b r s)
include g

lemma path (solve : Solvable) : ∃ u, Path T l N u := by
  let S := {z // N.Field T z ∧ size T b m z ≤ s}
  let z : S := ⟨0, Field.zero, by rw [size_zero]; exact g.bound.le⟩
  have loop (x : S) : ∃ y : S, N.Step T l x.val y.val :=
    let ⟨_, feed, next⟩ := g.allow _ x.property.1 x.property.2
    let ⟨v, hv⟩ := feed.exists_step g.time solve
    ⟨⟨v, hv.toField, next v hv⟩, hv⟩
  choose f hf using loop
  exact ⟨fun j => (Nat.rec z (fun _ => f) j : S).val, rfl, fun _ => hf _⟩

variable (h : Path T l N u)
include h

lemma stage (j) : N.Field T (u j) ∧ size T b m (u j) ≤ s := by
  induction j with
  | zero =>
    rw [h.zero, size_zero]
    exact ⟨Field.zero, g.bound.le⟩
  | succ j ih =>
    exact ⟨(h.step j).toField, (g.allow _ ih.1 ih.2).2.2 _ (h.step j)⟩

lemma good (j) : Within T l r (u j) ∧ N.Feed T l (u j) :=
  let ⟨hf, hb⟩ := g.stage h j
  let ⟨a, c, _⟩ := g.allow _ hf hb
  ⟨a, c⟩

lemma ok (j : Hy ℕ) : Fine T (u j) :=
  fine (.of_forall (g.stage h j).1)

lemma inside (j : Hy ℕ) : Ev (Within T l r (u j)) :=
  .of_forall (g.good h j).1

lemma reg (k) (j : Hy ℕ) : Regular T l k N (u j) :=
  g.room.regular g.rad (g.inside h j) (.of_forall (g.good h j).2)

lemma low_size (j : Hy ℕ) : size T b m (u j) ≲ 1 :=
  (Bound.of_le size_ev (.of_forall (g.stage h j).2)).trans (.const _)

/-- Induction step. If we have already persisted through the orders
needed for half as many derivatives in sup norm, we can persist
at order k. We first choose a new rate of exponential decay. -/
lemma persist (hk : 2 ≤ k)
    (hu : ∀ j : Hy ℕ, Sups T (k/2+1) (u j) 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ j : Hy ℕ, size T a k (u j) ≲ 1 := by
  suffices a : ∃ a : ℝ, 0 < a ∧ Ev (∀ j, size T a k (u j) ≤ 1 →
      size T a k (u (j+1)) ≤ 1) by
    obtain ⟨a, ha, he⟩ := a
    have all (j) : size T a k (u j) ≤ 1 := by
      induction j with
      | zero => rw [h.zero, size_zero]; exact zero_le_one
      | succ j ih => exact ev_const.mp he j ih
    exact ⟨a, ha, fun j => .of_le size_ev (.of_forall (all j))⟩
  refine fixed_rate _ (fun β hb => ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_)
  have a : Setup T l k N (u j) :=
    ⟨g.time, hk, g.link, g.reg h _ j, g.ok h j,
      fun i => (hu j i).cut (g.ok h j i) (Nat.le_succ _)⟩
  let τ : Hy ℝ := max 1 (size T β k (u (j+1)))
  have slack : 1 ≲ τ := into_max (.of_forall zero_le_one)
  have src i := ((g.good h 0).2.basic.vanishes i).nice
  have run : Run T l k N (u j) (u (j+1)) β 1 τ 1 :=
    ⟨a, at_top_pos hb, .of_forall (h.step j), fun i => (Uniform.std (src i)).mono slack,
      .of_le size_ev hj, into_max' size_ev, slack, hu _, by simpa⟩
  exact (absorb hb (.of_forall zero_le_one) run.gain).mono
    fun k => k.trans (half_le_self zero_le_one)

lemma all_size (k) (j : Hy ℕ) : size T 0 k (u j) ≲ 1 := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases hk : k ≤ m
    · exact sized_down (g.ok h j) hk (g.low_size h j) (.of_forall le_rfl)
    have hm := g.order
    obtain ⟨a, _, ha⟩ := g.persist h (k:=k) (by omega)
      (fun j => sups g.time (g.ok h j) (ih (k/2+1+4) (by omega) j) le_rfl)
    exact sized_down (g.ok h j) le_rfl (ha j) (.of_forall le_rfl)

lemma all_sup (k) (j : Hy ℕ) : Sups T k (u j) 1 :=
  sups g.time (g.ok h j) (g.all_size h _ j) le_rfl

lemma setup (j : Hy ℕ) : Setup T l 2 N (u j) :=
  ⟨g.time, le_rfl, g.link, g.reg h 2 j, g.ok h j, g.all_sup h _ j⟩

end Gate

/-! ## Contraction -/

lemma by_zero (hc : Fine T z) (h : size T β 0 z ≲ σ) (i : I) :
    Mass T β (z i) σ :=
  mass_zero_jet.mp (by_size hc h i)

lemma size_pair
    (h₁ : ∀ i, Mass T β (fun p => projTr (z i p)) σ)
    (h₂ : ∀ i, Mass T β (fun p => projSpin (z i p)) σ) :
    size T β 0 z ≲ σ :=
  sized fun i => mass_zero_jet.mpr ((h₁ i).prod (h₂ i))

section Change
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype I] in
lemma Field.sub {n : Network I} {z w : Many I}
    (hz : n.Field T z) (hw : n.Field T w) : n.Field T (z-w) where
  vanishes i := (hz.vanishes i).sub (hw.vanishes i)
  reflects := by
    intro i p hp hx
    exact (map_sub (n.mirror i) (z i p).spin (w i p).spin).trans
      (congrArg₂ (·-·) (hz.reflects i p hp hx) (hw.reflects i p hp hx))
  constraint i p hp hx := by
    change n.constraint i (sp p) ((z i p).tr - (w i p).tr) = 0
    rw [map_sub, hz.constraint i p hp hx,
      hw.constraint i p hp hx, sub_self]

namespace Step
variable {N : Network I} {z₁ z₂ w₁ w₂ : Many I}
    (h₁ : N.Step T l z₁ w₁) (h₂ : N.Step T l z₂ w₂) {x : V 4}
include h₁ h₂
omit [Fintype I]

lemma pd_diff (P : State →L[ℝ] E) (i : I) (hx : x ∈ box T) (j) :
    pd j (fun p => P ((w₁-w₂) i p)) x =
      pd j (fun p => P (w₁ i p)) x - pd j (fun p => P (w₂ i p)) x := by
  simp only [Pi.sub_apply, map_sub]
  exact pd_fun_sub (((h₁.vanishes i).nice.map P).diff hx)
    (((h₂.vanishes i).nice.map P).diff hx)

lemma tr_diff (i : I) (hx : x ∈ box T) :
    pd 0 (fun p => projTr ((w₁-w₂) i p)) x =
      projTr (N.F l z₁ i x - N.F l z₂ i x) := by
  rw [h₁.pd_diff h₂ _ _ hx, map_sub]
  exact congrArg₂ (·-·) (h₁.tr i _ hx) (h₂.tr i _ hx)

lemma spin_diff (i : I) (hx : x ∈ box T) :
    action (N.A l z₁ i) (fun p => projSpin ((w₁-w₂) i p)) x =
      projSpin (N.F l z₁ i x - N.F l z₂ i x) -
      action (N.A l z₁ i - N.A l z₂ i) (fun p => projSpin (w₂ i p)) x := by
  rw [map_sub]
  have e₁ : action (N.A l z₁ i) (fun p => projSpin (w₁ i p)) x =
      projSpin (N.F l z₁ i x) := h₁.spin i _ hx
  have e₂ : action (N.A l z₂ i) (fun p => projSpin (w₂ i p)) x =
      projSpin (N.F l z₂ i x) := h₂.spin i _ hx
  rw [← e₁, ← e₂]
  simp only [action, h₁.pd_diff h₂ projSpin i hx]
  simp only [map_sub, Pi.sub_apply,
    sub_apply, Finset.sum_sub_distrib]
  abel

end Step
end Change

namespace Gate
variable {N : Network I} {r s : ℝ} {u : ℕ → Many I}
  (g : Gate T l N m b r s) (h : Path T l N u)
include g h

lemma contract (j k : Hy ℕ) (hb : Ev (0 < β))
    (hi : size T β 0 (u j - u k) ≲ σ)
    (ho : size T β 0 (u (j+1) - u (k+1)) ≲ σ) :
    size T β 0 (u (j+1) - u (k+1)) ≲ dip β * σ := by
  have hc := (g.ok h j).sub (g.ok h k)
  have vo : Ev (N.Field T (u (j+1) - u (k+1))) :=
    .of_forall ((h.step j).toField.sub (h.step k).toField)
  have mv (i) := mass_zero_jet.mp (view_mass g.link hc (by_size hc hi) i)
  have bd (i) (p : Hy (V 4)) (hp : Ev (p ∈ box T)) :=
    g.room.lip (g.inside h j) (g.inside h k) hp i
  have mf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : State →L[ℝ] E) (i) :
      Mass T β (fun p => P (N.F l (u j) i p - N.F l (u k) i p)) σ :=
    (mv i).dom fun p hp => napply (.const _) (bd i p hp).2
  have mo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : State →L[ℝ] E) (i) :
      Mass T β (fun p => P ((u (j+1)-u (k+1)) i p)) σ :=
    (by_zero (fine vo) ho i).dom fun _ _ => napply (.const _) (.refl _)
  apply size_pair
  · intro i
    refine clock_gain g.time hb (vo.mono fun z => ((z.vanishes i).map projTr).bot)
      (mo _ _) ((mf projTr i).congr ?_)
    exact .of_forall (fun hx => (h.step j).tr_diff (h.step k) i hx)
  · intro i
    refine ((g.setup h j).hyper i).gain hb
      (vo.mono (fun z => ((z.vanishes i).map projSpin).bot))
      (vo.mono (fun z => z.reflects i)) (mo _ _) ?_
    have gc := g.ok h (k+1) i
    have low := (g.all_sup h 1 (k+1) i).post gc projSpin
    have term : Mass T β (action (N.A l (u j) i - N.A l (u k) i)
        (fun p => projSpin (u (k+1) i p))) σ :=
      Mass.sum fun a _ => (mv i).dom fun p hp =>
        napp (mulR (neval (bd i p hp).1 a)
          (low.one (gc.mono fun z => z.map _) hp a le_rfl))
    exact ((mf projSpin i).sub term).congr
      (.of_forall (fun hx => (h.step j).spin_diff (h.step k) i hx))

lemma close (j : Hy ℕ) (hj : Near atTop j) :
    size T 0 0 (u j - u (j+1)) ≺ 1 := by
  let v a j := size T a 0 (u j-u (j+1))
  obtain ⟨a, _, ha⟩ := fixed_rate (fun β => ∀ j : ℕ, v β (j+1) ≤ v β j / 2)
    (fun β hb => ev_forall.mpr fun p =>
      absorb hb size_ev (g.contract h p (p+1) (at_top_pos hb)
        (into_max size_ev) (into_max' size_ev)))
  have iv (j : ℕ) : v a j ≤ v a 0 * (1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact (ev_const.mp ha j).trans (by gcongr)
  have tv : Tendsto (v a) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ => size_pos ..) (.of_forall iv)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul (v a 0)
  exact ((sized_down ((g.ok h j).sub (g.ok h (j+1))) le_rfl
    (.refl (v a j)) (.of_forall le_rfl)).trans (abs_same _).2).trans_strict
      (near_zero.mp (hj.map tv))

/-! ## The limit, for standard networks -/

variable [Seeley.Theory]

lemma cluster (j : Hy ℕ) :
    ∃ x : Many I, ∀ i, Limit T (u j i) (x i) :=
  Classical.skolem.mp (fun i => ascoli g.time (g.ok h j i)
    (fun k => g.all_sup h k j i))

omit h in
/-- A limit solves since successive differences tend to zero. The extra
condition records jet bounds by gated states, used to control the
solution *internally*. -/
lemma result (solve : Solvable) :
    ∃ v : Many I, N.Step T l v v ∧ (∀ i, ContDiff ℝ ∞ (v i)) ∧
      ∀ i (t : Word), ∀ p ∈ box T,
        ∃ z : Many I, N.Field T z ∧ size T b m z ≤ s ∧
          ‖pds t (v i) p‖ ≤ 2 * ‖pds t (z i) p‖ := by
  obtain ⟨u, h⟩ := g.path solve
  obtain ⟨j, hj⟩ := exists_near (atTop (α := ℕ))
  obtain ⟨x, hx⟩ := g.cluster h j
  obtain ⟨v, hv⟩ := g.cluster h (j+1)
  have eq i : EqOn (x i) (v i) (box T) :=
    of_diff g.time (hx i) (hv i) (g.close h j hj)
      (by_zero ((g.ok h j).sub (g.ok h (j+1))) (.refl _) i)
  refine ⟨v, g.room.limit g.link (.of_forall (h.step j)) (g.inside h j)
    (fun i p hp => ?_) hv, fun i => (hv i).smooth, ?_⟩
  · rw [← eq i hp]
    exact (hx i).val _ hp
  intro i t p hp
  have k : Ev (‖pds t (v i) p‖ ≤ 2 * ‖pds t (u (j+1) i) p‖) := by
    by_cases ht : 0 < ‖pds t (v i) p‖
    · have kk : Ev (‖pds t (v i) p‖ / 2 < ‖pds t (u (j+1) i) p‖) :=
        ((hv i).word p hp t).norm (lt_mem_nhds (half_lt_self ht))
      exact kk.mono
        (fun hz => (div_lt_iff₀' zero_lt_two |>.mp hz).le)
    · exact .of_forall ((not_lt.mp ht).trans (by positivity))
  refine ev_const.mp (k.mono fun hh => ⟨u (j+1), (g.stage h _).1, (g.stage h _).2, hh⟩)

end Gate
end Network

open Network

theorem iterate [Seeley.Theory] (solve : Solvable) : Picard where
  solve {I} _ {T} {l} {n} {σ} {k} hT pos small h := by
    obtain ⟨b, r, hg⟩ := gate hT pos small h (by omega)
    obtain ⟨v, hv⟩ := ev_exists.mp (hg.mono fun g => g.result solve)
    refine ⟨v, hv.left, hv.right.left.mono (fun g i p _ => ?_), ?_⟩
    · exact Eventually.of_forall fun _ => (g i).contDiffAt
    intro i p hp
    have hc := fine (hv.left.mono Step.toField)
    have cp := at_box (m := k) (hc i) hp
    refine ⟨cp, Budget.bound_base.mpr ((jet_iff cp).mpr ?_)⟩
    intro t ht
    obtain ⟨z, hz⟩ := ev_exists.mp ((hv.and hp).mono fun g => g.1.2.2 i t p g.2)
    have gc := fine hz.left
    have m := Bound.of_le size_ev hz.right.left
    have s := sups hT gc m (k:=k) (by omega) i
    exact nvia ((s.word (gc i) hp t ht).const_mul 2) hz.right.right

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half
