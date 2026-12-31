module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Mild
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Barrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Exterior estimate and local reduction

This includes a trace estimate controlling thin taper strips by the
first-jet energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Set _root_.Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

namespace Trace

variable {a b : ℝ} {u : X4 → ℝ}

theorem ibp (h : TestField 1 a b u) (hab : a ≤ b) (i : Fin 3) :
    Integrable (pd i.succ u) (bulkμ a b) ∧ ∫ x, pd i.succ u x ∂bulkμ a b = 0 := by
  let J : Fin 4 → X4 → ℝ := fun j => if j = i.succ then u else 0
  have e (x : X4) : currentDiv J x = pd i.succ u x := by
    unfold currentDiv
    rw [Finset.sum_eq_single i.succ]
    · simp [J]
    · intro j _ hj; simp only [J, ite_eq_right hj,pd_zero]
    · simp
  constructor
  · apply integrable_closed _ (compact_pd h.compact _) (isClosed_slab4 isClosed_Icc)
    exact fun x hx => ((h.cd x hx).pd i.succ
      (show (0:ℕ∞ω)+1 ≤ 1 from le_rfl)).continuousAt.continuousWithinAt
  · have w := integral_slab4_currentDiv hab (J := J)
      (fun j x hx => by unfold J; split; exact h.cd x hx; exact contDiffAt_const)
      (fun j => by unfold J; split; exact h.compact; exact HasCompactSupport.zero)
    simp only [e] at w
    simpa [J,Ne.symm (Fin.succ_ne_zero i)] using w

def weight (δ : ℝ) (s : ℝ) := δ⁻¹ / (1 + (s * δ⁻¹)^2)

def turn (c δ : ℝ) (s : ℝ) := c * Real.arctan (s * δ⁻¹)

theorem turn_cd {c δ} : ContDiff ℝ 1 (turn c δ) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.mul contDiff_const))

theorem turn_deriv (c δ s : ℝ) : HasDerivAt (turn c δ) (c * weight δ s) s := by
  convert! ((Real.hasDerivAt_arctan _).comp s ((hasDerivAt_id' s).mul_const δ⁻¹)).const_mul c using 1
  unfold weight
  ring

def field (c δ : ℝ) (ρ u : X4 → ℝ) := (turn c δ ∘ ρ) * (u * u)

theorem field_eq {ρ : X4 → ℝ} (c δ : ℝ) (i : Fin 4) {x}
    (h : DifferentiableAt ℝ u x) (d : DifferentiableAt ℝ ρ x) :
    pd i (field c δ ρ u) x =
      c * pd i ρ x * weight δ (ρ x) * (u x)^2 +
      2 * turn c δ (ρ x) * u x * pd i u x := by
  have t := turn_deriv c δ (ρ x)
  unfold field
  rw [pd_mul (t.differentiableAt.comp x d) (h.mul h),pd_mul h h,
    pd_comp t.differentiableAt d,t.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Function.comp_apply,Pi.mul_apply]
  ring

def price (c : ℝ) := √(2 * (|c| * (Real.pi/2)))

theorem point {ρ : X4 → ℝ} (c : ℝ) {δ : ℝ} (p : 0 < δ) (i : Fin 4)
    {x} (h : DifferentiableAt ℝ u x)
    (d : x ∈ tsupport u → DifferentiableAt ℝ ρ x ∧ 1 ≤ c * pd i ρ x) :
    weight δ (ρ x) * (u x)^2 ≤
      pd i (field c δ ρ u) x + (price c)^2 * ‖j1 u x‖^2 := by
  by_cases dx : x ∈ tsupport u
  · obtain ⟨hd,v⟩ := d dx
    rw [field_eq _ _ _ h hd,add_assoc]
    have ge : 0 ≤ weight δ (ρ x) := by unfold weight; positivity
    refine (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ge v) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp ?_))
    apply (neg_le_abs _).trans
    have a : |u x| ≤ ‖j1 u x‖ := le_max_left ..
    have b : |pd i u x| ≤ ‖j1 u x‖ :=
      (norm_le_pi_norm (grad u x) i).trans (le_max_right ..)
    unfold turn price
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      Real.sq_sqrt (by positivity),sq, ← mul_assoc _ ‖j1 u x‖ _]
    gcongr
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩

  · have e : field c δ ρ u =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp dx] with y h
      simp [field,h]
    rw [e.pd_eq,pd_zero,image_eq_zero_of_notMem_tsupport dx,j1_vanish dx]
    simp

theorem scalar {ρ : X4 → ℝ} (c : ℝ) {δ : ℝ} (p : 0 < δ) (i : Fin 3)
    (hab : a ≤ b) (h : TestField 1 a b u)
    (d : ∀ x ∈ tsupport u, ContDiffAt ℝ 1 ρ x ∧ 1 ≤ c * pd i.succ ρ x)
    {M} (g : L2 (bulkμ a b) (j1 u) M) :
    L2 (bulkμ a b) (fun x => √(weight δ (ρ x)) * u x) (price c * M) := by
  have t : TestField 1 a b (field c δ ρ u) := by
    apply h.on_support
    · intro x hx; simp [field,image_eq_zero_of_notMem_tsupport hx]
    · intro x hx dx
      exact (turn_cd.contDiffAt.comp x (d x dx).1).mul ((h.cd _ hx).mul (h.cd _ hx))
  obtain ⟨j,e⟩ := ibp t hab i
  obtain ⟨m,f,int,w,l⟩ := g
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) m,fun x => pd i.succ (field c δ ρ u) x + (price c)^2 * f x,
    j.add (int.const_mul _),?_,?_⟩

  · filter_upwards [w,ae_restrict_mem (isClosed_slab4 isClosed_Icc).measurableSet] with x w hx
    simp only [OneTwo.pow_two, Real.norm_eq_abs, sq_abs,mul_pow]
    rw [Real.sq_sqrt (by unfold weight; positivity)]
    exact (point c p _ ((h.cd _ hx).differentiableAt (by decide)) (fun dx =>
      ⟨(d _ dx).1.differentiableAt (by decide),(d _ dx).2⟩)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left w (sq_nonneg _)))
  · simp only [OneTwo.pow_two,mul_pow]
    rw [integral_add j (int.const_mul _),e,zero_add,integral_const_mul]
    exact mul_le_mul_of_nonneg_left l (sq_nonneg _)

end Trace

variable {I : Type} [Fintype I] {s : Scale} {T : ℝ}
  {P₀ : X4 → LC I ℝ} {P : Hy (X4 → LC I ℝ)}
  {a b : Hy ℝ} {w : Hy (X4 → I → ℝ)}
  {p : X4} {ρ : X4 → ℝ} {δ : Hy ℝ}

local notation "μ" => bulkμ a b

namespace Trace

theorem estimate (hab : Ev (a ≤ b)) (h : Ev (TestField 1 a b w))
    (pos : Ev (0 < δ)) (i : Fin 3) (c : ℝ)
    (d : Ev (∀ x ∈ tsupport w, ContDiffAt ℝ 1 ρ x ∧ 1 ≤ c * pd i.succ ρ x))
    (g : j1 w ≲g[L2 μ] 1) :
    (fun x => √(weight δ (ρ x)) • w x) ≲g[L2 μ] 1 := by
  apply GBound.lof_clm
  intro L
  have g' : j1 (L ∘ w) ≲g[L2 μ] 1 :=
    g.ldomSet (bulk_meas ..) fun _ hx =>
      Budget.base.of_bound (jet_clm L (filter_all _ =>
        ((¡h).cd _ ¡hx).differentiableAt (by decide)))
  obtain ⟨M,m,j⟩ := g'
  simp only [map_smul,smul_eq_mul]
  exact ⟨_, filter_all _ => scalar c ¡pos i ¡hab ((¡h).comp L)
    (fun x hx => (¡d) x (tsupport_comp_subset (map_zero L) _ hx)) ¡m, by ugrow [j]⟩

theorem level (cd : ContDiffAt ℝ 1 ρ p) (n : sp (grad ρ p) ≠ 0) :
    ∃ χ : X4 → ℝ, Cut χ ∧ χ =ᶠ[𝓝 p] 1 ∧ ∃ i : Fin 3, ∃ c : ℝ,
      ∀ x ∈ tsupport χ, ContDiffAt ℝ 1 ρ x ∧ 1 ≤ c * pd i.succ ρ x := by
  obtain ⟨i,t⟩ : ∃ i : Fin 3, pd i.succ ρ p ≠ 0 :=
    not_forall.mp fun h => n (funext h)
  let c := 2 / pd i.succ ρ p
  have e : 1 < c * pd i.succ ρ p := by unfold c; rw [div_mul_cancel₀ _ t]; norm_num
  have g := cd.pd i.succ (show (0 : ℕ∞ω)+1 ≤ 1 by decide)
  have e' : ∀ᶠ x in 𝓝 p, 1 < c * pd i.succ ρ x :=
    (continuousAt_const.mul g.continuousAt) (lt_mem_nhds e)
  obtain ⟨U,m,o,hp⟩ := mem_nhds_iff.mp ((cd.eventually (by decide)).and e')
  obtain ⟨χ,h,t,g⟩ := Cut.make isCompact_singleton o (singleton_subset_iff.mpr hp)
  exact ⟨χ,h,g _ rfl,i,c,fun x hx => ⟨(m (t hx)).1,(m (t hx)).2.le⟩⟩

end Trace

abbrev probe (a b : ℝ) (p : X4) (r : ℝ) :=
  (bulkμ a b).restrict (Metric.ball p r)

variable {r : Hy ℝ}

local notation "ν" => probe a b p r

theorem probe_ae : Ev (∀ᵐ x ∂ν, x ∈ slab4 (Icc a b) ∧ x ∈ Metric.ball p r) :=
  (bulk_ae a b).mono fun h => (ae_restrict_of_ae h).and (ae_restrict_mem measurableSet_ball)

theorem probe_near (hr : Near (𝓝 0) r) {x : Hy X4} (hx : Ev (x ∈ Metric.ball p r)) :
    Near (𝓝 p) x := near_nhds_iff.mpr (by
      change Ev (dist x p < r) at hx
      have q : Ev (0 ≤ dist x p) := .of_forall dist_nonneg
      ugrow [near_zero_iff.mp hr,hx,q])

namespace Prepared

variable (h : Prepared s T P₀ P a b w)
include h

theorem pw : Ev (Per a b (pot P w)) :=
  filter_all _ => fun t ht => ((¡(h.full.actual' h.interval)).per t ht).map₂
    ((¡h.field).per t ht) (fun q x => potL q x)

theorem jet_local {K : Set X4} (k : IsCompact K) :
    j1 w ≲g[L2 ((μ).restrict K)] 1 :=
  h.jet.lcyl (filter_all _ => ((¡h.field).jet ¡h.interval.lt (m := 1) (by decide)).per) k

theorem poly_local {K : Set X4} (k : IsCompact K) :
    j2 w ≲g[s.poly, L2 ((μ).restrict K)] 1 :=
  h.poly.lcyl (filter_all _ => ((¡h.field).jet2 ¡h.interval.lt (m := 0) (by decide)).per) k

theorem error_local {K : Set X4} (k : IsCompact K) :
    wc P w ≺₀g[s.poly, L2 ((μ).restrict K)] 1 :=
  h.error.lcyl (filter_all _ => (wc_field
    ((¡(h.full.actual' h.interval)).of_le (m := 0) (by decide))
    ¡h.field ¡h.interval.lt (by decide)).per) k

theorem w_local (hr : Near (𝓝 0) r) : w ≲g[L2 ν] 1 :=
  ((h.jet_local (isCompact_closedBall p 1)).lsubset
    ((hr.ev_lt (.const _) zero_lt_one).mono fun q => Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall q.le))).lle (.of_forall fun _ => le_max_left ..)

theorem cut_local {χ : X4 → ℝ} (c : Cut χ) : j1 (χ • w) ≲g[L2 μ] 1 := by
  have m : Ev (MeasurableSet (tsupport χ)) := .of_forall c.compact.measurableSet
  apply GBound.lofSupport m (.of_forall fun _ dx =>
    j1_vanish fun g => dx (tsupport_smul_subset_left χ w g))
  apply (h.jet_local c.compact).ldomOn _ (Mild.Pulse.ae_local c.compact)
  intro x hx
  obtain ⟨a,b⟩ := ev_and.mp hx
  exact Budget.base.of_bound (c.jet b (filter_all _ =>
    ((¡h.field).cd x ¡a).differentiableAt (by decide)))

theorem trace (cd : ContDiffAt ℝ 1 ρ p) (n : sp (grad ρ p) ≠ 0)
    (pos : Ev (0 < δ)) (hr : Near (𝓝 0) r) :
    (fun x => √(Trace.weight δ (ρ x)) • w x) ≲g[L2 ν] 1 := by
  obtain ⟨χ,c,e,i,C,d⟩ := Trace.level cd n
  have t : Ev (TestField 1 a b (χ • w)) := by
    filter_upwards [h.field] with _ g
    have j := c.test g
    exact ⟨fun x hx => (j.cd x hx).of_le (by decide),j.compact⟩
  apply (Trace.estimate h.interval.le t pos i C
    (.of_forall fun x hx => d x (tsupport_smul_subset_left χ w hx))
    (h.cut_local c)).lrestrict.ldomOn _ probe_ae
  intro x hx
  have q : Ev (χ x = 1) := (probe_near hr (ev_and.mp hx).2).tendsto.eventually e
  apply Budget.base.of_bound
  have eq : Ev ((χ • w) x = w x) :=
    q.mono fun q => by change χ x • w x = _; rw [q,one_smul]
  exact ⟨1,zero_lt_one,eq.mono fun e => by beta_reduce; rw [e,one_mul]⟩

end Prepared

namespace Box

def window (p : X4) (a b r : ℝ) (ρ : X4 → ℝ) : Core.Box := ⟨a,b,sp p,r,1,ρ⟩

def RatioPrinciple (I : Type) [Fintype I] (s : Scale) : Prop :=
  ∀ {p : X4} {Q : Hy (X4 → LC I ℝ)} {a b r : Hy ℝ} {ρ : X4 → ℝ}
    {w : Hy (X4 → I → ℝ)},
    let B : Hy Core.Box := window p a b r ρ
    let ν' : Hy (Measure X4) := volume.restrict B.D
    Parametrix s p Q → ParaTest.Small p a b r →
    Ev (B.Proper Q) → Ev (B.Test w) →
    wc Q w ≺₀g[s.poly,L2 ν'] 1 →
    w ≺₀g[s.poly,L2 ν'] 1

theorem halo (h : ParaTest.Small p a b r) {x : Hy X4}
    (hx : Ev (x ∈ (window p a b r ρ).K)) : Near (𝓝 p) x := by
  have t : Near (𝓝 (p 0)) (x 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h.start.tendsto h.stop.tendsto
      (hx.mono fun g => g.1.1) (hx.mono fun g => g.1.2)
  have y : Near (𝓝 (sp p)) (sp x) := near_nhds_iff.mpr (by
    have d : Ev (dist (sp x) (sp p) ≤ r) := hx.mono fun g => g.2
    have z : Ev (0 ≤ dist (sp x) (sp p)) := .of_forall dist_nonneg
    ugrow [d,z,h.radius])
  exact near_pi.mpr (fun i => Fin.cases t (near_pi.mp y) i)

end Box

def Boundary (I : Type) [Fintype I] (a : Mat 4 4) (p : X4) (ρ : X4 → ℝ) : Prop :=
  ContDiffAt ℝ 1 ρ p ∧ (ρ = (fun _ => -1) ∨ Box.Strict I a (grad ρ p))

namespace Prepared

open Giant

variable (h : Prepared s T P₀ P a b w) (hp : p ∈ slab T)
  (n : Near (𝓝 (p 0)) a) (hr : Near (𝓝 0) r)
  (d : Boundary I (principal P₀ p) p ρ)
  {Q : Hy (X4 → LC I ℝ)} (m : Model s p (principal P₀ p) Q)

include h hp n hr d m in
theorem exists_box [Gate.StressAPI] :
    ∃ R : Hy ℝ, ParaTest.Small p a b R ∧ Ev (r ≤ R/4) ∧
      Ev ((Box.window p a b R ρ).Proper Q) := by
  obtain ⟨η,pos,E⟩ := Box.proper_margin (I := I) (goodWave (h.full.limit.good p hp))
  let R : Hy ℝ := 4 * |r| + (b-a) / η
  have s : ParaTest.Small p a b R := by
    refine ⟨h.interval.lt,h.interval.lt.mono (fun l => by
      have := sub_pos.mpr l; unfold R; positivity),n,
      n.trans_dist (near_zero_iff.mpr (by
        have e : Ev (dist a b = |b-a|) := .of_forall (by intro; rw [dist_comm,Real.dist_eq])
        ugrow [e,h.short])),?_⟩
    unfold R
    ugrow [near_zero_iff.mp hr,h.short]
  have wide : Ev (r ≤ R/4 ∧ b-a ≤ η * R) := by
    filter_upwards [h.interval.lt] with _ l
    unfold R
    constructor
    · linarith [le_abs_self r, div_pos (sub_pos.mpr l) pos]
    · exact (div_le_iff₀' pos).mp (le_add_of_nonneg_left (by positivity))

  let B : Hy Core.Box := Box.window p a b R ρ
  have cd : Ev (∀ x ∈ B.K, ContDiffAt ℝ 1 ρ x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (Box.halo s hx).tendsto.eventually (d.1.eventually (by decide))
  have v : Ev B.Valid :=
    filter_all _ => ⟨¡s.lt,¡s.pos,.inl rfl,¡cd⟩
  refine ⟨R,s,(ev_and.mp wide).1,E B Q v (ev_and.mp wide).2 ?_⟩
  intro x hx
  have t := Box.halo s hx
  refine ⟨m.cd x t,m.symm x t,near_nhds_iff.mpr (by simpa only [dist_eq_norm] using m.near x t),?_⟩
  rcases d.2 with e|u
  · left
    change Ev (grad ρ x = 0)
    rw [e]
    exact .of_forall (by intro; funext i; simp [grad,pd])
  · right
    refine ⟨_,u,?_⟩
    change Near _ ((1:ℝ) • grad ρ x)
    simp only [one_smul]
    exact t.map_nhds (d.1.grad (k := 0) (by decide)).continuousAt

section

variable {R : Hy ℝ} (g : ParaTest.Small p a b R)
  (wide : Ev (r ≤ R/4))
  (proper : Ev ((Box.window p a b R ρ).Proper Q))

local notation "B" => Box.window p a b R ρ
local notation "meas" => volume.restrict (Box.D B)

include g in
theorem measure_le :
    Ev (meas ≤ (μ).restrict (Metric.closedBall p 1)) := by
  have k : Ev (∀ x ∈ (B).K, x ∈ Metric.closedBall p 1) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (Box.halo g hx).mem (Metric.closedBall_mem_nhds p zero_lt_one)
  filter_upwards [k] with _ k
  unfold bulkμ
  rw [Measure.restrict_restrict measurableSet_closedBall]
  apply Measure.restrict_mono _ le_rfl
  exact fun x hx => ⟨k x (Box.small hx),(Box.small hx).1⟩

include h in
theorem test : Ev ((B).Test w) := by
  filter_upwards [h.field,h.initial] with _ u d
  refine ⟨fun x hx => u.cd x hx.1,fun x _ t => ?_⟩
  have e : x 0 = a := by simpa [Box.window,Box.start] using t
  rw [← tx_sp x,e]
  exact congrFun d (sp x)

include proper in
theorem openD : Ev (MeasurableSet (B).D) := proper.mono fun d => d.toValid.open_D.measurableSet

include h g proper in
theorem box_negligible
    (e : ∀ x : Hy X4, Near (𝓝 p) x → Ev (x ∈ slab T ∩ {x | ρ x < 0}) →
      ‖P x - Q x‖ ≺[s.poly] 1) :
    wc Q w ≺₀g[s.poly,L2 meas] 1 := by
  have pg := (h.poly_local (isCompact_closedBall p 1)).lmeasure
    (measure_le (ρ := ρ) g)
  have q : wc (P - Q) w ≺₀g[s.poly,L2 meas] 1 := by
    apply GBound.trans (r := 1 * 1) _ (by ugrow [])
    apply pg.lscaleOn_left _ ((openD proper).mono fun m => ae_restrict_mem m)
    intro x hx
    have k := hx.mono fun d => Box.small d
    have l := h.interval.mem (k.mono fun d => d.1)
    have eq := e x (Box.halo g k) (filter_all _ => ⟨¡l,(¡hx).2⟩)
    change ‖LC.residL I ℝ (P x - Q x) (j2 w x)‖ ≺₀[s.poly] 1 * ‖j2 w x‖
    vgrow [eq]
  exact (((h.error_local (isCompact_closedBall p 1)).lmeasure
    (measure_le g)).lsub q).congr (.of_forall (by intro; funext; rw [sub_wc,sub_sub_cancel]))

include proper wide in
theorem core_ae :
    Ev (∀ᵐ x ∂ν, ρ x < 0 → x ∈ (B).D) := by
  filter_upwards [proper,wide] with _ h wide
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (bulk_interior a b)] with x hx ht e
  exact h.toValid.core ht ((dist_sp_le x p).trans_lt ((Metric.mem_ball.mp hx).trans_le wide)) e

end

def inside (ρ : X4 → ℝ) (P : X4 → LC I ℝ) (w : X4 → I → ℝ) : X4 → I → ℝ :=
  {x | ρ x < 0}.indicator (pot P w)

include h hp n hr d in
theorem inside_est [Gate.StressAPI] (ratio : Box.RatioPrinciple I s)
    (loc : Local s p (slab T ∩ {x | ρ x < 0}) (principal P₀ p) P) :
    inside ρ P w ≲g[L2 ν] 1 := by
  rcases loc with l|⟨Q,m,e⟩
  · apply (h.w_local hr).ldomOn _ probe_ae
    intro x hx
    obtain ⟨hx,d⟩ := ev_and.mp hx
    by_cases y : Ev (ρ x < 0)
    · have c := l x (probe_near hr d)
        (filter_all _ => ⟨¡(h.interval.mem hx),¡y⟩)
      have e : Ev (‖inside ρ P w x‖ = ‖pot P w x‖) :=
        y.mono fun y => congrArg _ (indicator_of_mem (show x ∈ {x | ρ x < 0} from y) _)
      ugrow [c,e,pot_est P w x]
    · have z : Ev (‖inside ρ P w x‖ = 0) :=
        (ev_not.mpr y).mono fun y => norm_eq_zero.mpr (indicator_of_notMem (show x ∉ {x | ρ x < 0} from y) _)
      ugrow [z]
  · obtain ⟨R,g,wide,pr⟩ := h.exists_box hp n hr d m

    let B : Hy Core.Box := Box.window p a b R ρ
    have small := ratio m.para g pr h.test (h.box_negligible g pr e)
    have tiny : pot P w ≺₀g[s.poly,L2 (volume.restrict B.D)] 1 := by
      apply small.ldomSet (openD pr)
      intro x dx
      ugrow [pot_est P w x,h.full.c (h.interval.mem (dx.mono fun d => (Box.small d).1))]
    have eq : Ev (B.D.indicator (pot P w) =ᵐ[ν] inside ρ P w) := by
      filter_upwards [core_ae wide pr] with _ ae
      filter_upwards [ae] with x hx
      have e : x ∈ B.D ↔ ρ x < 0 := ⟨fun d => d.2,hx⟩
      by_cases d : x ∈ B.D
      · simp [d,inside,e.mp d]
      · simp [d,inside,mt e.mpr d]
    exact (((tiny.little_mono s.poly.base_le).bound.lindicator
      (openD pr)).lrestrict.lrestrict.lcongr eq)

theorem strip_weight (pos : Ev (0 < δ)) {v : Hy ℝ} (d : Ev (v ∈ Icc 0 δ)) :
    δ⁻¹ ≲ (√(Trace.weight δ v))^2 := by
  unfold Trace.weight
  have z : Ev (0 ≤ v) := d.mono fun h => h.1
  have l : Ev (v ≤ δ) := d.mono fun h => h.2
  ugrow [pos,z,l]

variable [Gate.StressAPI]

include h hp n hr in
theorem at_probe (ratio : Box.RatioPrinciple I s) (hx : ‖sp p‖ ≤ 1/2) :
    pot P w ≲g[L2 ν] 1 := by
  rcases h.full.cover p hp hx with loc|⟨ρ,δ,t⟩
  · have e := h.inside_est hp n hr (ρ := fun _ => -1)
      ⟨contDiffAt_const,.inl rfl⟩ ratio (by simpa [principal] using loc)
    simpa [inside] using e
  · have d : Boundary I (principal P₀ p) p ρ := ⟨t.cd,
      .inr (.temporal (goodWave (h.full.limit.good p hp)) t.temporal)⟩
    have insideG := h.inside_est hp n hr d ratio t.inside
    have g := h.trace t.cd t.space t.pos hr
    apply ((insideG.lnorm.ladd (h.w_local hr).lnorm).ladd g.lnorm).ldomOn _ probe_ae
    intro x dx
    obtain ⟨u,v⟩ := ev_and.mp dx
    have near := probe_near hr v
    have hx := h.interval.mem u
    simp only [Real.norm_eq_abs,norm_smul]

    by_cases y : Ev (ρ x < 0)
    · have e : Ev (‖inside ρ P w x‖ = ‖pot P w x‖) :=
        y.mono fun y => by simp [inside,y]
      ugrow [e]
    by_cases o : Ev (δ < ρ x)
    · ugrow [pot_est P w x,t.outside x near (filter_all _ => ⟨¡hx,¡o⟩)]
    have k : Ev (ρ x ∈ Icc 0 δ) :=
      filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr y),le_of_not_gt ¡(ev_not.mpr o)⟩
    ugrow [strip_weight t.pos k,pot_est P w x,t.strip x near hx k]

include h hp hr in
theorem at_any (ratio : Box.RatioPrinciple I s) (hx : ‖sp p‖ ≤ 1/2) :
    pot P w ≲g[L2 ν] 1 := by
  by_cases n : Near (𝓝 (p 0)) a
  · exact h.at_probe hp n hr ratio hx
  apply (h.w_local hr).ldomOn _ probe_ae
  intro x dx
  obtain ⟨t,r⟩ := ev_and.mp dx
  exfalso
  apply n
  refine (near_pi.mp (probe_near hr r) 0).trans_dist (near_zero_iff.mpr ?_)
  have e : Ev (dist (x 0) a ∈ Icc 0 (b-a)) := t.mono fun t =>
    ⟨dist_nonneg,by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr t.1)]; gcongr; exact t.2⟩
  have d : Ev (0 ≤ dist (x 0) a) := e.mono fun g => g.1
  have l : Ev (dist (x 0) a ≤ b-a) := e.mono fun g => g.2
  ugrow [d,l,h.short]

include h hp in
theorem spill (ratio : Box.RatioPrinciple I s) (hx : ‖sp p‖ ≤ 1/2) :
    ∃ r : ℝ, 0 < r ∧ pot P w ≲g[L2 (probe a b p r)] 1 := by
  let G : Hy (ℕ → ℝ → Prop) := fun n r => L2 (probe a b p r) (pot P w) n
  have hr (r : Hy ℝ) (near : Near (𝓝 0) r) : ∃ n, Ev (G n r) := by
    obtain ⟨m,g,l⟩ := h.at_any hp near ratio hx
    obtain ⟨C,_,c⟩ := Budget.bound_base.mp l

    obtain ⟨n,hp⟩ := exists_nat_gt C
    refine ⟨n,?_⟩
    filter_upwards [g,c] with _ g c
    have q : |m| ≤ C := by simpa using c
    exact g.lmono (((le_abs_self _).trans q).trans hp.le)
  obtain ⟨n,S,hS,g⟩ := uniformize_near G
    (.of_forall fun _ _ _ l g => ball.lmono g (Nat.cast_le.mpr l)) hr
  obtain ⟨r,pos,mem⟩ := (frequently_gt_nhds 0).and_eventually hS |>.exists
  exact ⟨r,pos,n,g.mono (fun h => h _ mem),by ugrow []⟩

include h in
theorem potency (ratio : Box.RatioPrinciple I s) :
    pot P w ≲g[L2 (cyl a b)] 1 := by
  let c : V 3 := fun _ => -(1/2)
  let K := Icc c (c+1)
  apply GBound.lcylinder (c := c) _ h.pw isCompact_Icc
  apply GBound.lcompact (K := txProd (Icc 0 T) K)
    (isCompact_txProd isCompact_Icc isCompact_Icc) id
  · filter_upwards [bulk_ae a b,h.interval.sub] with _ ae sub
    exact ((ae_restrict_of_ae ae).and
      (ae_restrict_mem (measurableSet_Icc.preimage meas_sp))).mono fun _ d =>
        ⟨sub d.1,d.2⟩
  intro p hp
  have t : ‖sp p‖ ≤ 1/2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    fun i => abs_le.mpr ⟨hp.2.1 i,(hp.2.2 i).trans (by norm_num [c])⟩
  obtain ⟨r,pos,g⟩ := h.spill hp.1 ratio t
  exact ⟨_,Metric.ball_mem_nhds _ pos,.of_forall measurableSet_ball,
    g.lmeasure (.of_forall (Measure.restrict_mono subset_rfl Measure.restrict_le_self))⟩

end Prepared

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core
