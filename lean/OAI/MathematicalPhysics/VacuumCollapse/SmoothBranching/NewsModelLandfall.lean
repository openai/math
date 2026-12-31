module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelNewsSide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Graticule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNewsPlusAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchPositive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelMeterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelKelvinAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.LaunchModelScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryComplete
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Incoming realization with model asymptotics

Last part of the upgrade to Model AF and Fine AF, toward In1.2/Aa1.

* Convert the remainder estimate in `Stitched` to Wide at all orders,
  Model AF at all orders, and Fine in the case without angular model.
* Combine results in the news chamber to produce solutions realizing
  nearby news with model asymptotics. The blueprint is chosen according
  to mass and magnetic charges in a suitable frame; when these are the
  reference ones the angular model can be taken zero. Use sufficient
  conditions for this based on memory and power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
namespace NP.Alt

open Filter Set Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

lemma order_le (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ## Decay on the data end -/

open WideNorm

section
open Ultra.Extensions

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 3 → F} {s t : ℝ}

/-- Symbol decay of order s (for us s positive),
tested in annuli of large spatial radius. -/
def Falls (s : ℝ) (f : V 3 → F) : Prop :=
  ∀ (d : Hy ℝ) (x : Hy (V 3)) (x₀ : V 3), Far d x x₀ →
    AllJetAt .base (d ^ s) (f ∘ dil d⁻¹) x

lemma Falls.add (hf : Falls s f) (hg : Falls s g) : Falls s (f + g) :=
  fun d x y p => (hf d x y p).add (hg d x y p)

lemma Falls.congr (hf : Falls s f) (he : ∀ x, 3 < rad x → g x = f x) :
    Falls s g := by
  intro d x y p
  refine (hf d x y p).congr (p.germ fun z hz => ?_)
  have hr : Near (𝓝 0) (d * 3) := by
    simpa using (near_zero_iff.mpr p.tiny).mul (.const 3)
  filter_upwards [p.pos, hr.ev_lt (hz.near.map_nhds continuous_rad.continuousAt)
    (rad_pos_iff.mpr p.ne)] with _ hd h
  apply he
  rwa [dil, rad_smul, abs_of_pos (inv_pos.mpr hd), lt_inv_mul_iff₀ hd]

lemma Falls.mono (hf : Falls s f) (ht : t ≤ s) : Falls t f := by
  intro d x y p
  refine (hf d x y p).mono (Budget.bound_base.mpr (.of_abs_le ?_))
  filter_upwards [p.pos, (near_zero_iff.mpr p.tiny).ev_lt (.const 1) zero_lt_one] with _ hd hd'
  simp only [abs_of_pos (Real.rpow_pos_of_pos hd _)]
  exact Real.rpow_le_rpow_of_exponent_ge hd hd'.le ht

lemma falls_homog (cd : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x)
    (h : ∀ d : ℝ, 0 < d → ∀ x, f (d⁻¹ • x) = (d ^ s) • f x) :
    Falls s f := by
  intro d x y p
  have hc : AllJetAt .base (d ^ s) (fun _ => d ^ s) x :=
    AllJetAt.const (Budget.bound_base.mpr (by simpa using (abs_same (d ^ s)).1))
  refine ((hc.smul (JetShadow.of_std p.near (cd _ p.ne)).jet).congr ?_).mono
    (.of_ev_eq (.of_forall (mul_one _)))
  exact p.pos.mono fun hd => .of_forall (h _ hd)

/-- The end test gives a uniform standard estimate on all annuli,
including one bulk region. -/
lemma Falls.standard (hf : Falls s f) (hc : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ C > 0, ∀ (d : ℝ) (x : V 3), d ∈ Ioc 0 1 → rad x ≤ 2 → 1/2 ≤ d + rad x →
      jnorm j (f ∘ dil d⁻¹) x ≤ C * d ^ s := by
  have test (d : Hy ℝ) (x : Hy (V 3)) (h : Ev (d ∈ Ioc 0 1 ∧ rad x ≤ 2 ∧ 1/2 ≤ d + rad x)) :
      jnorm j (f ∘ dil d⁻¹) x ≲ d ^ s := by
    obtain ⟨a, ha, hd⟩ := isCompact_Icc.exists_near
      (x := d) (h.mono fun h => Ioc_subset_Icc_self h.1)
    obtain ⟨y, _, hx⟩ := (isCompact_rad_le 2).exists_near (x := x) (h.mono fun h => h.2.1)
    rcases ha.1.eq_or_lt with hz | hz
    · subst a
      have he := (Near.const (1/2)).le (hd.add (hx.map_nhds continuous_rad.continuousAt))
        (h.mono fun h => h.2.2)
      exact Budget.bound_base.mp (hf d x y ⟨h.mono fun h => h.1.1, near_zero_iff.mp hd,
        hx, rad_pos_iff.mp (by linarith only [he])⟩ j).bound
    have ho : d ^ s ≐ 1 :=
      (hd.map_nhds (continuousAt_id.rpow_const (.inl hz.ne'))).orderOne
        (Real.rpow_pos_of_pos hz _).ne'
    have hi := hd.inv hz.ne'
    have hi' : AllJetAt .base 1 (fun _ => d⁻¹) x :=
      .const (Budget.bound_base.mpr hi.boundOne_norm)
    have hz : AllJetAt .base 1 (dil d⁻¹) x :=
      (hi'.smul (JetShadow.of_std hx contDiffAt_id).jet).mono (.of_ev_eq (.of_forall (one_mul _)))
    have hj := hz.comp_left (JetShadow.of_std (hi.smul hx) hc.contDiffAt).jet
    exact (Budget.bound_base.mp (hj j).bound).trans ho.2
  obtain ⟨C, hC, h⟩ := uniformizeBound
    (fun p : ℝ × V 3 => p.1 ∈ Ioc 0 1 ∧ rad p.2 ≤ 2 ∧ 1/2 ≤ p.1 + rad p.2)
    (fun p => jnorm j (f ∘ dil p.1⁻¹) p.2) (fun p => p.1 ^ s)
    (fun p => test p.1 p.2)
  refine ⟨C, hC, fun d x hd hx hr => ?_⟩
  have hb : |jnorm j (f ∘ dil d⁻¹) x| ≤ C * |d ^ s| :=
    ev_const.mp h (d, x) ⟨hd, hx, hr⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos hd.1 _)] at hb
  exact (le_abs_self _).trans hb

lemma Falls.finite (hf : Falls s f) (hc : ContDiff ℝ ∞ f) (q : ℕ)
    (hs : q + (0.6 : ℝ) ≤ s) (j : ℕ) :
    wtSq j (1 + 2 * q) f < ⊤ := by
  obtain ⟨C, _, h⟩ := (hf.mono hs).standard hc j
  refine (Decay.wt_le (b := C) (fun n x hx => ?_)).trans_lt
    (ENNReal.mul_lt_top (const_finite _) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  have hp := inv_pos.mpr (scale_pos n)
  have hr : 1/2 ≤ (scale n)⁻¹ + rad x := by
    cases n with
    | zero => simp [scale]; linarith only [rad_nonneg x]
    | succ _ => exact (le_of_lt hx.1).trans (le_add_of_nonneg_left hp.le)
  specialize h (scale n)⁻¹ x ⟨hp, inv_le_one_of_one_le₀ (scale_one_le n)⟩
    (rad_lt hx).le hr
  rwa [inv_inv, Real.rpow_add hp, Real.rpow_natCast] at h

/-- Explicit power decay (the Fine convention). -/
def SymbolDecay (s : ℝ) (f : V 3 → F) : Prop :=
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (s + j) * ‖iteratedFDeriv ℝ j f x‖ ≤ C

lemma SymbolDecay.congr (hf : SymbolDecay s f) (he : ∀ x, 3 < rad x → g x = f x) :
    SymbolDecay s g := by
  intro j
  obtain ⟨C, R, h⟩ := hf j
  refine ⟨C, max 4 R, fun x hx => ?_⟩
  obtain ⟨hx', hx⟩ := max_le_iff.mp hx
  have hg : g =ᶠ[𝓝 x] f :=
    ((continuous_rad.tendsto x).eventually
      (lt_mem_nhds (show 3 < rad x by linarith))).mono fun y => he y
  rw [(hg.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h x hx

lemma scale_power (hc : ContDiff ℝ ∞ f) (s : ℝ) (j : ℕ)
    {d : ℝ} (hd : 0 < d) (x : V 3) :
    rad x ^ (s+j) * ‖iteratedFDeriv ℝ j (f ∘ dil d⁻¹) x‖ =
      (rad (d⁻¹ • x) ^ (s+j) * ‖iteratedFDeriv ℝ j f (d⁻¹ • x)‖) * d ^ s := by
  unfold Function.comp dil
  rw [iteratedFDeriv_comp_const_smul _ (hc.of_le (order_le _))]
  beta_reduce
  have hp := inv_pos.mpr hd
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hp.le _), rad_smul,
    abs_of_pos hp, Real.mul_rpow hp.le (rad_nonneg _), Real.rpow_add hp,
    Real.rpow_natCast, Real.inv_rpow hd.le s]
  field_simp

lemma Falls.power (hf : Falls s f) (hc : ContDiff ℝ ∞ f) : SymbolDecay s f := by
  intro j
  obtain ⟨C, _, h⟩ := hf.standard hc j
  refine ⟨C, 1, fun x hx => ?_⟩
  have hp : 0 < rad x := zero_lt_one.trans_le hx
  have hi := inv_pos.mpr hp
  have he : rad ((rad x)⁻¹ • x) = 1 := by
    rw [rad_smul, abs_of_pos hi, inv_mul_cancel₀ hp.ne']
  specialize h (rad x)⁻¹ ((rad x)⁻¹ • x) ⟨hi, inv_le_one_of_one_le₀ hx⟩
    (he.trans_le (by norm_num)) (by linarith only [he, hi])
  have hk := scale_power hc s j hi ((rad x)⁻¹ • x)
  rw [he, Real.one_rpow, one_mul, inv_smul_smul₀ hi.ne'] at hk
  exact le_of_mul_le_mul_right
    (hk.symm.trans_le (jnorm_le_iff.mp h j le_rfl)) (Real.rpow_pos_of_pos hi _)

lemma SymbolDecay.falls (hf : SymbolDecay s f) (hc : ContDiff ℝ ∞ f) : Falls s f := by
  intro d x y p
  have hb (j : ℕ) : ‖iteratedFDeriv ℝ j (f ∘ dil d⁻¹) x‖ ≲ d ^ s := by
    obtain ⟨C, R, h⟩ := hf j
    have hy := rad_pos_iff.mpr p.ne
    have hp := Real.rpow_pos_of_pos hy (s+j)
    obtain ⟨a, ha, hp'⟩ := exists_between hp
    have hr := p.near.map_nhds continuous_rad.continuousAt
    have hl : Ev (a < rad x ^ (s+j)) := (Near.const a).ev_lt
      (hr.map_nhds (continuousAt_id.rpow_const (.inl hy.ne'))) hp'
    have hz : Near (𝓝 0) (d * R) := by
      simpa using (near_zero_iff.mpr p.tiny).mul (.const R)
    refine Bound.of_at (C / a) ?_
    filter_upwards [hl, p.pos, hz.ev_lt hr hy] with _ hl hd hr
    have he : R < rad (d⁻¹ • x) := by
      rwa [rad_smul, abs_of_pos (inv_pos.mpr hd), lt_inv_mul_iff₀ hd]
    have hs := Real.rpow_pos_of_pos hd s
    rw [abs_norm, abs_of_pos hs, div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    refine (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)).trans ?_
    rw [scale_power hc s j hd]
    exact mul_le_mul_of_nonneg_right (h _ he.le) hs.le
  intro j
  refine JetAt.of_iter (.of_forall
    ((hc.of_le (order_le j)).contDiffAt.comp _ (cd_dil ..))) (fun i hi => ?_)
  obtain ⟨l, _, hl⟩ := (finite_Iic j).isCompact.exists_near (x := i) hi
  refine Budget.bound_base.mpr ((Bound.of_ev_eq ?_).trans (hb l))
  filter_upwards [hl.ev (show ∀ᶠ k in 𝓝 l, k = l by simp)] with _ hi
  rw [hi]

/-- Allow a singularity at zero. -/
lemma extend (hc : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x) :
    ∃ z, ContDiff ℝ ∞ z ∧ ∀ x, 3 < rad x → z x = f x := by
  refine ⟨fun x => Real.smoothTransition (rad x - 1) • f x, contDiff_iff_contDiffAt.mpr ?_,
    fun x hx => by beta_reduce; rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]⟩
  intro x
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have hr : rad x < 1 := by simp [hx]
    filter_upwards [(continuous_rad.tendsto x).eventually (gt_mem_nhds hr)] with y hy
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le), zero_smul]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_rad hx).sub contDiffAt_const)).smul (hc x hx)

lemma falls_iff (hc : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x) :
    Falls s f ↔ SymbolDecay s f := by
  obtain ⟨z, hz, he⟩ := extend hc
  have he' := fun x hx => (he x hx).symm
  exact ⟨fun h => ((h.congr he).power hz).congr he', fun h => ((h.congr he).falls hz).congr he'⟩

end

/-! ## Tail and Fine -/

section

variable {m : ℝ} {T : V 3 → Mat 3 3} {e : Data}

structure Matches (e : Data) (m : ℝ) (T : V 3 → Mat 3 3) : Prop where
  cd : ∀ x ≠ 0, ContDiffAt ℝ ∞ (e - Plane.data m T) x
  fall_h : Falls 1.6 (e - Plane.data m T).h
  fall_k : Falls 2.6 (e - Plane.data m T).k

lemma Matches.tail (h : Matches e m T) (j : ℕ) : Plane.Tail e j m T := by
  obtain ⟨z, hc, heq⟩ := extend h.cd
  have hh : Falls 1.6 (fun x => (z x).1) :=
    h.fall_h.congr (fun x hx => congrArg Prod.fst (heq x hx))
  have hk : Falls 2.6 (fun x => (z x).2) :=
    h.fall_k.congr (fun x hx => congrArg Prod.snd (heq x hx))
  refine ⟨z, 4, hc.fst.of_le (order_le _), hc.snd.of_le (order_le _),
    hh.finite hc.fst 1 (by norm_num) j, hk.finite hc.snd 2 (by norm_num) _, fun x hx => ?_⟩
  rw [heq x (by linarith), Pi.sub_apply, add_sub_cancel]

lemma plain_model (m : ℝ) (x : V 3) :
    Plane.data m 0 x = ((1 + 2 * m / rad x) • 1, 0) := by
  let T : V 3 → Mat 3 3 := 0
  have hr : Plane.ramp T = 0 := by funext z; simp [Plane.ramp, T]
  have hl : Plane.L T = 0 := by
    have hr' : pd 0 (Plane.ramp T) = 0 := by rw [hr]; exact funext fun _ => pd_zero
    rw [Plane.L, hr']
    exact funext fun _ => pd_zero
  change Plane.data m T x = _
  simp [Plane.data, hl, pd_zero]

lemma matches_fine (hc : ContDiff ℝ ∞ e) :
    Matches e m 0 ↔ e.Fine m := by
  let z := e - Plane.data m 0
  have hp : z.h = fun x => e.h x - (1 + 2 * m / rad x) • 1 := by
    funext x
    simp [z, Data.h, plain_model]
  have hq : z.k = e.k := by
    funext x
    simp [z, Data.k, plain_model]
  have hz (x) (hx : x ≠ 0) : ContDiffAt ℝ ∞ z x := by
    refine hc.contDiffAt.sub ?_
    rw [funext (plain_model m)]
    exact ((contDiffAt_const.add (contDiffAt_const.div (contDiffAt_rad hx)
      (rad_pos_iff.mpr hx).ne')).smul contDiffAt_const).prodMk contDiffAt_const
  have p := falls_iff (s := 1.6) (f := z.h) (fun x hx => (hz x hx).fst)
  have q := falls_iff (s := 2.6) (f := z.k) (fun x hx => (hz x hx).snd)
  unfold Data.Fine
  rw [← hp, ← hq]
  constructor
  · intro h f j
    obtain ⟨a, A, ha⟩ := p.mp h.fall_h j
    obtain ⟨b, B, hb⟩ := q.mp h.fall_k j
    refine ⟨max a b, max A B, fun x hx => ?_⟩
    obtain ⟨hA, hB⟩ := max_le_iff.mp hx
    exact ⟨(ha x hA).trans (le_max_left ..), (hb x hB).trans (le_max_right ..)⟩
  · intro h
    refine ⟨hz, p.mpr (fun j => ?_), q.mpr (fun j => ?_)⟩
    · obtain ⟨a, A, ha⟩ := h j
      exact ⟨a, A, fun x hx => (ha x hx).1⟩
    · obtain ⟨b, B, hb⟩ := h j
      exact ⟨b, B, fun x hx => (hb x hx).2⟩

end

/-- Fine indeed gives the Tail condition with zero angular tensor, at every order. -/
public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.Fine.tail {e : Data} {m : ℝ} (h : e.Fine m)
    (hc : ContDiff ℝ ∞ e) (j : ℕ) : Plane.Tail e j m 0 :=
  ((matches_fine hc).mpr h).tail j

/-! ## Stitched ⇒ Wide + Model AF -/

namespace Stitched
open SmoothBranching.Extensions

variable {o : Rose} {c : Charge} {b : Blueprint} {e : Data} {x : V 3}

lemma model_cd (hb : b.Valid o c) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (Plane.data b.m b.T) x := by
  have hr := rad_pos_iff.mpr hx
  have hc : ContDiffAt ℝ ∞ (fun z : V 4 => rad (sp z)) (tx 0 x) :=
    (contDiffAt_rad (by simpa)).comp _ contDiffAt_id.sp
  have hh : ContDiffAt ℝ ∞ (fun z => Plane.pad (Plane.L b.T z)) (tx 0 x) := by
    have he : (fun z => Plane.pad (Plane.L b.T z)) =
        fun z => b.H z - (2 * b.m / rad (sp z)) • 1 :=
      funext fun z => (add_sub_cancel_left _ _).symm
    rw [he]
    exact (hb.rest.cd _ (by simpa)).sub
      ((contDiffAt_const.div hc (by simpa using hr.ne')).smul contDiffAt_const)
  have hl : ContDiffAt ℝ ∞ (Plane.L b.T) (tx 0 x) :=
    contDiffAt_matrix.mpr fun i j => hh.matrix_elem i.succ j.succ
  have ht : ContDiffAt ℝ ∞ (tx 0) x := contDiffAt_const.tx contDiffAt_id
  exact (((contDiffAt_const.add (contDiffAt_const.div (contDiffAt_rad hx) hr.ne')).smul
    contDiffAt_const).add (hl.comp x ht)).prodMk
      ((contDiffAt_const (c := (2⁻¹ : ℝ))).smul ((hl.pd 0 (by simp)).comp x ht))

lemma remainder (h : Stitched b e) :
    Falls 1.6 (e - Plane.data b.m b.T).h ∧ Falls 2.6 (e - Plane.data b.m b.T).k := by
  have hz {d : Hy ℝ} {x : Hy (V 3)} {y} (p : Far d x y) : rad x ≐ 1 :=
    (p.near.map_nhds continuous_rad.continuousAt).orderOne (rad_pos_iff.mpr p.ne).ne'
  exact ⟨fun d x _ p => (h d x p.pos p.tiny (hz p)).1,
         fun d x _ p => (h d x p.pos p.tiny (hz p)).2⟩

lemma matches_model (h : Stitched b e) (hb : b.Valid o c) (he : e.SmoothVac) :
    Matches e b.m b.T :=
  ⟨fun _ hx => he.cd.contDiffAt.sub (model_cd hb hx), h.remainder.1, h.remainder.2⟩

lemma leading (hb : b.Valid o c) :
    let f := Plane.data b.m b.T - Data.euclidean
    Falls 1 f.h ∧ Falls 2 f.k := by
  intro f
  have hc (x) (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x :=
    (model_cd hb hx).sub contDiffAt_const
  have tx' (r : ℝ) (x : V 3) : tx 0 (r • x) = r • tx 0 x := by
    simpa using tx_smul 0 x r
  have hf (x) : (f x).1 = (2 * b.m / rad x) • 1 + Plane.L b.T (tx 0 x) := by
    change (1 + 2 * b.m / rad x) • 1 + _ - (1 : Mat 3 3) = _
    rw [add_smul, one_smul, add_assoc, add_sub_cancel_left]
  have hk (x) : (f x).2 = (2⁻¹ : ℝ) • pd 0 (Plane.L b.T) (tx 0 x) := sub_zero _
  constructor
  · apply falls_homog (fun x hx => (hc x hx).fst)
    intro d hd x
    rw [hf, hf, tx', Plane.L_smul _ (inv_pos.mpr hd), inv_inv, Real.rpow_one,
      smul_add, smul_smul, rad_smul, abs_of_pos (inv_pos.mpr hd)]
    congr 2
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
    ring
  · apply falls_homog (fun x hx => (hc x hx).snd)
    intro d hd x
    rw [hk, hk, tx', Plane.pd_L_smul _ (inv_pos.mpr hd), inv_inv, Real.rpow_two, pow_two, smul_comm]

lemma wide (h : Stitched b e) (hb : b.Valid o c) (he : e.SmoothVac)
    (j : ℕ) : Wide j e := by
  have hc : ContDiff ℝ ∞ (e - Data.euclidean) := he.cd.sub contDiff_const
  obtain ⟨gh, gk⟩ := h.remainder
  obtain ⟨fh, fk⟩ := leading hb
  have hh : Falls 1 (e - Data.euclidean).h := by
    rw [← sub_add_sub_cancel e (Plane.data b.m b.T)]
    exact (gh.mono (by norm_num)).add fh
  have hk : Falls 2 (e - Data.euclidean).k := by
    rw [← sub_add_sub_cancel e (Plane.data b.m b.T)]
    exact (gk.mono (by norm_num)).add fk
  exact ⟨he, ENNReal.add_lt_top.mpr
    ⟨hh.finite hc.fst 0 (by norm_num) j, hk.finite hc.snd 1 (by norm_num) _⟩⟩

end Stitched

/-! ## Home port -/

open News

@[expose] public def target (k : Reference) (n : V 3) := 1/2 * (bill k.f).C n

public structure Port (r : Rig) (k : Reference) (o : Rose) (m : ℝ) : Prop where
  latitude : Latitude r k o
  center : Power.Center k.f
  mass : 0 < m
  charge : (bill k.f).Static o m

@[expose] public def Lands (u : Set Data) (m : ℝ) (k : Reference) (f : News) : Prop :=
  ∃ e ∈ u, (∀ l, Wide l e) ∧
    (∃ m > 0, ∃ B, Plane.TT ∞ B ∧ ∀ j, Plane.Tail e j m B) ∧
    (∀ δ, Power.Match k.f (target k) δ f → e.Fine m ∧ e.HasADM (tx m 0)) ∧
    ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
      g.MG M σ → g.data σ = e → g.Retarded M f

namespace Port

variable {r : Rig} {k : Reference} {o : Rose} {m : ℝ}

lemma decay (h : Port r k o m) : G.HasDecay k.f :=
  .of_four h.center.smooth h.center.decay

variable [MeterAPI]

public lemma positive (h : Port r k o m) (n : V 3) (hn : n ∈ sky) :
    ContDiffAt ℝ ∞ (target k) n ∧ 0 < target k n := by
  refine ⟨contDiffAt_const.mul ((MeterAPI.tint h.decay).valid.cd n hn), ?_⟩
  have hr : 0 < rad (sp (o.U n)) := by
    apply rad_pos_iff.mpr
    intro he
    have he' : rad (dir (sp (o.U n))) = 1 := h.latitude.rose.angle.1 hn
    simp [he] at he'
  have hm := h.mass
  rw [target, (h.charge n hn).1]
  positivity

lemma close (h : Port r k o m) {f : Hy News} (hf : Almost k.f f)
    (n : Hy (V 3)) (hn : Ev (n ∈ sky)) :
    (bill f).C n - 2 * m / rad (sp (o.U n)) ^ 3 ≺ 1 :=
  (Bound.of_ev_eq (hn.mono fun hn => by rw [(h.charge _ hn).1])).trans_strict
    (MeterAPI.close h.decay hf hn)

/-- Evolutions land with model asymptotics; if the target is hit
we get Fine as well. -/
lemma lands [PersistAPI] [BlueprintAPI] [MarkAPI] [PositiveAPI]
    (h : Port r k o m) {j : ℕ} {u : Set Data} {f : Hy News}
    (hu : WideOpen j u) (hd : r.data ∈ u) (hf : Almost k.f f) :
    Ev (Lands u m k f) := by
  have hl := h.latitude
  obtain ⟨A, ε, I, ha, sealA⟩ := PersistAPI.solve hl.rig hl.ref hf
  have ht : Ev (Tint f (bill f)) := hf.schwartz.mono fun hf =>
    MeterAPI.tint (.of_schwartz hf)
  have hv : Ev ((bill f).Valid) := ht.mono fun ht => ht.valid
  obtain ⟨b, hB, hb⟩ := BlueprintAPI.place hl.rose h.mass hv (h.close hf)
  have hv' : Ev (b.Valid o (bill f)) := hb.mono fun hb => hb.2.1
  have result := MarkAPI.recover hl ht ha sealA hv' hB hu hd
  filter_upwards [result, ht, hb] with _ result ht hb
  obtain ⟨pos, hb⟩ := hb
  obtain ⟨e, he, hs, hr⟩ := result
  have hev := (hu.wide e he).toSmoothVac
  have hmch := hs.matches_model hb.1 hev
  refine ⟨e, he, hs.wide hb.1 hev, ⟨_, pos, _, hb.1.tt, hmch.tail⟩, fun δ hδ => ?_, hr⟩
  obtain ⟨hz, hm⟩ := hb.2 (MeterAPI.match_bill h.decay ht.decay hδ h.charge)
  rw [hz, hm] at hmch
  have hf := (matches_fine hev.cd).mp hmch
  exact ⟨hf, PositiveAPI.fine hev hf⟩

/-- Finite order and positive radius for landing. -/
public lemma extract [PersistAPI] [BlueprintAPI] [MarkAPI] [PositiveAPI]
    (h : Port r k o m) {j : ℕ} {u : Set Data} (hu : WideOpen j u) (hd : r.data ∈ u) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧ ∀ f, Schwartz f → Control n 3.9 (f - k.f) δ → Lands u m k f := by
  let n : Hy ℕ := UIdx.index
  let δ : Hy ℝ := 1 / ((n : ℕ) + 1 : ℝ)
  have nt : Near (atTop : Filter ℕ) n := near_atTop.mpr ev_index
  have hp : Ev (0 < δ) :=
    .of_forall (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  have tiny : δ ≺ 1 := near_zero_iff.mp (tendsto_one_div_add_atTop_nhds_zero_nat.comp nt)
  have run : Ev (∀ f, Schwartz f → Control n 3.9 (f - k.f) δ → Lands u m k f) := by
    refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ev_imp.mpr fun hc =>
      h.lands hu hd ⟨hf, δ, hp, tiny, fun l => ?_⟩
    filter_upwards [hc, ev_index l] with _ hc hl using hc.lower hl le_rfl
  apply ev_const.mp
  filter_upwards [hp, run] with _ hp run using ⟨_, _, hp, run⟩

end Port

/-! ## Extraction -/

lemma mass_unique {d : Data} {m r m' r' : ℝ}
    (p : 0 ≤ m) (p' : 0 ≤ m') (h : d.StaticEnd m r) (h' : d.StaticEnd m' r') : m = m' := by
  obtain ⟨R, hp, hr, hr'⟩ : ∃ R, 0 < R ∧ r ≤ R ∧ r' ≤ R :=
    ⟨max 1 (max r r'), zero_lt_one.trans_le (le_max_left ..),
      (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..)⟩
  let x : V 3 := R • Pi.single 0 1
  have eq : rad x = R := by
    dsimp only [x]; rw [rad_smul, Leg.Tiny.norm_e, abs_of_pos hp, mul_one]
  have a := (h x (eq.symm ▸ hr)).symm.trans (h' x (eq.symm ▸ hr'))
  have b := congrArg (fun z => z.1 0 0) a
  simp only [Data.schwarzschild, eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at b
  rwa [pow_left_inj₀ (by positivity) (by positivity) (by decide), add_right_inj,
    div_left_inj' (by positivity)] at b

variable [Static.API] [CurvatureAPI] [SecondAPI]
  [Cartan.GeometryAPI] [Cartan.GaugeAPI] [G.GAPI] [Cartan.YMAPI] [Static.AspectTheory]
  [MeterAPI] [G.IntegralAPI] [CottonAPI]

public lemma port {l : Leg} (hm : 0 < l.m) (t : l.Collar) :
    ∃ k o, Port t.rig k o l.m := by
  obtain ⟨k, o, h, hs, hc⟩ := Graticule.reference hm t
  refine ⟨k, o, h, ⟨h.ref.smooth, hs, h.ref.control⟩, hm, ?_⟩
  have ht := MeterAPI.tint (.of_four h.ref.smooth h.ref.control)
  obtain ⟨D, hd, hD⟩ := CottonAPI.etched h ht (h.rig.seal h.ref)
  exact hc D _ hd hD

public theorem makeNewsPlusAPI [LegAPI] [SurfaceAPI]
    [PersistAPI] [BlueprintAPI] [MarkAPI] [PositiveAPI] [Launch.StrongLift] :
    NewsPlusAPI where
  realize {j u d m R} hu hq hd hm he := by
    refine ⟨PositiveAPI.rest (j := 100) le_rfl
      (Launch.StrongLift.of_static (hu.wide d hd).toSmoothVac hm he _), ?_⟩
    obtain ⟨l, hl, rfl⟩ := LegAPI.leg hq
    have := mass_unique hm.le hl.mass he hl.static_end
    subst m
    obtain ⟨t⟩ := hl.collar
    obtain ⟨k, o, h⟩ := port hm t
    rw [← t.data] at hd
    obtain ⟨i, δ, hδ, run⟩ := h.extract hu hd
    have hs := h.center.smooth
    have ho := ball_open hs i δ
    obtain ⟨ρ, hρ, hlt⟩ := exists_between hδ
    refine ⟨i, _, k.f, target k, ball_nonempty hs h.center.decay i hδ, ho, ho.dense, h.center,
      h.positive, ⟨ρ, hρ, fun _ hf hc => ⟨hf, _, hlt, hc⟩⟩, ?_⟩
    rintro f ⟨hf, _, ht, hc⟩
    obtain ⟨e, he, wide, ⟨μ, _, model⟩, ret⟩ := run f hf (hc.mono ht.le)
    exact ⟨e, he, wide, ⟨μ, model⟩, ret⟩

end NP.Alt
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.makeNewsPlusAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
