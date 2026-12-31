module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Blaze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEMode
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Normalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
import Mathlib.Analysis.Calculus.LHopital
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic

/-!
# Generators of the null boundary; corner shortcut
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar

set_option autoImplicit false

noncomputable section

section
open Set Filter Topology Lor BlackHoleFormation
open scoped Matrix Matrix.Norms.Elementwise

variable {M : Mfd 4} {c : Collar M} {x y z : M}

/-- A collar with ambient C¹ metric. -/
public structure Clear (c : Collar M) : Prop extends c.Good where
  reg : ∃ U, c.D ⊆ U ∧ c.h.Regular 1 U

namespace Clear

-- Optional scaling used to adapt to the Bondi normalization.

structure Clock (c : Collar M) where
  rate : M → ℝ
  pos : ∀ x, 0 < rate x
  cd : ∀ x ∈ c.face, CdAt M line 1 rate x

variable (h : c.Clear) (d : Clock c)

def vec (d : Clock c) (x : M) : V 4 := d.rate x • c.normal x
def diff (d : Clock c) (f : M → ℝ) (x : M) : ℝ := (jac M line f x *ᵥ vec d x) 0

include h

lemma vec_causal (hx : x ∈ c.face) : c.h.causal x (vec d x) :=
  Cone.causal.smul (h.future _ hx).1 (d.pos x).le

/-!
## Velocity test

Paths in the boundary need not come with good parametrizations.
Working with only the scalar definition of causality: a positive
normal derivative suffices to make a local scalar test monotone along
such a path. In fact a scalar test increasing along the normal can be made temporal
by adding enough negative height (unchanged on the face). So with
a temporal coordinate τ as parameter, we can squeeze slopes and deduce
classical differentiability with velocity n/dτ(n), n the normal
(up to scale).
-/

variable {f : M → ℝ}

lemma boost (hx : x ∈ c.face) (hf : CdAt M line 1 f x) (pos : 0 < diff d f x) :
    ∃ a : ℝ, c.h.TemporalAt (fun y => f y - a • c.Ω y) x := by
  have g := h.continuous.good _ hx.1
  let n := c.normal x
  let v := c.h.optRay f x
  obtain ⟨hn, hn0, hn'⟩ := h.future _ hx
  change bil (c.h.cone x).g n n = 0 at hn0
  change (c.h.cone x).causal n at hn
  rw [diff, optRay_eq g, vec, bil_smul_right, neg_pos] at pos
  have neg : bil (c.h.mat x) v n < 0 :=
    neg_of_mul_neg_right pos (d.pos x).le
  obtain ⟨a, ha⟩ := exists_gt (bil (c.h.mat x) v v / -(2 * bil (c.h.mat x) v n))
  have k : c.h.time x (v + a • n) := by
    apply (g.time_iff_of_causal hn hn').mpr
    constructor
    · rw [bil_add_self g.isSymm, bil_smul_left, bil_smul_right, bil_smul_right, hn0, mul_zero,
        mul_zero, add_zero, mul_left_comm, ← lt_neg_iff_add_neg, ← mul_neg]
      exact (div_lt_iff₀ (neg_pos.mpr (mul_neg_of_pos_of_neg zero_lt_two neg))).mp ha
    · rw [bil_add_right, bil_smul_right, hn0, mul_zero, add_zero, g.bil_comm]
      exact neg
  have hc := h.cd _ hx.1
  refine ⟨a, hf.sub (cdAt_const.smul (hc.of_le (by decide))), ?_⟩
  apply g.temporal_iff.mpr
  rw [((hf.hasJacAt le_rfl).sub ((hc.hasJacAt (by decide)).const_smul a)).jac]
  change (c.h.cone x).time (-(_ *ᵥ (_ - a • _)))
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, neg_sub', sub_neg_eq_add]
  exact k

section Test

variable [PathTheory] {I : Set ℝ} {p : ℝ → M} {τ : M → ℝ} {t : ℝ}
  (hp : c.h.CausalOn p I) (m : MapsTo p I c.face)
  (conn : I.OrdConnected) (ht : t ∈ I)
  (time : c.h.TemporalAt τ (p t)) (eq : ∀ s ∈ I, τ (p s) = s)
include hp m conn ht time eq

omit [PathTheory] hp m conn ht time eq in
lemma diff_pos (hx : x ∈ c.face) (hf : c.h.TemporalAt f x) : 0 < diff d f x :=
  hf.pos _ (h.vec_causal d hx) (smul_ne_zero (d.pos x).ne' (h.future _ hx).2.2)

lemma slope_lower (hf : CdAt M line 1 f (p t))
    {u : ℝ} (hu : u < diff d f (p t) / diff d τ (p t)) :
    ∀ᶠ s in 𝓝[I \ {t}] t, u < slope (f ∘ p) t s := by
  obtain ⟨v, hv, vb⟩ := exists_between hu
  let g x := f x - v • τ x
  have cd : CdAt M line 1 g (p t) := hf.sub (cdAt_const.smul time.cdAt)
  have pos : 0 < diff d g (p t) := by
    rw [diff, ((hf.hasJacAt le_rfl).sub ((time.cdAt.hasJacAt le_rfl).const_smul v)).jac,
      Matrix.sub_mulVec, Matrix.smul_mulVec]
    exact sub_pos.mpr ((lt_div_iff₀ (h.diff_pos d (m ht) time)).mp vb)
  obtain ⟨_, k⟩ := h.boost d (m ht) cd pos
  have near := ((hp.continuousOn _ ht).tendsto_nhdsWithin m).eventually
    (k.eventually (h.continuous.mono sdiff_subset) (m ht))
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, sub⟩ := ((nhds_basis_Ioo t).inf_principal I).mem_iff.mp near
  have mon : MonotoneOn (g ∘ p) (Ioo a b ∩ I) := by
    intro r hr s hs le
    have k := hp.test_le _ le (conn.out hr.2 hs.2) (fun _ hi =>
      (sub ((ordConnected_Ioo.inter conn).out hr hs hi)).wTimeAt)
    rw [h.zero (m hr.2), h.zero (m hs.2), smul_zero, sub_zero, sub_zero] at k
    exact k
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb)]
    with s hs ab
  have k := mon.slope_nonneg ⟨⟨ha, hb⟩, ht⟩ ⟨ab, hs.1⟩
  dsimp [g] at k
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, eq s hs.1, eq t ht,
    sub_sub_sub_comm, ← mul_sub, sub_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hs.2),
    sub_nonneg] at k
  rw [slope_def_field]
  exact hv.trans_le k

lemma derivative (hf : CdAt M line 1 f (p t)) :
    HasDerivWithinAt (f ∘ p) (diff d f (p t) / diff d τ (p t)) I t := by
  refine hasDerivWithinAt_iff_tendsto_slope.mpr (tendsto_order.2
    ⟨fun _ => h.slope_lower d hp m conn ht time eq hf, fun u hu => ?_⟩)
  have bu : -u < diff d (fun x => -f x) (p t) / diff d τ (p t) := by
    rw [diff, (hf.hasJacAt le_rfl).neg.jac, Matrix.neg_mulVec, Pi.neg_apply, neg_div]
    exact neg_lt_neg hu
  filter_upwards [h.slope_lower d hp m conn ht time eq hf.neg bu] with s hs
  exact neg_lt_neg_iff.mp (by rwa [← slope_neg])

lemma velocity :
    HasVelWithinAt M p ((diff d τ (p t))⁻¹ • vec d (p t)) I t := by
  refine hasVelWithinAt_iff_chart.mpr ⟨hp.continuousOn _ ht, hasDerivWithinAt_pi.mpr fun i => ?_⟩
  let e := M.chart (p t)
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have ce := (M.isChart _).cdAt (M.mem (p t))
  have cp : CdAt (flat 4) line 1 π (e (p t)) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr π.contDiff.contDiffAt
  have k := h.derivative d hp m conn ht time eq (cp.comp _ ce)
  rw [diff, jac_comp _ cp ce, jac_chart, Matrix.mul_one, jac_mulVec, π.fderiv, div_eq_inv_mul] at k
  exact k

end Test

/-!
## Normal trajectories

Now reparametrize exactly by a normal field, so integral curves of
a single local flow suffice for noncrossing.
-/

lemma reg₂ : Reg M 2 := h.atlas.of_le (by decide)

lemma cdVec (hx : x ∈ c.face) :
    CdAt M (M.TM h.reg₂) 1 (fun y => ⟨y, vec d y⟩) x := by
  obtain ⟨_, sub, g⟩ := h.reg
  refine ((d.cd _ hx).tangentSMul
    ((g.optRay_cd (sub hx.1) (h.cd _ hx.1)).tangentNeg)).congr_of_eventuallyEq ?_
  refine .of_forall fun y => Tangent.ext rfl (congrArg (d.rate y • ·) (neg_neg _).symm)

lemma cont (hx : x ∈ c.face) (hf : CdAt M line 1 f x) : ContinuousAt (diff d f) x := by
  let p : M → Tangent M := fun y => ⟨y, vec d y⟩
  let q := tangentMap M line f ∘ p
  have cp : ContinuousAt p x := (h.cdVec d hx).continuousAt
  have cq : ContinuousAt q x := (continuousAt_tangentMap (p := p x) hf).comp cp
  have eq : Tangent.coord line (line.chart (q x).base) = Tangent.vec :=
    funext fun w => Tangent.coord_self w
  have k := ((Tangent.tendsto_iff _ (line.mem _)).mp cq).2
  rw [eq] at k
  exact tendsto_pi_nhds.mp k 0

def Clock.system (d : Clock c) : Evolution M :=
  let n := vec d ∘ Prod.snd
  mode M {p | ModeAt M n p} n

omit h in
lemma Clock.good (d : Clock c) : d.system.Good :=
  mode_good (isOpen_iff_mem_nhds.mpr fun _ hx => ModeAt.eventually hx) (fun _ hx => hx)

lemma domain (hx : x ∈ c.face) (t : ℝ) : (t, x) ∈ d.system.domain := by
  let e := M.chart x
  refine ⟨e, M.isChart x, M.mem x, .of_contDiffAt ?_⟩
  let q := Tangent.coord M e ∘ (fun y => ⟨y, vec d y⟩)
  have cq : CdAt M (flat 4) 1 q (e.symm (e x)) := by
    rw [e.left_inv (M.mem x)]
    exact (h.cdVec d hx).tangentCoord (M.mem x)
  have ce := (M.isChart x).symm_cdAt (e.map_source (M.mem x))
  exact (cdAt_flat_iff.mp (cq.comp _ ce)).comp (t, e x) contDiffAt_snd

omit h in
lemma change_time {a b : ℝ} (le : a ≤ b)
    {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) (pos : ∀ x ∈ Icc a b, 0 < f x)
    (t : ℝ) :
    ∃ s ≤ t, ∃ g : ℝ → ℝ, MapsTo g (Icc s t) (Icc a b) ∧ g s = a ∧ g t = b ∧
      ∀ u ∈ Icc s t, HasDerivAt g (f (g u)) u := by
  let v x := (f (projIcc a b le x))⁻¹
  have cv : Continuous v :=
    (cf.inv₀ (fun x hx => (pos x hx).ne')).domRestrict.comp continuous_projIcc
  let F y := t + ∫ x in b..y, v x
  have d (y) : HasDerivAt F (v y) y :=
    (intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable ..)
      (cv.stronglyMeasurableAtFilter ..) cv.continuousAt).const_add t
  have mon : StrictMono F := strictMono_of_deriv_pos fun y =>
    (d y).deriv.symm ▸ inv_pos.mpr (pos _ (projIcc a b le y).property)
  let g := Function.invFun F
  have inv : Function.LeftInverse g F := Function.leftInverse_invFun mon.injective
  have iv {a b u} (le : a ≤ b) (hu : u ∈ Icc (F a) (F b)) :
      g u ∈ Icc a b ∧ F (g u) = u := by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc le
      (fun _ _ => (d _).continuousAt.continuousWithinAt) hu
    rw [inv]; exact ⟨hy, rfl⟩
  rw [← show F b = t by simp [F]]
  refine ⟨_, mon.monotone le, g, fun _ hu => (iv le hu).1, inv _, inv _, ?_⟩
  intro u hu
  obtain ⟨m, r⟩ := iv le hu
  have near {S} (hS : S ∈ 𝓝 (g u)) : ∀ᶠ y in 𝓝 u, g y ∈ S ∧ F (g y) = y := by
    obtain ⟨a, b, _, nh, sub⟩ := exists_Icc_mem_subset_of_mem_nhds hS
    obtain ⟨ha, hb⟩ : g u ∈ Ioo a b := by rwa [← interior_Icc, mem_interior_iff_mem_nhds]
    filter_upwards [Icc_mem_nhds ((mon ha).trans_eq r) (r ▸ mon hb)] with y hy
    exact (iv (ha.trans hb).le hy).imp_left (fun z => sub z)
  rw [← inv_inv (f _)]
  exact HasDerivAt.of_local_left_inverse (fun _ hs => (near hs).mono fun _ => And.left)
    (by simpa [v, projIcc_of_mem le m] using d (g u)) (inv_ne_zero (pos _ m).ne')
    ((near univ_mem).mono fun _ => And.right)

/-- There is a trajectory connecting x to y in the face. We
allow any prescribed final time to make chaining literal. -/
def Connects (d : Clock c) (x y : M) : Prop :=
  ∀ t : ℝ, ∃ s ≤ t, d.system.flow t y s = x ∧
    ∀ u ∈ Icc s t, d.system.Lives t y u ∧ d.system.flow t y u ∈ c.face

omit h in
lemma Connects.trans (xy : Connects d x y) (yz : Connects d y z) :
    Connects d x z := by
  intro t
  obtain ⟨u, ut, rfl, last⟩ := yz t
  obtain ⟨s, su, rfl, first⟩ := xy u
  have l := (last _ (left_mem_Icc.mpr ut)).1
  refine ⟨s, su.trans ut, (d.good.flow_flow l
    (d.good.lives_trans l (first _ (left_mem_Icc.mpr su)).1)).symm, ?_⟩
  intro v hv
  rcases le_total u v with le | le
  · exact last v ⟨le, hv.2⟩
  obtain ⟨lv, m⟩ := first v ⟨hv.1, le⟩
  have n := d.good.lives_trans l lv
  exact ⟨n, d.good.flow_flow l n ▸ m⟩

variable [PathTheory]

/-- Reparametrize a trajectory already using temporal coordinate τ
to give a unit-speed (for our clock) integral curve. -/
lemma retime {p : ℝ → M} {τ : M → ℝ} {a b : ℝ} (le : a ≤ b)
    (hp : c.h.CausalOn p (Icc a b)) (m : MapsTo p (Icc a b) c.face)
    (time : ∀ u ∈ Icc a b, c.h.TemporalAt τ (p u))
    (eq : ∀ u ∈ Icc a b, τ (p u) = u) :
    Connects d (p a) (p b) := by
  intro t
  have cp : ContinuousOn (fun u => diff d τ (p u)) (Icc a b) :=
    fun _ hu => (h.cont d (m hu) (time _ hu).cdAt).comp_continuousWithinAt (hp.continuousOn _ hu)
  have pos u hu := h.diff_pos d (m hu) (time u hu)
  obtain ⟨s, st, g, mg, rfl, rfl, dv⟩ := change_time le cp pos t
  have sol : d.system.Sol (p ∘ g) (Icc s t) := by
    intro u hu
    refine ⟨h.domain d (m (mg hu)) _, ?_⟩
    have v := h.velocity d hp m ordConnected_Icc (mg hu) (time _ (mg hu)) eq
    have k := v.scomp _ (dv u hu).hasDerivWithinAt mg
    rw [smul_inv_smul₀ (pos _ (mg hu)).ne'] at k
    exact k
  have t' := right_mem_Icc.mpr st
  exact ⟨s, st, d.good.eq_of_sol isPreconnected_Icc sol t' (left_mem_Icc.mpr st),
    fun _ hu => ⟨d.good.lives_of_sol isPreconnected_Icc sol t' hu,
      (d.good.eq_of_sol isPreconnected_Icc sol t' hu).symm ▸ m (mg hu)⟩⟩

/-- Boundary causality stays on a normal trajectory. Chain the local result. -/
lemma connects [LimitAPI] (k : c.h.Causal c.face x y) : Connects d x y := by
  refine k.of_local _ (fun e => Connects.trans d e) ?_
  have g : c.h.GoodOn c.face := h.continuous.mono sdiff_subset
  intro x hx
  obtain ⟨_, n, τ, time⟩ := g.exists_temporalOn hx
  obtain ⟨V, op, vx, sub⟩ := mem_nhdsWithin.mp n
  refine ⟨V, op.mem_nhds vx, ?_⟩
  have ht : c.h.TemporalOn τ (c.face ∩ V) := time.mono fun _ hv => sub ⟨hv.2, hv.1⟩
  rintro _ _ ⟨p, hp, m, rfl, rfl⟩
  obtain ⟨q, hq, eq⟩ := ht.reparam (g.mono inter_subset_left) hp ordConnected_Icc m
  have le := (hp.causal zero_le_one m).temporal_le ht
  have iv := intermediate_value_Icc zero_le_one
    ((show ContinuousOn τ (c.face ∩ V) from fun _ hx =>
      (ht _ hx).cdAt.continuousAt.continuousWithinAt).comp hp.continuousOn m)
  have lift u (hu : u ∈ Icc (τ (p 0)) (τ (p 1))) : q u ∈ c.face ∩ V ∧ τ (q u) = u := by
    obtain ⟨t, ht, rfl⟩ := iv hu
    rw [Function.comp_apply, eq t ht]
    exact ⟨m ht, rfl⟩
  rw [← eq _ (left_mem_Icc.mpr zero_le_one), ← eq _ (right_mem_Icc.mpr zero_le_one)]
  exact h.retime d le (hq.mono iv) (fun _ hu => (lift _ hu).1.1)
    (fun _ hu => ht _ (lift _ hu).1) (fun _ hu => (lift _ hu).2)

omit [PathTheory] in
private lemma bridge : (Bridge.Good ⟨c, id⟩ c.g c.P) :=
  ⟨h.toGood, h.reg, h.regular.isoEmb_id, fun _ _ k _ => ⟨_, k.left_mem, rfl⟩⟩

omit [PathTheory] in
lemma outflow : c.h.Outflow c.D c.Ω := h.bridge.outflow

variable [PushAPI]

private lemma along (k : c.h.Causal c.D x y) (hx : x ∈ c.face) :
    c.h.Causal c.face x y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := k
  exact ⟨p, hp, fun t ht => ⟨m ht, mt
    (h.bridge.past_phys (hp.causal_of_le m ht.1 (Icc_subset_Icc le_rfl ht.2))) hx.2⟩, rfl, rfl⟩

/-!
## Order and labels

A path starting on the face cannot leave it for the interior.
Thus uniqueness for the normal flow implies an ordering even in
the absence of any global causality hypothesis. Also give the
corresponding ruling for a Bondi labeling, and produce an initial
normal segment for use in corner cutting.
-/

variable [LimitAPI]

def unit (c : Collar M) : Clock c := ⟨fun _ => 1, fun _ => one_pos, fun _ _ => cdAt_const⟩

lemma arc (k : c.h.Causal c.D x y) (hx : x ∈ c.face) :
    let p := (unit c).system.flow 0 y
    ∃ s ≤ 0, p s = x ∧ HasVelAt M p (c.normal x) s ∧
      ∀ u ∈ Icc s 0, c.h.Causal c.D x (p u) ∧ c.h.Causal c.D (p u) y := by
  intro p
  let d := unit c
  obtain ⟨s, le, rfl, run⟩ := h.connects d (h.along k hx) 0
  have m : MapsTo p (Icc s 0) c.D := fun _ hu => (run _ hu).2.1
  have v u hu : HasVelAt M p (vec d (p u)) u := d.good.hasVelAt (run u hu).1
  have ca : c.h.CausalOn p (Icc s 0) := .of_hasVelWithinAt fun _ hu =>
    ⟨_, (v _ hu).hasVelWithinAt, h.vec_causal d (run _ hu).2⟩
  refine ⟨s, le, rfl, one_smul ℝ (c.normal _) ▸ v _ (left_mem_Icc.mpr le), fun u hu =>
    ⟨ca.causal_of_le m hu.1 (Icc_subset_Icc le_rfl hu.2), ?_⟩⟩
  exact (show p 0 = y from d.system.flow_self ..) ▸
    ca.causal_of_le m hu.2 (Icc_subset_Icc hu.1 le_rfl)

/-- Two boundary points with common future are comparable. -/
public lemma order (hx : x ∈ c.face) (hy : y ∈ c.face)
    (kx : c.h.Causal c.D x z) (ky : c.h.Causal c.D y z) :
    c.h.Causal c.D x y ∨ c.h.Causal c.D y x := by
  obtain ⟨s, hs, rfl, _, ca⟩ := h.arc kx hx
  obtain ⟨t, ht, rfl, _, cb⟩ := h.arc ky hy
  exact (le_total s t).imp (fun le => (ca t ⟨le, ht⟩).1) (fun le => (cb s ⟨le, hs⟩).1)

lemma depart (k : c.h.Causal c.D x y) (hx : x ∈ c.face) (hne : x ≠ y) :
    ∃ q : ℝ → M, q 0 = x ∧ HasVelAt M q (c.normal x) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), c.h.Causal c.D (q t) y := by
  obtain ⟨s, le, eq, v, ca⟩ := h.arc k hx
  rcases le.eq_or_lt with rfl | lt
  · exact (hne (eq.symm.trans (Evolution.flow_self ..))).elim
  refine ⟨(unit c).system.flow 0 y ∘ (s + ·), by rwa [Function.comp_apply, add_zero], ?_, ?_⟩
  · simpa only [one_smul] using HasVelAt.scomp 0 (by rwa [add_zero])
      ((hasDerivAt_id' (0 : ℝ)).const_add s)
  · filter_upwards [Ioc_mem_nhdsGT (neg_pos.mpr lt)] with t ht
    exact (ca _ ⟨le_add_of_nonneg_right ht.1.le,
      by simpa only [add_neg_cancel] using add_le_add_right ht.2 s⟩).2

/-- In Bondi gauge the normal flow is the labeled translation. -/
public lemma ruling {s : Bondi M} (f : s.Frame c) {p q : ℝ × sph 2}
    (hp : p ∈ s.dom) (hq : q ∈ s.dom)
    (k : c.h.Causal c.D (s.e p) (s.e q)) :
    p.2 = q.2 ∧ p.1 ≤ q.1 := by
  obtain ⟨r, pos, cd, eq⟩ := Normalization.extend h.toGood f
  let d : Clock c := {
    rate := fun x => (r x)⁻¹
    pos := fun x => inv_pos.mpr (pos x)
    cd := fun x hx => ((cd x hx.1).of_le (by decide)).inv (pos x).ne'
  }
  obtain ⟨a, le, start, _⟩ := h.connects d (h.along k (f.mem hp)) q.1
  let γ := fun u => s.e (u, q.2)
  have mem u (hu : u ≤ q.1) : (u, q.2) ∈ s.dom := Bondi.lower hu hq
  have sol : d.system.Sol γ (Iic q.1) := by
    intro u hu
    have m := mem u hu
    have b := f.mem m
    refine ⟨h.domain d b _, ?_⟩
    change HasVelWithinAt M _ ((r _)⁻¹ • c.normal (s.e _)) _ _
    rw [eq b, ← f.normalization _ m, inv_smul_smul₀ (f.scale_pos _ m).ne']
    exact (f.velocity m).hasVelWithinAt
  obtain rfl := f.injOn hp (mem _ le) (start.symm.trans
    (d.good.eq_of_sol isPreconnected_Iic sol self_mem_Iic le))
  exact ⟨rfl, le⟩

end Clear
end

/-!
## Crossing to any later point

Given a `Blaze` arrival and any later boundary point, the launch base
actually sends chronologically there. We realize the corner shortcut
by matching a short initial ruling piece to the remaining depth of the
arriving geodesic.
-/

open Set Filter Topology Lor
open scoped Matrix

variable {M : Mfd 4} {c : Collar M} {p q : Tangent M}

private lemma Blaze.height_lim (b : c.Blaze p q) (h : c.Good) :
    Tendsto (fun s => c.y (c.lift p s)) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [← h.zero b.target.face]
    exact (h.cont_y b.target.face.1).tendsto.comp b.tendsto
  · exact (eventually_ge_atTop 0).mono fun _ ht => h.y_pos (b.live ht).pos_mem

variable [GeoAPI]

private lemma Blaze.displacement (b : c.Blaze p q) (h : c.Good) :
    let e := M.chart q.base
    Tendsto (fun s => (c.y (c.lift p s))⁻¹ • (e q.base - loc e (c.lift p s))) atTop
      (𝓝 ((-(c.dy q)⁻¹) • q.vec)) := by
  intro e
  let f := c.lift p
  let y := c.y ∘ f
  let d := c.dy ∘ f
  let v := vel e ∘ f
  have ht := b.height_lim h
  have hy : ∀ᶠ s in atTop, y s ^ 2 ≠ 0 :=
    (ht.eventually self_mem_nhdsWithin).mono fun _ h => pow_ne_zero _ (ne_of_gt h)
  have hd : Tendsto d atTop (𝓝 (c.dy q)) :=
    h.tendsto_dy b.target.face.1 b.tendsto
      ((eventually_ge_atTop 0).mono fun _ hs => h.subset (b.live hs).pos_mem)
  have hv : Tendsto v atTop (𝓝 q.vec) := by
    rw [← q.coord_self]
    exact (continuousAt_vel (M.isChart _) (M.mem _)).tendsto.comp b.tendsto
  refine tendsto_pi_nhds.mpr fun i => ?_
  let g (s) := (e q.base - loc e (f s)) i
  change Tendsto (fun s => (y s)⁻¹ * g s) atTop (𝓝 ((-(c.dy q)⁻¹) * q.vec i))
  simp_rw [← div_eq_inv_mul, neg_mul, ← div_eq_inv_mul, ← neg_div]
  refine HasDerivAt.lhopital_zero_atTop (f' := fun s => y s ^ 2 * -v s i)
    (g' := fun s => y s ^ 2 * d s) ?_
    ((eventually_ge_atTop 0).mono fun _ hs => h.deriv_y_lift (b.live hs))
    ((hy.and (hd.eventually (gt_mem_nhds b.target.neg))).mono
      fun _ h => mul_ne_zero h.1 h.2.ne) ?_ (ht.mono_right nhdsWithin_le_nhds) ?_
  · filter_upwards [eventually_ge_atTop 0, b.pos_lim (e.open_source.mem_nhds (M.mem _))]
      with s hs hs'
    rw [mul_neg]
    exact hasDerivAt_pi.mp ((h.deriv_loc_lift (M.isChart _) (b.live hs) hs').const_sub _) i
  · rw [← sub_self (e q.base i)]
    exact tendsto_const_nhds.sub (tendsto_pi_nhds.mp
      ((e.continuousAt (M.mem _)).tendsto.comp b.pos_lim) i)
  · exact (((tendsto_pi_nhds.mp hv i).neg).div hd b.target.neg.ne).congr'
      (hy.mono fun _ h => (mul_div_mul_left _ _ h).symm)

omit [GeoAPI] in
private lemma Clear.time (h : c.Clear) (t : c.Target q) {a : ℝ} (ha : 0 < a) :
    c.h.time q.base (c.normal q.base + a • q.vec) := by
  have g := h.continuous.good _ t.face.1
  have n : (c.h.cone q.base).causal (c.normal q.base) := (h.future _ t.face).1
  have v : (c.h.cone q.base).causal (a • q.vec) := Cone.causal.smul t.light.1 ha.le
  refine g.time_add_of_bil_neg n v ?_
  rw [bil_smul_right, show (c.h.cone _).g = c.h.mat q.base from rfl, h.bil_normal t.face.1]
  exact mul_neg_of_pos_of_neg ha t.neg

public lemma Clear.shortcut [LimitAPI] [PathTheory] [PushAPI] (h : c.Clear)
    (b : c.Blaze p q) {y : M} (k : c.h.Causal c.D q.base y) (hne : q.base ≠ y) :
    c.h.Chron c.D p.base y := by
  let e := M.chart q.base
  let t (s) := c.y (c.lift p s)
  have ht : Tendsto t atTop (𝓝[>] 0) := b.height_lim h.toGood
  obtain ⟨α, hp, hv, hk⟩ := h.depart k b.target.face hne
  obtain ⟨hc, hd⟩ := hasVelAt_iff_chart.mp hv
  rw [hp] at hd
  have hd' : Tendsto (fun s => (t s)⁻¹ • (e (α (t s)) - e q.base)) atTop
      (𝓝 (c.normal q.base)) := by
    have hm := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)
    refine (hm.comp ht).congr (fun _ => ?_)
    rw [Function.comp_apply, slope_def_module, sub_zero, Function.comp_apply,
      Function.comp_apply, hp]
  have hdisp := hd'.add (b.displacement h.toGood)
  obtain ⟨U, sub, hu, past⟩ := h.outflow.new_open
  have hub := hu.toGoodOn
  obtain ⟨B, hB, D, hD, H⟩ := hub.chron_displacement' (hu.isOpen.mem_nhds (sub k.left_mem))
    (h.time b.target (neg_pos.mpr (inv_lt_zero.mpr b.target.neg)))
  have hα : Tendsto (α ∘ t) atTop (𝓝 q.base) := hp ▸
    hc.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  obtain ⟨s, hs, ht', h₁, h₂, h₃, h₄⟩ :=
    ((eventually_ge_atTop 0).and ((ht.eventually self_mem_nhdsWithin).and
      ((b.pos_lim.eventually hB).and ((hα.eventually hB).and
      ((ht.eventually hk).and (hdisp.eventually hD)))))).exists
  rw [← smul_add, sub_add_sub_cancel] at h₄
  have hb := past.chron hub (H _ h₁ _ h₂ _ (inv_pos.mpr ht') h₄) h₃.left_mem
  have hl := (b.live hs).causal h.regular b.ray.2.1 hs
  rw [h.same.causal_rel] at hl
  exact h.outflow.pushUp.right (hl.mono h.subset) (h.outflow.pushUp.left hb h₃)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar
