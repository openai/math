module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Latch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Day
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Force
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Gauges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

/-!
# Gauge orthogonality and adjoint vacuum

First part of Hj5.2. Work at a scope where we pass the receive test.

For a gauge force the retarded metric variation is pure gauge.
Hence its readings are fiberwise affine on the normalized sky.
This gives orthogonality for *all* unstable output testers,
by looking at late translates. To see this, suppose a nonzero
unstable output exists. Iterate forward on that vector and normalize.
Then a limit vector has readings still fiberwise affine,
because the difference coming from the Green response is decaying
faster, and pointwise limits of fiberwise affine functions are
fiberwise affine. Thus one would have failed the receive test.

By also using a compact pulse, infer that the adjoint field solves
the linearized vacuum equation near each heart point.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

open SmoothBranching.Bichar SmoothBranching.Ultra MeasureTheory Branching.Ha SmoothBranching.Ha

section
open scoped SmoothBranching.Ultra.UPar

variable [Cal.SiteCore] (h : Stock b)

/-! ## Reading pure forces -/

include h in
lemma reading {X : M → M} (hX : Differentiable ℝ X) {a : Song e.θ}
    (hXa : EqOn (b.s.portVary a).1 (Beat.gauge b.g X) b.heart)
    (hzero : ∀ᶠ t in atBot, (∀ x : M, x 0 = t → X x = 0) ∧ a.slots t = 0)
    {z : Sky} (hz : z ∈ b.recv) (hr : b.Reads a z) :
    b.read a z = Beat.qdot b.g X z := by
  let curve := z.atTime b.g
  have hd t (ht : t ≤ z.t) :
      HasDerivAt (Beat.qdot b.g X ∘ curve)
        (Sky.rhs b.g (b.s.portVary a).1 (curve t)) t := by
    have hy : curve t ∈ b.recv := h.zones.recv_past hz ht
    have hi := h.zones.inside_heart hy.1
    have hn := hy.2.1
    have hg := h.hut.warm_reg (h.hut.warm hi)
    rw [Sky.rhs, hXa hi, ← Beat.along_qdot hg hn (hX _)]
    exact (Beat.diff_qdot hg hn (hX _)).hasFDerivAt.comp_hasDerivAt _
      (Sky.LivesTo.deriv (hr.lives t ht))
  refine tendsto_nhds_unique hr.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [hzero, eventually_le_atBot z.t] with u hu hu'
  have hz₁ : Beat.qdot b.g X (z.atTime b.g u) = 0 := by
    rw [Beat.qdot, hu.1 _ (Sky.t_atTime ..), dotProduct_zero]
  have hz₂ : (b.s.portVary a).2 (z.atTime b.g u).t = 0 := by
    rw [Sky.t_atTime]
    change (a.slots u).frame = _
    rw [hu.2]; rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t ((uIcc_of_le hu') ▸ ht : t ∈ Icc u z.t).2)
    (hr.integrable u hu')]
  unfold Sky.corner
  rw [hz₂, (Frame.Slot.lin_X _).map_zero, dotProduct_zero]
  simp only [Function.comp_apply, curve, Sky.atTime_self, hz₁, neg_zero, sub_zero, zero_add]

variable [Tracks] (m : b.Macros) {f : Ground G}

include h m in
lemma past_pure [WardAPI] [SiegeAPI] (hf : Brief f)
    {a : Ground M} (hp : Profile ⊤ a) (hz : ∃ T, ∀ t, T ≤ |t| → a t = 0)
    (he : EqOn (NE b.τ.u f).uncurry (b.τ.scene.B b.τ.u a).uncurry b.closedInside) :
    ∃ X, EqOn (b.read (b.ret f)) (Beat.qdot b.g X) b.recv := by
  obtain ⟨T, ht⟩ := hf.ret.2
  have r := m.ret hf.ret
  have hv : ContDiff ℝ 3 (b.ret f).u.uncurry := by
    have hi : 3 ≤ e.θ.S / 10 := by upar at h.valid.tower
    exact r.profile.cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hi))
  have hh : EqOn
      (NE b.τ.u (b.τ.setup.shrink.dF b.τ.u (b.ret f).u)).uncurry
      (b.τ.setup.shrink.B b.τ.u a).uncurry b.closedInside := by
    rw [← h.shrink]
    intro x hx
    rw [← he hx]
    exact (NE_eq (h.good (h.kernel hx))).mpr (r.dF (kern_ki (h.kernel hx)))
  obtain ⟨w, hw, ⟨s, hz'⟩, hwe⟩ := h.hall.pure h.high h.armor h.valid h.eqn
    h.zones.closedInside_closed (fun _ hx => kern_ki (h.kernel hx))
    h.hut.step h.sensors a ⟨hp.cd.of_le (WithTop.coe_le_coe.mpr le_top), hp.per⟩ hz
    _ (fun _ _ => hv.contDiffAt)
    ⟨T, fun _ _ hx => congrFun (m.ret_zero hf.ret ht _ hx).1 _⟩ hh
  refine ⟨w.uncurry, fun z hz => reading h (hw.cd.differentiable (by decide)) ?_ ?_ hz (r.reads hz)⟩
  · rw [← h.shrink] at hwe
    intro x hx
    have hk := h.kernel hx.1
    apply smul_right_injective _ (Beat.scale_pos x).ne'
    change Beat.scaled _ x = Beat.scaled _ x
    rw [scaled_portVary, Beat.scaled_gauge]
    beta_reduce
    rw [WJ.j1_congr (h.phys_ev hk), ← eq_drape_iff, hwe hx.1]
    · exact (h.desk hk).J_eq w
    · exact h.good hk
  · filter_upwards [eventually_le_atBot T, eventually_le_atBot s] with t ht' hs
    exact ⟨fun x hx => congrFun (hz' _ (hx ▸ hs)) _, (m.ret_zero hf.ret ht _ ht').2⟩

/-! ## Late translates -/

omit [Cal.SiteCore] in
include m in
lemma green_decay {v : V n} (hv : v ≠ 0)
    {k : Hy ℤ} (hk : Near atTop k) (hp : 0 < b.P) (hr : b.r < -b.η)
    (hf : Brief f) {z} (hz : z ∈ b.recv) :
    Near (𝓝 0) (‖(b.A ^ k) v‖⁻¹ * b.read (b.green f) (z.shift (k * b.P))) := by
  have hi : ‖(b.A ^ k) v‖⁻¹ ≲ Real.exp (b.η * (k * b.P)) := by
    obtain ⟨C, hC, ha⟩ := m.A_back
    have hv' := norm_pos_iff.mpr hv
    refine ⟨C / ‖v‖, by positivity, (near_atTop.mp hk 0).mono ?_⟩
    intro i hk0
    have he := ha (-k) (by omega) ((b.A ^ k) v)
    rw [zpow_neg, show (b.A ^ k)⁻¹ ((b.A ^ k) v) = v from (b.A ^ k).symm_apply_apply _, Int.cast_neg,
      neg_mul _ b.P, neg_mul_neg] at he
    beta_reduce
    rw [abs_inv, abs_norm, abs_of_pos (Real.exp_pos _), inv_eq_one_div, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (norm_pos_iff.mpr ((map_ne_zero_iff _ (b.A ^ k).injective).mpr hv)) hv').mpr
    rwa [one_mul]
  have hj : b.read (b.green f) (z.shift (k * b.P)) ≲ Real.exp (b.r * (k * b.P)) :=
    (abs_same _).2.trans (Budget.bound_base.mp
      (m.green_sky (hf.tame.full _) k hz tendsto_const_nhds).val)
  refine near_zero_iff.mpr ((hi.mul hj).trans_strict (near_zero_iff.mp ?_))
  simp only [← Real.exp_add, ← add_mul]
  exact Real.tendsto_exp_atBot.comp
    (((hk.map tendsto_intCast_atTop_atTop).tendsto.atTop_mul_const hp).const_mul_atTop_of_neg
      (by linarith))

include m in
omit [Cal.SiteCore] in
lemma late (hp : 0 < b.P) (hr : b.r < -b.η)
    (hf : Brief f) (hv : b.B f ≠ 0)
    {k : Hy ℤ} (hk : Near atTop k)
    {v : V n}
    (lim : Near (𝓝 v) (‖(b.A ^ k) (b.B f)‖⁻¹ • (b.A ^ k) (b.B f)))
    {z} (hz : z ∈ b.recv) :
    Near (𝓝 (b.C z ⬝ᵥ v)) (‖(b.A ^ k) (b.B f)‖⁻¹ * b.read (b.ret f) (z.shift (k * b.P))) := by
  have hd := green_decay m hv hk hp hr hf hz
  have hl : Near (𝓝 (b.C z ⬝ᵥ v)) (b.C z ⬝ᵥ (‖(b.A ^ k) (b.B f)‖⁻¹ • (b.A ^ k) (b.B f))) :=
    lim.map (continuous_const.dotProduct continuous_id').continuousAt
  rw [← add_zero (b.C z ⬝ᵥ v)]
  refine (hl.tendsto.add hd.tendsto).congr' ?_
  refine .of_forall ?_
  intro i
  beta_reduce
  rw [dotProduct_smul, b.C_dot, ← m.mode_shift, ← (m.mode _).read_shift hz, ← m.ret_green hf,
    map_sub, Pi.sub_apply, smul_eq_mul, mul_sub, sub_add_cancel]

omit [Cal.SiteCore] [Tracks] in
lemma fiber_dark {g : Met} {y : Sky → ℝ} {x : M} {p : V 3}
    (hg : Regular g x) (hp : p ≠ 0) (hy : ContDiffAt ℝ 2 y (x, p))
    {U : Set (V 3)} (hu : U ∈ 𝓝 p)
    {X : Hy M} (lim : ∀ q ∈ U, Near (𝓝 (y (x, q))) (Sky.cov g (x, q) ⬝ᵥ X)) :
    DarkAt g y (x, p) := by
  let L : M →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun v q => Sky.cov g (x, q) ⬝ᵥ v
      map_add' := fun _ _ => funext fun _ => dotProduct_add ..
      map_smul' := fun _ _ => funext fun _ => dotProduct_smul .. }
  have l : Near (𝓝 (fun q : U => y (x, q))) (L X) :=
    tendsto_pi_nhds.mpr fun q => lim _ q.2
  have hmem := L.range.closed_of_finiteDimensional.mem_of_tendsto l.tendsto
    (.of_forall fun _ => LinearMap.mem_range_self ..)
  obtain ⟨v, hv⟩ := hmem
  let f := Beat.qdot g (fun _ => v)
  have hf : ContDiffAt ℝ 2 f (x, p) := Beat.cd_qdot hg.cd hg.sliced hp contDiffAt_const
  have e : (fun q => y (x, q)) =ᶠ[𝓝 p] (fun q => f (x, q)) :=
    mem_of_superset hu (fun q hq => congrFun hv.symm ⟨q, hq⟩)
  have d i j : vh i j y (x, p) = vh i j f (x, p) := by
    rw [Beat.vh_fiber hy, Beat.vh_fiber hf]
    exact ((e.pd j).pd i).self_of_nhds
  intro i j k l
  simp only [testSky, d]
  exact Beat.dark_qdot (z := (x, p)) hg hp contDiffAt_const i j k l

include h m in
/-- The tester vanishes on gauge forces. -/
public lemma kills [WardAPI] [SiegeAPI] (hr : b.r < -b.η) (hl : b.Listen)
    (hf : Brief f) {a : Ground M} (hp : Profile ⊤ a)
    (hz : ∃ T, ∀ t, T ≤ |t| → a t = 0)
    (he : EqOn (NE b.τ.u f).uncurry (b.τ.scene.B b.τ.u a).uncurry b.closedInside) :
    b.B f = 0 := by
  by_contra hw
  obtain ⟨X, hX⟩ := past_pure h m hf hp hz he
  obtain ⟨N, hN, _⟩ := overspill (fun _ => True) (fun _ => .of_forall trivial)
  let k : Hy ℤ := N
  have hk : Near atTop k := hN.map tendsto_natCast_atTop_atTop
  let c : Hy ℝ := ‖(b.A ^ k) (b.B f)‖⁻¹
  have hv : Ev (c • (b.A ^ k) (b.B f) ∈ Metric.sphere 0 1) := by
    refine .of_forall ?_
    unfold c
    intro i
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (b.A ^ k).injective).mpr hw)
  obtain ⟨v, hv, lim⟩ := near_of_isCompact (isCompact_sphere _ _) hv
  apply (show v ≠ 0 by rintro rfl; simp at hv)
  apply hl
  rintro ⟨x, p⟩ hz
  replace hz := h.zones.O_recv hz
  have g : Regular b.g x :=
    h.hut.warm_reg (h.hut.warm (h.zones.inside_heart hz.1))
  have hu : {q | (x, q) ∈ b.recv} ∈ 𝓝 p :=
    (continuous_const.prodMk continuous_id').continuousAt (h.zones.recv.isOpen.mem_nhds hz)
  refine fiber_dark g hz.2.1 ?_ hu
    (X := c • X (x + tx (k * b.P) 0)) ?_
  · simp only [Scope.C_dot]
    exact ((m.mode v).sky hz).cd.of_le (by decide)
  · intro q hq
    refine (late m h.hut.pos hr hf hw hk lim hq).tendsto.congr' ?_
    refine .of_forall ?_
    intro i
    have e : b.g (x + tx (k * b.P) 0) = b.g x := by
      simpa only [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] using
        h.hut.periodic_g.zsmul k x
    beta_reduce
    rw [hX (h.zones.recv.shift hq k), dotProduct_smul]
    simp only [Beat.qdot, Sky.shift, Sky.cov, e]
    rfl

end

/-! ## The weak equation -/

@[expose] public def matrixN (b : Scope e n) (x : M) :=
  Reduced.normE (b.τ.u.uncurry x)

public lemma physical [Tracks] (b : Scope e n) (v : V n) [RIdx] (x : M) :
    Beat.scaled (b.hSend v) x = ((matrixN b x)⁻¹)ᵀ *ᵥ b.testerB v x := by
  simp only [Beat.scaled, Scope.hSend, Scope.adjoint, Beat.scale, neg_mul, Real.exp_neg]
  exact inv_smul_smul₀ (Real.exp_ne_zero _) _

def reduce (b : Scope e n) (a : M → G) (x : M) : G :=
  (Reduced.lift (b.τ.u.uncurry x))⁻¹ *ᵥ
    ((Real.exp (Reduced.theta (seam .i x) (b.τ.u.uncurry x)))⁻¹ • a x)

def lin (b : Scope e n) := EAlg.Weak.lin 0 (Beat.phys b.g)

def wave (b : Scope e n) (a : M → G) (x : M) : G :=
  (matrixN b x)⁻¹ *ᵥ lin b a x

public lemma cd_N [Cal.SiteCore] (h : Stock b) {x : M} (hx : x ∈ b.warm) :
    ContDiffAt ℝ ∞ (matrixN b) x :=
  Reduced.normE_cd hx.2.2.2.cd (h.good (warm_kernel hx))

variable {a : M → G}

variable [Cal.SiteCore] (h : Stock b)
include h

lemma test_reduce (ha : Test a b.warm) :
    Test (reduce b a) b.warm := by
  have ai : EAlg.Weak.Inside b.warm a := ⟨ha.compact, ha.support⟩
  have ri : EAlg.Weak.Inside b.warm (reduce b a) :=
    ai.post fun x hx => by simp [reduce, hx]
  refine ⟨ri.contDiff ?_, ri.1, ri.2⟩
  intro x hx
  have u := hx.2.2.2.cd
  exact ((Reduced.lift_cd u).matrix_inv (Reduced.lift_det (h.good (warm_kernel hx)))).matrix_mulVec
    (((Reduced.theta_cd (seam_cd _) u).exp.inv (Real.exp_ne_zero _)).smul ha.cd.contDiffAt)

lemma healthy : EAlg.Weak.Healthy ∞ b.warm (Beat.phys b.g) :=
  ⟨fun _ hx => Beat.cd_phys hx.2.2.1.cd,
   fun _ hx => Beat.det_phys (h.hut.warm_reg hx).sliced⟩

lemma lin_cd {x} (hx : x ∈ b.warm) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (lin b a) x :=
  have hf : ContDiffAt ℝ ∞ (ein 0) (WJ.j2 (Beat.phys b.g) x) :=
    ein_cd contDiffAt_const contDiffAt_id ((healthy h).2 x hx)
  ((hf.fderiv_right (by decide)).comp x
    (WJ.j2_cd ((healthy h).1 x hx) (by decide))).clm_apply (WJ.j2_cd ha (by decide))

lemma test_wave (ha : Test a b.warm) : Test (wave b a) b.warm := by
  have ai : EAlg.Weak.Inside b.warm a := ⟨ha.compact, ha.support⟩
  have wi : EAlg.Weak.Inside b.warm (wave b a) :=
    ai.transfer fun _ e => by rw [wave, lin, EAlg.Weak.lin_zero_at e, Matrix.mulVec_zero]
  exact ⟨wi.contDiff (fun _ hx =>
    ((cd_N h hx).matrix_inv (h.good (warm_kernel hx)).normE_det).matrix_mulVec
      (lin_cd h hx ha.cd.contDiffAt)), wi.1, wi.2⟩

lemma physical_lin {j : Ground G}
    (he : EqOn j.uncurry (reduce b a) {x | sp x ∈ ki}) {x} (hx : x ∈ b.closedInside) :
    dWeft .i b.τ.u j x = lin b a x := by
  have e : dGland .i b.τ.u j =ᶠ[𝓝 x] a := by
    filter_upwards [kernel_open.eventually_mem (h.kernel hx)] with y hy
    rw [dGland, he (kern_ki hy), reduce, mv_inv (Reduced.lift_det (h.good hy)),
      smul_inv_smul₀ (Real.exp_ne_zero _)]
  unfold dWeft lin EAlg.Weak.lin
  rw [WJ.j2_congr e, WJ.j2_congr (h.phys_ev (h.kernel hx))]

variable [Tracks]

lemma green_eval (t : b.Testing) (ha : Test a b.warm) (v : V n) [RIdx] :
    ∫ x, a x ⬝ᵥ lin b (Beat.scaled (b.hSend v)) x =
    ∫ x, wave b a x ⬝ᵥ b.testerB v x := by
  unfold lin
  have met := EAlg.Weak.Met.of_left (g := Beat.scaled (b.hSend v))
    (show EAlg.Weak.Inside b.warm a from ⟨ha.compact, ha.support⟩)
  have cd (x) (hx : x ∈ b.warm) : ContDiffAt ℝ ∞ (Beat.scaled (b.hSend v)) x :=
    Beat.cd_scale.contDiffAt.smul ((t.h_weak hx v).reps.self_of_nhds)
  rw [EAlg.Weak.integral_lin ((healthy h).of_le (by decide))
    (fun _ _ => ha.cd.contDiffAt.of_le (by decide))
    (fun _ hx => (cd _ hx).of_le (by decide)) met]
  congr 1
  funext x
  rw [wave, mv_dot, physical, dotProduct_comm]
  rfl

variable [WardAPI] [BarrierAPI] [SiegeAPI]
    (m : b.Macros) (s : b.Support) (t : b.Testing)
    (hr : b.r < -b.η) (hl : b.Listen)

include m s t hr hl

/-- Pairing with any local test by the Pulse and Ward identities. -/
lemma pulse (ha : Test a b.warm) (v : V n) :
    dotPair (b.testerB v) (wave b a) = 0 := by
  have hw := (test_wave h ha).mono (subset_univ _)
  obtain ⟨g, hg, ew⟩ := s.extend hw
  obtain ⟨j, hj, ej, hf, hB, hp, w₀, w₁, hz⟩ := s.pulse (test_reduce h ha)
  let f := b.τ.scene.dF b.τ.u j
  have d : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  have hb : b.B (f - g) = 0 := by
    refine kills h m hr hl (d.symm ▸ hf.add (hg.smul (-1))) hp ?_ ?_
    · refine ⟨max (-w₀) w₁ + 1, fun t ht => hz t fun ht' => ?_⟩
      have : |t| ≤ max (-w₀) w₁ := abs_le'.mpr
        ⟨ht'.2.trans (le_max_right ..), (neg_le_neg ht'.1).trans (le_max_left ..)⟩
      linarith only [this, ht]
    · intro x hx
      have e := h.ward (h.kernel hx) (hj.1.cd.contDiffAt.of_le (by decide))
      change matrixN b x *ᵥ f.uncurry x = _ at e
      change matrixN b x *ᵥ (f.uncurry x - g.uncurry x) = _
      have nd : (matrixN b x).det ≠ 0 := (h.good (h.kernel hx)).normE_det
      rw [Matrix.mulVec_sub, e, physical_lin h ej hx, ew (kern_ki (h.kernel hx)), wave,
        mv_inv nd, add_sub_cancel_left]
  have hb' : b.B g = 0 := by
    rw [map_sub] at hb
    exact (sub_eq_zero.mp hb).symm.trans hB
  rw [(t.B v).pair hw hg (fun _ hx => ew (kern_ki (h.kernel hx))), hb', zero_dotProduct]

lemma linear (v : V n) {x} (hx : x ∈ b.warm) :
    lin b (Beat.scaled (b.hSend v)) =ᵈ[x] 0 := by
  have nh := h.zones.warm_open.mem_nhds hx
  constructor
  · filter_upwards [nh] with y hy
    intro
    rw [sub_zero]
    exact lin_cd h hy (Beat.cd_scale.contDiffAt.smul (t.h_weak hy v).reps.self_of_nhds)
  · refine ⟨_, nh, fun p hp => ?_⟩
    have eq [RIdx] : eval (lin b (Beat.scaled (b.hSend v)) - 0) p =
        ∫ y, wave b (fun z => dotDual.symm (p z)) y ⬝ᵥ b.testerB v y := by
      rw [sub_zero, ← green_eval h t hp.undual]
      unfold eval
      simp only [← dotDual_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [eq]
    rw [← pulse h m s t hr hl hp.undual v]
    exact conv_dotPair (fun y _ => (t.B v).weak y) (test_wave h hp.undual)

omit h m s t hr hl

public theorem wardSend
    [Cal.SiteData] [Cusp.Engine] [Stage]
    [StoryAPI] [LatchAPI] [PaletteAPI] [Port.GeometryAPI] [HutAPI]
    [MacroAPI] [SupportAPI] [TesterAPI] : WardSendAPI where
  vacuum ok hl v _ hx :=
    let h := stock ok
    let hw := h.hut.warm hx
    { sm := h.hut.sm _ hx
      sliced := h.hut.sliced _ hx.1
      zero := (kernel_open.eventually_mem (h.kernel hx.1)).mono fun _ => h.vacuum
      weak_w := ok.testing.h_weak hw v
      linear := linear h ok.macros ok.support ok.testing ok.slack hl v hw }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Adj.wardSend

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
