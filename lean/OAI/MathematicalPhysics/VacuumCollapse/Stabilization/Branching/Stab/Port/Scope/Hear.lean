module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Way
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Port testers as waves

We transpose in acceleration-drive space. This gives particularly simple
wave equations for all testers, prior to using any Ward identity.
Here we record common estimates (including FIR), the ellipticity and
propagation input. See also `Intercept` (smooth equations).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open SmoothBranching.Stab.Laser (Scale)
open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg MeasureTheory
open Branching.WJ SmoothBranching.WJ
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

abbrev Output := Ground G →ₗ[ℝ] ℝ
abbrev Signal := Sq (V 4 → G)
abbrev Amp := V 4 → G →L[ℝ] ℂ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {x q : V 4}

variable {u : Hy Signal}

/-- Take real components of polarized test packets. -/
def ping (L : ℂ →L[ℝ] ℝ) (k : ℝ) (η : V 4 →L[ℝ] ℝ) (a : Amp) (x : V 4) : G :=
  dotDual.symm (L.comp (modu k η a x))

section
variable (L : ℂ →L[ℝ] ℝ) (k : ℝ) (η : V 4 →L[ℝ] ℝ) {a : Amp} {U : Set (V 4)}

lemma wave_test (h : Test a U) : Test (modu k η a) U :=
  h.modulate k fun _ _ => .of_forall fun _ => η.contDiff.contDiffAt

lemma ping_test (h : Test a U) : Test (ping L k η a) U :=
  ((wave_test k η h).post L).undual

lemma ping_pair {T : Signal} (w : ∀ x ∈ U, Weak T x) (h : Test a U) :
    dotPair T (ping L k η a) = L (pair T (modu k η a)) :=
  (dotPair_undual ..).trans (pair_post w (wave_test k η h) L)

lemma ping_dot (v : G) : ping L k η a x ⬝ᵥ v = L (wave k (η x) • a x v) := by
  rw [← dotDual_apply, ping, ContinuousLinearEquiv.apply_symm_apply]
  rfl
end

lemma of_ping (db : DB .base u x 1) (ne : q ≠ 0)
    (h : ∀ (σ : Scale) (η : Hy (V 4 →L[ℝ] ℝ)), Near (𝓝 (dotDual q)) η →
      ∀ a : Hy Amp, HaloTest a x → ∀ L, Rapid σ (dotPair u (ping L σ.K η a))) :
    PClean u x (dotDual q) := by
  apply PClean.of_modulated db (by simpa)
  intro σ η near a ha
  have f (L : ℂ →L[ℝ] ℝ) : Rapid σ (L (pair u (modu σ.K η a))) := by
    obtain ⟨U, op, wk⟩ := db.hweak
    exact Rapid.of_eq ((wk.and (ha.support U op)).mono fun p => (ping_pair _ _ _ p.1 p.2).symm)
      (h σ η near a ha L)
  exact Rapid.of_re_im (f Complex.reCLM) (f Complex.imCLM)

structure Horn (b : Scope e n) (M : Hy Output) (u : Hy Signal) : Prop where
  rep : Ev (b.Represents u M)
  bound {f : Hy (Ground G)} : TameBrief .base f → ‖M f‖ ≲ 1

lemma db_lapp (db : DB .base u x 1) {l} (hl : Sm l x) :
    DB .base (lapp l u) x 1 := by
  have dp i : DB .base (pd i u) x 1 := db.fderiv_apply _
  have j : DB .base (j2 u) x 1 :=
    (db.prodMk (.pi dp)).prodMk (.pi fun _ => .pi fun i => (dp i).fderiv_apply _)
  simpa only [mul_one] using! (j.clm_apply (hl.cb.clm lappL) :)

variable {M : Hy Output} [Cal.SiteCore]

namespace Horn

lemma db (g : b.Horn M u) (p : b.Hut) (x) : DB .base u x 1 := by
  obtain ⟨w⟩ := Bib.exists_bib
  apply DB.of_halo .base ⟨_, univ_mem, g.rep.mono fun r _ _ => r.weak _⟩
  intro a ha
  rw [Budget.bound_base]
  refine Bound.trans (.of_ev_eq ?_) (g.bound (w.tame_halo ha.undual))
  refine (g.rep.and (ha.undual.support _ univ_mem)).mono fun h => ?_
  rw [← dotPair_undual, h.1.repeat_pair p w h.2]

lemma out (g : b.Horn M u) (p : b.Hut) (hx : x ∈ b.exterior) (ne : q ≠ 0) :
    PClean u x (dotDual q) := by
  have hs : HSame x u 0 :=
    ⟨_, p.exterior_open.mem_nhds hx, g.rep.mono fun h _ hy =>
      h.exterior (by rwa [exterior_eq] at hy)⟩
  exact hs.pclean (.zero (by simpa))

variable [Cusp.Engine] [Tracks]

lemma intercept_cb (g : b.Horn M u) (p : b.Pod) (x) :
    CB .base (b.intercept M) x 1 := by
  obtain ⟨K, kc, kh⟩ := exists_compact_mem_nhds x
  obtain ⟨N, sn⟩ := p.strips kc
  have h : CB .base (fun y => ∑ k ∈ N, b.interceptAt M k y) x 1 := by
    refine CB.sum fun k _ => CB.sum fun i _ => ?_
    exact ((CB.const (Budget.bound_base.mpr (g.bound (p.impulse_brief k i).tame))).neg.smul
      ((div_test (p.ear_test k i)).sm).cb).mul_one
  exact h.congr fun _ hy => (hy.mem kh).mono fun hm => p.intercept_on _ sn hm

lemma intercept_sm_fixed (p : b.Pod) (m : Output) (x) : Sm (b.intercept m) x := by
  refine .of_forall fun y => ?_
  have c := p.intercept_cd (M := fun _ : V 4 => m) (z := y) (x := y)
    (fun _ _ => contDiffAt_const)
  exact c.comp y (contDiffAt_const.prodMk contDiffAt_id)

lemma lapp_test (p : b.Pod) {T : Signal} {m : Output}
    (rep : b.Represents T m) (w : Bib) {h} (ht : Test h b.warm) :
    dotPair (lapp (ladj b.lc) T - b.intercept m) h =
      m (b.pushF (w.repeatTest h)) := by
  rw [sub_dotPair (fun _ hx => (rep.weak _).lapp (p.lc_sm hx).ladj)
    (fun _ _ => (intercept_sm_fixed p m _).weak) ht,
    dotPair_ladj (fun _ hx => p.lc_sm hx) (fun _ _ => (rep.weak _).reps) ht,
    p.equation m rep w ht, dotPair_eq, pair_const]
  exact add_sub_cancel_right ..

lemma wave (g : b.Horn M u) (p : b.Pod) (w : Bib)
    (hx : x ∈ b.warm) (ne : q ≠ 0)
    (src : ∀ (σ : Scale) (η : Hy (V 4 →L[ℝ] ℝ)), Near (𝓝 (dotDual q)) η →
      ∀ a : Hy Amp, HaloTest a x → ∀ L,
        Rapid σ (M (b.pushF (w.repeatTest (ping L σ.K η a))))) :
    WaveAt b.quad (ladj b.lc) u x q := by
  have db := g.db p.hut x
  have sm := (p.lc_sm hx).ladj
  refine ⟨sm.cb, ?_, db, ?_⟩
  · filter_upwards [room_open.mem_nhds hx.2.1] with y hy
    exact ⟨(p.hut.quad_cd hy).tendsCAt, (tendsto_snd.eventually
      ((room_open.eventually_mem hy).mono fun _ => p.hut.quad_symm))⟩
  have c := (g.intercept_cb p x).pclean (ξ := dotDual q) (by simpa)
  suffices s : PClean (lapp (ladj b.lc) u - b.intercept M) x (dotDual q) by simpa using s.add c
  apply of_ping ((db_lapp db sm).sub c.db) ne
  intro σ η near a ha L
  refine Rapid.of_eq ?_ (src σ η near a ha L)
  exact (g.rep.and (ha.support _ (p.geom.warm_open.mem_nhds hx))).mono fun h =>
    lapp_test p h.1 w (ping_test _ _ _ h.2)

end Horn

def pullCoeff (a : G × G) : G :=
  fun i => -(a.2 ⬝ᵥ ten (fderiv ℝ Reduced.decode a.1 (Pi.single i 1)))

omit [Cal.SiteCore] in
lemma pullCoeff_sm {a} : Sm pullCoeff a := by
  have d : Sm Reduced.decode a.1 := .of_forall fun _ => Reduced.decode_cd contDiffAt_id
  have df : Sm (fun y : G × G => fderiv ℝ Reduced.decode y.1) a :=
    d.fderiv.comp (.of_forall fun _ => contDiffAt_fst)
  apply Sm.pi
  intro i
  filter_upwards [df] with y dy
  exact (contDiffAt_snd.dotProduct
    (ten.contDiff.comp_contDiffAt _ (dy.clm_apply contDiffAt_const))).neg

variable {z : Sky} {t : ℝ}

lemma Hut.sensor_sm (p : b.Hut) (hx : z.1 ∈ b.warm) (ne : z.2 ≠ 0) :
    Sm (fun y => pullCoeff (b.τ.u.uncurry y.1, Sky.src b.g y)) z := by
  have d := Sky.sm_src hx.2.2.1 (p.warm_reg hx).sliced_near ne
  exact pullCoeff_sm.comp
    (((warm_sm hx).comp (.of_forall fun _ => contDiffAt_fst)).prodMk d)

variable [Cusp.Engine] [Tracks]
namespace Pod

variable (p : b.Pod)
include p

lemma incoming_warm (hz : z ∈ b.recv) (ht : t ≤ z.t) :
    b.vertex z t ∈ b.warm :=
  p.geom.heart_warm (p.geom.inside_heart (p.geom.recv_past hz ht).1)

lemma incoming_arc (hz : z ∈ b.recv) (ht : t ≤ z.t) :
    Sm (fun q : Sky × ℝ => q.1.atTime b.g q.2) (z,t) :=
  (recv_lives hz ht).sm fun s hs =>
    (p.incoming_warm hz ((uIcc_of_ge ht ▸ hs : s ∈ Icc t z.t).2)).2.2.1

lemma vertex_sm (hz : z ∈ b.recv) (ht : t ≤ z.t) :
    Sm (Function.uncurry b.vertex) (z,t) :=
  (p.incoming_arc hz ht).mono fun _ h => h.fst

lemma coef_sm (hz : z ∈ b.recv) (ht : t ≤ z.t) :
    Sm (Function.uncurry b.receiveCoef) (z,t) :=
  ((p.hut.sensor_sm (p.incoming_warm hz ht) (recv_lives hz ht).finish.2).comp
    (f := fun q : Sky × ℝ => q.1.atTime b.g q.2)
    (p.incoming_arc hz ht) :)

variable {y : Hy Sky}

omit p [Cal.SiteCore] [Cusp.Engine] [Tracks] in
lemma fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sky → ℝ → E} (d : Sm (Function.uncurry f) (z,t)) (hy : Near (𝓝 z) y) :
    CNear (f y) (f z) t :=
  d.cnear.comp ((CNear.const hy).prodMk cnear_id)

lemma vertex_near (hz : z ∈ b.recv) (ht : t ≤ z.t) (hy : Near (𝓝 z) y) :
    CNear (b.vertex y) (b.vertex z) t :=
  fiber (p.vertex_sm hz ht) hy

lemma coef_near (hz : z ∈ b.recv) (ht : t ≤ z.t) (hy : Near (𝓝 z) y) :
    CNear (b.receiveCoef y) (b.receiveCoef z) t :=
  fiber (p.coef_sm hz ht) hy

end Pod

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks]

def tap (b : Scope e n) (a : Amp) (y : Sky) (t : ℝ) : ℂ :=
  a (b.vertex y t) (b.receiveCoef y t)

lemma incoming_packet (L) (k) (η) (a) (y : Sky) :
    b.incoming y (ping L k η a) =
      ∫ t in Iic y.t, L (modu k (η ∘ b.vertex y) (b.tap a y) t) := by
  unfold incoming
  simp only [ping_dot]
  rfl

variable {a : Hy Amp} {y : Hy Sky} {s : Hy ℝ}

lemma when_tap (ha : HaloTest a x) (h : Ev (b.tap a y s ≠ 0)) :
    Near (𝓝 x) (b.vertex y s) ∧ Near (𝓝 (x 0)) s := by
  have m : Near (𝓝 x) (b.vertex y s) := by
    refine ha.near_of_mem (h.mono fun g => subset_tsupport _ ?_)
    intro e
    exact g (by rw [tap, e]; rfl)
  exact ⟨m, m.map (continuous_apply 0).continuousAt⟩
end

namespace Pod

variable (p : b.Pod)
include p
variable {a : Hy Amp} {y : Hy Sky}

lemma tap_halo (ha : HaloTest a x) (hz : z ∈ b.recv) (ht : x 0 ≤ z.t)
    (hy : Near (𝓝 z) y) :
    HaloTest (b.tap a y) (x 0) :=
  .of_supp
    ((((ha.cb _).comp (p.vertex_near hz ht hy)).clm_apply
      (p.coef_near hz ht hy).cb).mul_one :)
    (fun _ h => (when_tap ha h).2)

lemma no_tap (ha : HaloTest a x) (hz : z ∈ b.recv)
    (off : ¬ (x 0 ≤ z.t ∧ b.vertex z (x 0) = x)) (hy : Near (𝓝 z) y) :
    Ev (∀ s, s ≤ y.t → b.tap a y s = 0) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun le => ?_
  by_contra bad
  obtain ⟨m,n⟩ := when_tap ha (ev_not.mpr bad)
  have lt := n.le (hy.map Sky.continuous_t.continuousAt) le
  exact off ⟨lt, ((p.vertex_near hz lt hy).near n).unique m⟩

lemma incoming_rapid (ha : HaloTest a x) (hz : z ∈ b.recv) (hy : Near (𝓝 z) y)
    (skew : b.Skew True z x q) (σ : Scale)
    {η : Hy (V 4 →L[ℝ] ℝ)} (near : Near (𝓝 (dotDual q)) η) (L) :
    Rapid σ (b.incoming y (ping L σ.K η a)) := by
  by_cases off : ¬ (x 0 ≤ z.t ∧ b.vertex z (x 0) = x)
  · refine Rapid.of_eq ((p.no_tap ha hz off hy).mono fun h => ?_) .zero
    rw [incoming_packet]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun t le => ?_)
    rw [modu, h t le, smul_zero, map_zero]
  obtain ⟨le, eq⟩ := not_not.mp off
  obtain ⟨lt, ne⟩ := skew trivial _ le eq
  have c := (cnear_clm near).comp (p.vertex_near hz le hy)
  have hn : fderiv ℝ (dotDual q ∘ b.vertex z) (x 0) ≠ 0 := by
    intro zero
    have d := (dotDual q).hasFDerivAt.comp_hasDerivAt _
      (vertex_deriv (recv_lives hz le)).differentiableAt.hasDerivAt
    apply ne
    rw [← dotDual_apply, ← d.deriv, deriv, zero]
    rfl
  have t := p.tap_halo ha hz le hy
  refine Rapid.of_eq ?_ ((t.nonstationary σ c hn).clm L)
  obtain ⟨s, low, high⟩ := exists_between lt
  obtain ⟨U, op, smooth⟩ := c.hsm
  refine ((t.support _ (inter_mem op (Iic_mem_nhds low))).and
    (smooth.and ((hy.map Sky.continuous_t.continuousAt).mem (Ici_mem_nhds high)))).mono ?_
  rintro _ ⟨ta, d, hi⟩
  have mo := ta.modulate σ.K (fun r h => d r h.1)
  rw [incoming_packet, setIntegral_eq_integral_of_forall_compl_eq_zero,
    L.integral_comp_comm (mo.cd.continuous.integrable_of_hasCompactSupport mo.compact)]
  · rfl
  intro r hr
  rw [image_eq_zero_of_notMem_tsupport (fun h =>
    hr ((show r ≤ s from (mo.support h).2).trans hi)), map_zero]

end Pod

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks]

lemma Represents.smul {T : Signal} {m : Output} (r : b.Represents T m)
    (c : ℝ) (nc : c ≠ 0) :
    b.Represents (c • T) (⇑(c • m)) where
  weak x := weak_scale (r.weak x) c
  rf_of_clean {x ξ} h := by
    have d : Clean (c⁻¹ • c • T) x ξ := h.smul (.const _)
    have k : Clean T x ξ := by simpa [nc] using d
    exact (r.rf_of_clean k).smul (.const _)
  pair ht hf eq := by
    rw [dot_scale (fun _ _ => r.weak _) ht, r.pair ht hf eq]
    rfl
  exterior hx :=
    ((r.exterior hx).clm (c • .id ℝ G)).trans (.of_forall fun _ => map_zero _)

structure Hearing (b : Scope e n) (M : Hy Output) (u : Hy Signal) (R : Prop) (z : Sky) :
    Prop extends b.Horn M u where
  wave {x q : V 4} : x ∈ b.warm → q ≠ 0 → b.Skew R z x q →
    WaveAt b.quad (ladj b.lc) u x q

def farShift (b : Scope e n) (k : ℕ) (y : Sky) := y.shift (k*b.P)
def gain (b : Scope e n) (k : ℕ) := Real.exp (b.η * (k * b.P))

def LL (b : Scope e n) (k : ℕ) (y : Sky) : Output :=
  b.gain k • b.LG (b.farShift k y)

def Buried (b : Scope e n) (y : Hy Sky) : Prop :=
  ∀ x ∈ b.warm, ∃ U ∈ 𝓝 x, Ev (∀ t ≤ y.t, b.vertex y t ∉ U)

end

namespace Stand

variable [Calculus] (p : b.Stand)
include p

lemma hear_B (v : V n) : b.Hearing (b.LB v) (b.testerB v) False 0 := by
  have h : b.Horn (b.LB v) (b.testerB v) :=
    ⟨.of_forall (p.rep_B v), (p.audible_B v).bound⟩
  refine ⟨h, ?_⟩
  intro x q hx ne _
  obtain ⟨w⟩ := Bib.exists_bib
  apply h.wave p.toPod w hx ne
  intro σ η _ a ha L
  refine Rapid.of_eq ((ha.support _ (p.geom.warm_open.mem_nhds hx)).mono fun ht => ?_) .zero
  change b.B _ ⬝ᵥ v = _
  rw [p.pulse_out w (ping_test _ _ _ ht), zero_dotProduct]

variable {y : Hy Sky}

omit [Calculus] in
lemma receive (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    Ev (y ∈ b.recv) :=
  hy.mem (p.geom.recv.isOpen.mem_nhds hz)

lemma hear_R (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    b.Hearing (b.LR y) (b.testerR y) True z := by
  have m := p.receive hz hy
  have h : b.Horn (b.LR y) (b.testerR y) :=
    ⟨m.mono fun g => p.rep_R g, fun hf =>
      Budget.bound_base.mp ((p.macros.ret_bound hf.toTameRet).sky hz hy).val⟩
  refine ⟨h, ?_⟩
  intro x q hx ne skew
  obtain ⟨w⟩ := Bib.exists_bib
  apply h.wave p.toPod w hx ne
  intro σ η near a ha L
  refine Rapid.of_eq ?_ (p.incoming_rapid ha hz hy skew σ near L)
  exact (m.and (ha.support _ (p.geom.warm_open.mem_nhds hx))).mono fun h =>
    p.pulse_in w h.1 (ping_test _ _ _ h.2)

omit [Calculus] in
lemma far_mem (k : ℕ) (hz : z ∈ b.recv) : b.farShift k z ∈ b.recv := by
  simpa [farShift] using p.geom.recv.shift hz (k : ℤ)

lemma rep_L (k : ℕ) (hz : z ∈ b.recv) : b.Represents (b.late k z) (b.LL k z) :=
  (p.rep_G (p.far_mem k hz)).smul _ (Real.exp_ne_zero _)

variable (k : Hy ℕ)

omit [Calculus] in
lemma LL_sky {β} {f : Hy (Ground G)} (hf : TameBrief β f)
    (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    AllJetAt β (b.gain k * Real.exp (b.r * (k * b.P))) (fun z => b.LL k z f) y := by
  have h := p.macros.green_sky (hf.full _) (show Hy ℤ from k) hz hy
  simp only [Int.cast_natCast] at h
  exact h.const_smul (c := b.gain k) .rfl

omit [Calculus] in
lemma LL_base {f : Hy (Ground G)} (hf : TameBrief .base f)
    (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    AllJetAt .base 1 (fun z => b.LL k z f) y := by
  apply (p.LL_sky k hf hz hy).mono
  apply Budget.bound_base.mpr
  unfold gain
  refine .of_le (.of_forall (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) ?_
  have e := p.pos.le
  apply Ev.of_forall
  intro
  rw [← Real.exp_add, ← add_mul, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [p.slack]) (by positivity)

lemma horn_L (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) :
    b.Horn (b.LL k y) (b.late k y) :=
  ⟨(p.receive hz hy).mono fun g => p.rep_L _ g,
    fun hf => Budget.bound_base.mp (p.LL_base k hf hz hy).val⟩

lemma param_L (hz : z ∈ b.recv) (x) : Param (fun y => b.late k y) z x := by
  filter_upwards [continuous_fst.continuousAt (p.geom.recv.isOpen.mem_nhds hz)] with a ha
  intro y hy
  refine ⟨((p.horn_L k ha hy).db p.hut _).hweak, ?_⟩
  intro d hd
  obtain ⟨w⟩ := Bib.exists_bib
  apply (p.LL_base k (w.tame_halo hd.undual) ha hy).congr
  refine ((p.receive ha hy).and (hd.undual.support _ univ_mem)).mono fun h => ?_
  filter_upwards [p.geom.recv.isOpen.mem_nhds h.1] with q hq
  rw [← dotPair_undual]
  exact (p.rep_L _ hq).repeat_pair p.hut w h.2

omit [Calculus] in
lemma LL_mute (w) (k : ℕ) {h U} (ht : Test h (b.warm ∩ U)) (hz : z ∈ b.recv)
    (off : ∀ t ≤ (b.farShift k z).t, b.vertex (b.farShift k z) t ∉ U) :
    b.LL k z (b.pushF (Bib.repeatTest w h)) = 0 := by
  have warm := ht.mono inter_subset_left
  have f := (p.toPod.flash (w.brief warm) (w.footprint_sub warm)).1
  have m := p.far_mem k hz
  have inc : b.incoming (b.farShift k z) h = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t le => ?_
    rw [← vertex, image_eq_zero_of_notMem_tsupport (fun a => off t le (ht.support a).2), zero_dotProduct]
  rw [LL, LinearMap.smul_apply, p.remainder_force f.force,
    p.pulse_in w m warm, inc]
  change b.gain k • (0 - b.B _ ⬝ᵥ _) = _
  rw [p.pulse_out w warm, zero_dotProduct, sub_zero, smul_zero]

lemma hear_L (hz : z ∈ b.recv) (hy : Near (𝓝 z) y) (bury : b.Buried (b.farShift k y)) :
    b.Hearing (b.LL k y) (b.late k y) False z := by
  have h := p.horn_L k hz hy
  refine ⟨h, ?_⟩
  intro x q hx ne _
  obtain ⟨w⟩ := Bib.exists_bib
  apply h.wave p.toPod w hx ne
  obtain ⟨U, op, off⟩ := bury x hx
  intro σ η _ a ha L
  have t := ha.support _ (inter_mem (p.geom.warm_open.mem_nhds hx) op)
  refine Rapid.of_eq ?_ .zero
  exact (((p.receive hz hy).and off).and t).mono fun g =>
    p.LL_mute w _ (ping_test _ _ _ g.2) g.1.1 g.1.2

end Stand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
