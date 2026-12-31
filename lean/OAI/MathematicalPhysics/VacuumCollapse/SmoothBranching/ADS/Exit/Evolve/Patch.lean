module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve.Gated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIEvolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.ArenaSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl

/-!
# Outer patch for compact CEFE evolution

ADd1. We want an exact match with the actual exterior through the bend
of the AF core, out to a radius growing faster than polynomially in 1/h.

But we also want compact estimates on fixed regions. We make a splice to
the comparison end in an extremely thin region near Ω=0. By diagonalizing
how thin to make this splice, and exploiting the all-order match of
the metrics in a reciprocal chart, we get *smooth convergence* with margin.
Any failure of the vacuum equation will be treated as an artificial
source; ultimately we want a reduced sweep evolution with this source.

Here we do the metric splice. The splice is by level sets of Ω.
Ω in this patch is held fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Filter Set Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

open Align Cartan CEFE
open scoped Real

/-! ## Choosing scales -/

variable [Request] [Design] [Scene]

lemma rate_h : Rate h where
  pos := .of_forall h_pos
  tiny := Bound.trans_strict (.of_le (.of_forall h_pos.le) (.of_forall h_lt_d.le)) d_small

lemma rate_r0 : Rate r0 where
  pos := .of_forall r0_pos
  tiny := Bound.trans_strict (.of_le (.of_forall r0_pos.le) (.of_forall r0_lt_h.le)) rate_h.tiny

section
variable [Sparse]

private lemma sparse_power {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Valid q)
    (hp' : 200 < p) (hlt : p < q) (n : ℕ) :
    Ev (|d ^ (S q : ℝ)| < (d ^ (S p : ℝ))^n) := by
  filter_upwards [Sparse.infinite hp hp' (max n 2)] with _ big
  rw [abs_of_pos (Real.rpow_pos_of_pos d_pos _), ← Real.rpow_mul_natCast d_pos.le]
  apply Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one
  rw [← Nat.cast_mul, Nat.cast_lt]
  have hl := (le_max_right _ _).trans big
  calc
    S p * n ≤ S p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ ((le_max_left _ _).trans big)
    _ ≤ S p ^ (S p + 2^4096) :=
      Nat.pow_le_pow_right (Nat.zero_lt_of_lt hl) (hl.trans (Nat.le_add_right ..))
    _ < S q := (Slot.pow_step _).trans_le (S_step hp hq hlt)

lemma r0_tiny : Negligible (losses h) r0 :=
  rate_h.negligible_of_pow (sparse_power (by decide) (by decide) (by decide) (by decide))

lemma m_tiny : Negligible (losses r0) m :=
  rate_r0.negligible_of_pow (sparse_power (by decide) (by decide) (by decide) (by decide))

end

variable [Arenas]

/-- A narrower spike rate still resolving the end comparison.
We test the difference of the metrics in the comparison chart out
to inverse *square* width; moreover, in this region the difference
is negligible even on that scale. Actual smoothness checked separately. -/
def Resolves (u : Use) (ζ : Hy ℝ) : Prop :=
  ∀ {q : Hy (V 4)}, q 0 ≲ 1 →
    Ev (ζ^2 ≤ v q ∧ v q < Arenas.ρ ∧ |q 0| * v q ≤ 1/10) →
    ∀ k : ℕ, Negligible (losses ζ)
      (jnorm k (scriPull (arena.corePhy u) - (arena.station u).g) q)

lemma resolves [Sparse] [ArenaAPI] (u : Use) :
    ∃ ζ : Hy ℝ, Rate ζ ∧ Negligible (losses h) ζ ∧ Negligible (losses ζ) r0 ∧ Resolves u ζ := by
  let F : Hy (V 4 → Mat 4 4) := scriPull (arena.corePhy u) - (arena.station u).g
  let test : Hy (ℕ → ℝ → Prop) := fun j z =>
    |r0| < z^j ∧
    ∀ q : V 4, |q 0| ≤ j → (z^2 ≤ v q ∧ v q < Arenas.ρ ∧ |q 0| * v q ≤ 1/10) →
      jnorm j F q < z^j
  have pow (k j : ℕ) : Ev (test j (h^(k+1))) := by
    refine Ev.and (by simpa only [← pow_mul] using rate_h.pow_lt r0_tiny ((k+1)*j))
      (ev_forall.mpr fun q => ev_imp.mpr fun hb => ev_imp.mpr fun ht => ?_)
    have hp : Ev (0 < v q) := filter_all _ => (by positivity [h_pos] : 0 < (h^(k+1))^2).trans_le ¡ht.left
    have ht' : (v q)⁻¹ ≲[losses h] 1 := by
      have hi := rate_h.inv_bound.pow ((k+1)*2)
      rw [one_pow] at hi
      refine Budget.Bound.trans (.of_le (hp.mono fun hp => (inv_pos.mpr hp).le) ?_) hi
      filter_upwards [ht] with _ ht
      rw [inv_pow,pow_mul]
      exact inv_anti₀ (by positivity [h_pos]) ht.1
    have a := ArenaAPI.matches_station u (bound_one_iff.mpr ⟨_,hb⟩) (hp.and ht.right)
      ht' ((k+1)*j+1) j
    have pos := rate_h.pow_pos ((k+1)*j)
    have hi : h^((k+1)*j+1) ≺ h^((k+1)*j) := by
      simpa only [pow_succ,mul_one] using
        Bound.mul_strict .rfl rate_h.tiny (pos.mono fun hp => hp.ne')
    have b : jnorm j F q ≺ h^((k+1)*j) := (Budget.bound_base.mp a.bound).trans_strict hi
    filter_upwards [b.lt,pos] with _ hb hp
    rw [abs_of_pos hp] at hb
    rw [← pow_mul]
    exact lt_of_le_of_lt (le_abs_self _) hb
  obtain ⟨ζ,hζ,hs,h⟩ := rate_h.thinner test pow
  refine ⟨ζ,hζ,hs,hζ.negligible_of_pow fun n => (h n).left,?_⟩
  intro q hb ht k
  refine hζ.negligible_of_pow fun n => ?_
  obtain ⟨C,hC⟩ := bound_one_iff.mp hb
  obtain ⟨i,hi⟩ := exists_nat_gt C
  let j := i + n + k
  have hj := hi.le.trans (Nat.cast_le.mpr (by omega : i ≤ j))
  filter_upwards [h j,hC,ht,hζ.pos,hζ.lt_one] with _ h hC ht hp ho
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact lt_of_le_of_lt (jnorm_mono (by omega : k ≤ j)) <|
    (h.2 q (hC.trans hj) ht).trans_le (pow_le_pow_of_le_one hp.le ho.le (by omega))

/-! ## Setting the stage -/

def orient (T : Direct.Trial) := Use.seed T.mode.pol

/-- Inputs to the evolution, and three rates for matching:
`a` is inverse exit depth, `β` is a CEFE forcing gate,
`ζ` is a metric splicing gate even farther out. -/
structure Desk where
  T : Direct.Trial
  s : Hy Direct.Sample
  P : Model
  b : Bend
  k : ℕ
  a : Hy ℝ
  β : Hy ℝ
  ζ : Hy ℝ
  low : 100 ≤ k
  valid : T.Valid (10*k + 1100)
  ac : T.AC (10*k + 1100) s (arena.ext (orient T))
  model : P.Valid (T.mode.order k)
  bend : b.Ok P
  play : Playground T P b
  ra : Rate a
  rb : Rate β
  rz : Rate ζ
  a_gap : Negligible (losses h) a
  b_gap : Negligible (losses a) β
  z_gap : Negligible (losses β) ζ
  r_gap : Negligible (losses ζ) r0
  resolution : Resolves (orient T) ζ

/-- To prove EvolveAPI it suffices to work at such a desk. -/
theorem of_desk [Sparse] [ArenaAPI]
    (e : ∀ d : Desk, ∃ ρ z, ∃ f : Hy Rig, Evolved d.T d.s d.P d.b (d.T.mode.order d.k) ρ z f) :
    EvolveAPI where
  evolve {T s P b} k low valid ac model bend play := by
    obtain ⟨ζ,rz,g,rg,r⟩ := resolves (orient T)
    obtain ⟨β,rb,g,zg⟩ := rate_h.between g
    obtain ⟨a,ra,ag,bg⟩ := rate_h.between g
    exact e ⟨T,s,P,b,k,a,β,ζ,low,valid,ac,model,bend,play,ra,rb,rz,ag,bg,zg,rg,r⟩

namespace Desk
variable (D : Desk)

def l : ℕ∞ := if D.T.mode.smooth then ⊤ else D.k
def hi : ℕ∞ := if D.T.mode.smooth then ⊤ else (10*D.k + 1100 : ℕ)

lemma order : D.T.mode.order D.k = D.l := by simp only [Direct.Mode.order,l]; split <;> rfl
lemma order_hi : D.T.mode.order (10*D.k + 1100) = D.hi := by
  simp only [Direct.Mode.order,hi]; split <;> rfl

lemma l_ge : 100 ≤ D.l := by
  rw [l]
  split
  · exact le_top
  · exact_mod_cast D.low

lemma bill : cost D.l + 90 = D.hi := by
  rw [cost,l,hi,add_assoc]
  split
  · simp
  · push_cast; rfl

lemma cost_le : cost D.l ≤ D.hi := by rw [←D.bill]; exact le_self_add
lemma hi_ge : 100 ≤ D.hi := D.l_ge.trans ((le_cost _).trans D.cost_le)
lemma hi_four : 4 ≤ (D.hi : ℕ∞ω) := (cast_enat_le (n := 4)).mpr ((by decide : (4:ℕ∞) ≤ 100).trans D.hi_ge)
lemma ok : D.P.Valid D.l := D.order ▸ D.model

abbrev c := D.T.b.c
abbrev R := D.T.b.R
abbrev K := D.P.K
abbrev sl := D.P.sl

lemma pos : 0 < D.R := (by norm_num : (0:ℝ) < 20000).trans D.valid.radius

lemma leg : Quiet.Leg D.hi 1 D.R D.T.d D.c D.T.b.K ∧ Quiet.Aligned 1 D.R D.c := by
  rw [←D.order_hi]
  cases h : D.T.mode
  · rw [Direct.Trial.d,ite_eq_left h]
    exact ⟨(D.valid.past h).1.toLeg,(D.valid.past h).2⟩
  · rw [Direct.Trial.d,ite_eq_right (by rw [h]; decide)]
    exact ⟨(D.valid.future h).1,(D.valid.future h).2.1⟩
  · rw [Direct.Trial.d,ite_eq_right (by rw [h]; decide)]
    exact ⟨(D.valid.fold h).leg,(D.valid.fold h).aligned⟩

lemma vacuum {p : V 4} (hp : p ∈ D.K) :
    ∀ᶠ q in 𝓝 p, D.c.Vacuum D.hi q :=
  D.leg.1.vacuum (D.play.sub hp)

end Desk

omit [Request] [Design] [Scene] [Arenas] in
lemma cap_makeVac_Ω (c : Cap) : (cap (makeVac c)).Ω = c.Ω :=
  funext fun p => make_Ω c (fun q => sliceCoframe (c.g q)) 0 p

namespace Desk
open SmoothBranching.Extensions
variable (D : Desk)

lemma ref_Ω : D.P.f.Ω = D.c.Ω := by
  rw [D.play.rig]
  exact cap_makeVac_Ω D.c

lemma not_tip (x : V 3) : ¬ D.P.Tip (base x) := by
  rintro ⟨hq,e⟩
  have h := (D.ok.cone hq).time_pos
  rw [←e,base_zero] at h
  exact h.false

lemma Ω_bottom {x : V 3} (hx : base x ∈ D.K) (hr : rad x < D.P.R) :
    0 < D.c.Ω (base x) := by
  rw [←D.ref_Ω]
  exact lt_of_le_of_ne ((D.ok.local_iff hx (D.not_tip x)).self_of_nhds.mp hx).2.1
    (fun e => hr.ne ((D.ok.rim x).mp ⟨hx,e.symm⟩))

lemma outer_radius {x : V 3} (hx : D.R ≤ rad x) : Static.Outer 1 x :=
  ⟨zero_le_one,D.leg.1.radius.trans_le hx⟩

lemma max_radius {x : V 3} (hx : base x ∈ D.K) : rad x ≤ 10 * D.R :=
  D.play.radius ▸ D.ok.bottom hx

structure Spot (p : V 4) : Prop where
  vacuum : D.c.Vacuum D.hi p
  cd : ContDiffAt ℝ ∞ D.c.Ω p
  regular : D.c.Ω p = 0 → fderiv ℝ D.c.Ω p ≠ 0

lemma spots [Quiet.EdgeAPI] {x : V 3} (hx : base x ∈ D.K) (hr : D.R ≤ rad x) :
    ∀ᶠ p in 𝓝 (base x), D.Spot p := by
  have cd : ∀ᶠ p in 𝓝 (base x), ContDiffAt ℝ ∞ D.c.Ω p := by
    filter_upwards [eventually_eventually_nhds.mpr (D.leg.2 hr (D.max_radius hx)),
      Quiet.EdgeAPI.vacuum_bottom D.leg.1.radius (D.outer_radius hr) (D.max_radius hx)] with p e h
    exact h.cd_Ω.congr_of_eventuallyEq (Eventually.mono e (fun _ e => e.2))
  by_cases z : D.c.Ω (base x) = 0
  · have f : fderiv ℝ D.c.Ω (base x) ≠ 0 := by
      intro e
      have g := (D.ok.scri hx (D.not_tip x) (D.ref_Ω.symm ▸ z)).1
      rw [Rig.grad,Coord.gradUp,D.ref_Ω,
        show (fun i => pd i D.c.Ω (base x)) = 0 by funext; simp [pd,e],
        Matrix.mulVec_zero] at g
      exact (lt_irrefl (0:ℝ)) g
    filter_upwards [D.vacuum hx,cd,
      (cd.self_of_nhds.continuousAt_fderiv (by decide)).eventually_ne f] with _ hv hc hf
    exact ⟨hv,hc,fun _ => hf⟩
  · filter_upwards [D.vacuum hx,cd,cd.self_of_nhds.continuousAt.eventually_ne z] with _ hv hc hn
    exact ⟨hv,hc,fun hz => (hn hz).elim⟩

lemma b_le_z : losses D.β ≤ losses D.ζ := D.rb.losses_le D.rz D.z_gap
lemma a_le_b : losses D.a ≤ losses D.β := D.ra.losses_le D.rb D.b_gap
lemma z_le_r : losses D.ζ ≤ losses r0 := D.rz.losses_le rate_r0 D.r_gap

def u := orient D.T
def ext : Hy (V 4 → Mat 4 4) := arena.corePhy D.u
def station : Hy Station := arena.station D.u

/-- Properties of the physical exterior, in core units. -/
structure Exterior [UIdx] (p : V 4) : Prop where
  regular : Coord.IsMetricAt ∞ D.ext p
  sliced : Sliced (D.ext p)
  vacuum : Coord.ricci D.ext p = (-3 * m^2) • D.ext p

section
variable [Sparse] [ArenaAPI] [Canvas.API]

lemma exterior {p : Hy (V 4)} (hp : Ev (12000 ≤ rad (sp p)))
    (ht : p 0 ≲[losses D.ζ] 1) (hr : rad (sp p) ≲[losses D.ζ] 1) :
    Ev (D.Exterior p) := by
  have t := m_tiny.of_bound (.mul_right .rfl (ht.mono D.z_le_r))
  have r := m_tiny.of_bound (.mul_right .rfl (hr.mono D.z_le_r))
  filter_upwards [hp,(t.small rate_r0.one_bound).lt,
    r.near.ev_lt (.const _) Real.pi_div_two_pos,
    ArenaAPI.valid D.u] with i hp ht hr h
  have rad' : rad (sp (m • p)) = m * rad (sp p) := by rw [sp_smul,rad_smul,abs_of_pos m_pos]
  have short : m • p ∈ short := by
    rw [abs_of_pos r0_pos] at ht
    exact ⟨ht.le.trans (le_mul_of_one_le_left r0_pos.le (by norm_num)),rad'.trans_le hr.le⟩
  have e := h _ short (rad'.symm ▸ mul_le_mul_of_nonneg_left hp m_pos.le)
  have v := Canvas.API.valid_dilate m_pos e
  rw [one_mul] at v
  obtain ⟨cd,hs⟩ := Canvas.API.phys_regular v.toBasic hr
  refine ⟨⟨cd, ?_, hs.det_ne⟩, hs, v.ricci hr⟩
  exact v.near_sliced.mono fun _ hs => hs.isSymm.smul _

lemma exterior_near {p : Hy (V 4)} {x : V 4} (hr : 12000 < rad (sp x)) (hp : Near (𝓝 x) p) :
    Ev (D.Exterior p) := by
  have hr' := hp.map_nhds (continuous_rad.comp continuous_sp).continuousAt
  have ht := hp.map_nhds (continuous_apply 0).continuousAt
  exact D.exterior (hr'.ev (le_mem_nhds hr))
    ((losses _).of_bound (limited_of_near ht)) ((losses _).of_bound (limited_of_near hr'))

lemma ext_close [ArenaSeedAPI] {p : Hy (V 4)} {x : V 4}
    (hr : 12000 < rad (sp x)) (hp : Near (𝓝 x) p) :
    JetClose ⊤ D.ext seedStatic p x :=
  .of_tends hp (ArenaSeedAPI.limit D.T.mode.pol hr)
    ((D.exterior_near hr hp).mono fun h => h.regular.contDiffAt)

end

def Port (x : V 4) : Prop :=
  |v x| < Arenas.ρ ∧ |x 0| * v x < 1/10 ∧ v x < 1/12000 ∧ 0 < rad (sp x)

lemma Port.eventually {x : V 4} (h : Port x) : ∀ᶠ q in 𝓝 x, Port q :=
  (continuous_v.abs.continuousAt.eventually (gt_mem_nhds h.1)).and
    ((((continuous_apply 0).abs.mul continuous_v).continuousAt.eventually
      (gt_mem_nhds h.2.1)).and
      ((continuous_v.continuousAt.eventually (gt_mem_nhds h.2.2.1)).and
      ((continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds h.2.2.2))))

section
variable [ArenaAPI] {q : Hy (V 4)} {x : V 4}

lemma port_of_zero (hz : v x = 0) : Port x :=
  ⟨by rw [hz,abs_zero]; exact ArenaAPI.ρ_pos, by rw [hz,mul_zero]; norm_num,
    by rw [hz]; norm_num, radius_of_v hz.ge⟩

lemma station_valid (hx : Port x) :
    Throughout x (EndValid D.station.g D.station.W) :=
  fun _ hq => (ArenaAPI.station D.u).valid
    (limited_of_near (hq.map_nhds (continuous_apply 0).continuousAt))
    ((hq.ev hx.eventually).mono fun h => h.1)

lemma station_close [EndAPI] (hx : Port x) (hq : Near (𝓝 x) q) :
    JetClose ⊤ D.station.g schwEnd q x := by
  obtain ⟨A,hA,e⟩ := (ArenaAPI.station D.u).limit
    (limited_of_near (hq.map_nhds (continuous_apply 0).continuousAt))
    ((hq.ev hx.eventually).mono fun h => h.1)
  have s : JetClose ⊤ schwEnd schwEnd q x := .fixed
    (hx.eventually.mono fun _ h => EndAPI.smooth_schwEnd h.2.2.2) hq
  have t : TinyJet .base (fun y => D.station.g y - schwEnd y) q := by
    refine ⟨?_,fun n => Negligible.of_bound (Budget.strict_base.mpr hA) (e n).bound⟩
    exact filter_all _ => (¡(D.station_valid hx q hq)).cd.sub ¡s.cd
  simpa only [sub_add_cancel,zero_add] using (t.close hq).add s

lemma exterior_ef [Sparse] [Canvas.API] (hx : Port x) (hq : Near (𝓝 x) q)
    (hz : Ev (D.ζ^2 ≤ v q)) : Ev (D.Exterior (ef q)) := by
  have hp : Ev (0 < v q) := filter_all _ => (¡(D.rz.pow_pos 2)).trans_le ¡hz
  have inv : (v q)⁻¹ ≲[losses D.ζ] 1 := by
    have h := D.rz.inv_bound.pow 2
    simp only [one_pow,inv_pow] at h
    exact Budget.Bound.trans (.of_le (hp.mono fun hp => (inv_pos.mpr hp).le)
      (filter_all _ => inv_anti₀ ¡(D.rz.pow_pos 2) ¡hz)) h
  apply D.exterior
  · filter_upwards [hp,hq.ev hx.eventually] with _ hp h
    rw [ef_radius hp]
    exact (le_inv_comm₀ (by norm_num) hp).mpr (by simpa only [one_div] using h.2.2.1.le)
  · exact Budget.Bound.add
      ((losses _).of_bound (limited_of_near (hq.map_nhds (continuous_apply 0).continuousAt))) inv
  · exact Budget.Bound.trans (.of_ev_eq (hp.mono fun hp => ef_radius hp)) inv

end

/-! ## Reciprocal atlas -/

/-- Return to sleeve coordinates. -/
def y := D.play.rim.choose

/-- Conformal weight to bring metrics from the sleeve. -/
def r (p : V 4) : ℝ := (D.sl.factor (D.y p))⁻¹

/-- Rescale and pull a single value. -/
def dress (p : V 4) (g : Mat 4 4) : Mat 4 4 :=
  D.r p ^ 2 • pull g (jacmat D.y p)

/-- Compactify an exterior. -/
def compactify (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  D.c.Ω p ^ 2 • Coord.pullback D.b.esc g p

/-- Metric of the outer patch. To compare in the splice region we
arrange to work with the compact metrics *in sleeve coordinates*. -/
def hat : Hy (V 4 → Mat 4 4) := fun p =>
  if 2*D.ζ < D.c.Ω p then D.compactify D.ext p
  else D.dress p (D.station.g (D.y p) +
    gate D.ζ (D.c.Ω p) • (scriPull D.ext (D.y p) - D.station.g (D.y p)))

lemma hat_high [UIdx] {p : V 4} (h : 2*D.ζ < D.c.Ω p) :
    D.hat p = D.compactify D.ext p := ite_eq_left h

lemma hat_low [UIdx] {p : V 4} (hz : 0 < D.ζ) (h : D.c.Ω p ≤ D.ζ) :
    D.hat p = D.dress p (D.station.g (D.y p)) := by
  rw [hat, ite_eq_right (not_lt.mpr (h.trans (le_mul_of_one_le_left hz.le (by norm_num)))),
    gate_zero hz h,zero_smul,add_zero]

structure Chart (p : V 4) : Prop where
  cd_y : ContDiffAt ℝ ∞ D.y p
  cd_r : ContDiffAt ℝ ∞ D.r p
  det : (jacmat D.y p).det ≠ 0
  pos : 0 < D.r p
  port : Port (D.y p)
  scale : D.r p * v (D.y p) = D.c.Ω p
  metric : D.dress p (schwEnd (D.y p)) = D.c.g p
  esc : 0 < v (D.y p) → D.b.esc =ᶠ[𝓝 p] ef ∘ D.y

structure Plot (q : V 4) : Prop where
  regular : D.sl.Regular ∞ q
  back : D.y (D.sl.map q) = q
  scale : D.sl.factor q * D.c.Ω (D.sl.map q) = v q
  metric : D.sl.factor q ^ 2 • Coord.pullback D.sl.map D.c.g q = schwEnd q
  port : Port q
  esc : 0 < v q → D.b.esc (D.sl.map q) = ef q

lemma plots [ArenaAPI] {x : V 3} (hx : x ≠ 0) : ∀ᶠ q in 𝓝 (D.sl.rim x), D.Plot q := by
  obtain ⟨δ,hδ,h⟩ := D.bend.esc_sleeve
  have hz : v (D.sl.rim x) = 0 := by
    simp only [v,Sleeve.rim,plot,sp_tx,add_zero,one_smul,rad_dir hx,sub_self]
  have c : D.sl.Collar δ ∈ 𝓝 (D.sl.rim x) :=
    ((((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by change |D.sl.early - D.sl.early| < δ; simpa))).and
      (continuous_v.abs.continuousAt.eventually (gt_mem_nhds (by simpa only [hz,abs_zero]))))
  filter_upwards [(D.play.rim.choose_spec x hx).1,c,(port_of_zero hz).eventually]
    with q hp hc hv
  exact ⟨hp.1, hp.2.1,hp.2.2.1,hp.2.2.2,hv,fun hq => (h q hc hq).1⟩

lemma charts [ArenaAPI] {x : V 3} (hx : x ≠ 0) :
    ∀ᶠ p in 𝓝 (D.sl.map (D.sl.rim x)), D.Chart p := by
  have e : ∀ᶠ p in 𝓝 (D.sl.map (D.sl.rim x)),
      ContDiffAt ℝ ∞ D.y p ∧ D.sl.map (D.y p) = p :=
    (D.play.rim.choose_spec x hx).2
  have t := e.self_of_nhds.1.continuousAt
  rw [ContinuousAt,(D.plots hx).self_of_nhds.back] at t
  filter_upwards [eventually_eventually_nhds.mpr (e.and (t.eventually (D.plots hx)))] with p h
  obtain ⟨⟨hc,hm⟩,hq⟩ := h.self_of_nhds
  have inv : D.sl.map ∘ D.y =ᶠ[𝓝 p] id := h.mono fun _ hp => hp.1.2
  have hdm := hq.regular.cd_map.differentiableAt (by decide)
  have hdy := hc.differentiableAt (by decide)
  have pos := hq.regular.pos
  refine ⟨hc,(hq.regular.cd_factor.comp p hc).inv pos.ne', ?_,inv_pos.mpr pos,hq.port,?_,?_,?_⟩
  · have hj := inv.jacmat_eq
    rw [jacmat_id,jacmat_comp hdm hdy] at hj
    exact Matrix.det_ne_zero_of_left_inverse hj
  · rw [r,←hq.scale,hm,inv_mul_cancel_left₀ pos.ne']
  · rw [←hq.metric,dress,r,smul_pull,inv_pow,inv_smul_smul₀ (pow_ne_zero 2 pos.ne')]
    change Coord.pullback D.y (Coord.pullback D.sl.map D.c.g) p = _
    rw [←Coord.pullback_comp hdm hdy,(Coord.pullback_congr inv _).self_of_nhds,Coord.pullback_id]
  · intro hv
    filter_upwards [h,hc.continuousAt.eventually (continuous_v.continuousAt.eventually
      (lt_mem_nhds hv))] with z hh hz
    exact (congrArg _ hh.1.2).symm.trans (hh.2.esc hz)

/-! ## Splice estimates -/

omit [Request] [Design] [Scene] [Arenas] in
@[elab_without_expected_type]
lemma dress_close {p : V 4} {z : Hy (V 4)} {r : V 4 → ℝ} {y : V 4 → V 4}
    {g : Hy (V 4 → Mat 4 4)} {g₀ : V 4 → Mat 4 4}
    (hr : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ r x)
    (hy : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ y x)
    (hg : JetClose ⊤ g g₀ z p) :
    JetClose ⊤ (fun x => r x ^ 2 • pull (g x) (jacmat y x))
      (fun x => r x ^ 2 • pull (g₀ x) (jacmat y x)) z p :=
  .smul (.fixed (hr.mono fun _ h => h.pow 2) hg.point)
    ((hg.prodMk (.fixed (hy.mono fun _ h => h.jacmat (by decide)) hg.point)).map
      (contDiff_fst.pull contDiff_snd))

/-- Local patch properties. Above some threshold we have access to
the exterior solution; below some threshold, access to reciprocal chart
and comparison. -/
structure Options [UIdx] (z : V 4) : Prop where
  symm : (D.hat z).IsSymm
  high : 2 * D.ζ < D.c.Ω z →
    ContDiffAt ℝ ∞ D.b.esc z ∧ (jacmat D.b.esc z).det ≠ 0 ∧ D.Exterior (D.b.esc z)
  low : D.c.Ω z < D.ζ → D.Chart z ∧
    (∀ᶠ q in 𝓝 (D.y z), EndValid D.station.g D.station.W q)

structure Ready (p : V 4) : Prop where
  spot : D.Spot p
  tracks : JetTracks ⊤ D.hat D.c.g p
  options : Throughout p D.Options

lemma ready_positive [Sparse] [ArenaAPI] [ArenaSeedAPI] [Canvas.API] {p : V 4}
    (hs : ∀ᶠ x in 𝓝 p, D.Spot x) (ho : 0 < D.c.Ω p)
    (h : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ D.b.esc x ∧ (jacmat D.b.esc x).det ≠ 0 ∧
      12000 < rad (sp (D.b.esc x)) ∧ D.c.physical x = Coord.pullback D.b.esc seedStatic x) :
    D.Ready p := by
  have high : Throughout p (fun z => 2*D.ζ < D.c.Ω z) := by
    intro z hz
    exact ((Near.const (2:ℝ)).mul D.rz.near).ev_lt
      (hz.map_nhds hs.self_of_nhds.cd.continuousAt) (by simpa only [mul_zero])
  have r := h.self_of_nhds.2.2.1
  have cds := h.mono fun _ h => h.1
  refine ⟨hs.self_of_nhds,fun z hz => ?_,fun z hz => ?_⟩
  · have hj := JetClose.fixed cds hz
    refine (dress_close (hs.mono fun _ h => h.cd) cds
      (hj.andThen (D.ext_close r hj.near))).congr ?_ ?_
    · exact filter_all _ => (¡(high.germ z hz)).mono fun _ hz => (D.hat_high hz).symm
    · filter_upwards [h,hs.self_of_nhds.cd.continuousAt.eventually (lt_mem_nhds ho)] with x h hx
      change _ • Coord.pullback D.b.esc seedStatic x = _
      rw [←h.2.2.2, Cap.physical,inv_pow]
      exact smul_inv_smul₀ (pow_ne_zero 2 hx.ne') (D.c.g x)
  · filter_upwards [high z hz,hz.ev h,D.rz.pos,
      D.exterior_near r (hz.map_nhds cds.self_of_nhds.continuousAt)] with _ ho h pos e
    have lo := (le_mul_of_one_le_left pos.le (by norm_num : (1:ℝ) ≤ 2)).trans ho.le
    refine ⟨?_,fun _ => ⟨h.1,h.2.1,e⟩,fun l => (lo.not_gt l).elim⟩
    rw [D.hat_high ho]
    exact (e.regular.isSymm.pull _).smul _

def spike : Hy (V 4 → Mat 4 4) := fun z =>
  gate D.ζ (D.c.Ω z) • (scriPull D.ext (D.y z) - D.station.g (D.y z))

section
variable [EndAPI]

lemma chart_hat [UIdx] {z : V 4} (h : D.Chart z) (pos : 0 < D.ζ) :
    D.hat z = D.dress z (D.station.g (D.y z) + D.spike z) := by
  by_cases hz : 2*D.ζ < D.c.Ω z
  · have hv : 0 < v (D.y z) :=
      pos_of_mul_pos_right (h.scale.symm ▸ (mul_pos (by norm_num : (0:ℝ) < 2) pos).trans hz)
        h.pos.le
    rw [D.hat_high hz, compactify,
      (Coord.pullback_congr (h.esc hv) _).self_of_nhds,
      Coord.pullback_comp ((EndAPI.smooth_ef hv).differentiableAt (by decide))
        (h.cd_y.differentiableAt (by decide)),spike,gate_one pos hz.le,one_smul,
      add_sub_cancel,dress,scriPull,smul_pull,smul_smul,←mul_pow,h.scale]
    rfl
  · exact ite_eq_right hz

lemma chart_point [Sparse] [ArenaAPI] [Canvas.API] {p : V 4}
    (hs : ∀ᶠ x in 𝓝 p, D.Spot x) (hy : ∀ᶠ x in 𝓝 p, D.Chart x)
    {z : Hy (V 4)} (hz : Near (𝓝 p) z) :
    TinyJet (losses D.ζ) D.spike z ∧ Ev (D.Options z) := by
  have yo : JetClose ⊤ D.y D.y z p := .fixed (hy.mono fun _ h => h.cd_y) hz
  have jo : JetClose ⊤ D.c.Ω D.c.Ω z p := .fixed (hs.mono fun _ h => h.cd) hz
  have ht := hy.self_of_nhds.port
  have st := D.station_valid ht _ yo.near
  by_cases low : Ev (D.c.Ω z < D.ζ)
  · constructor
    · refine TinyJet.zero.congr ?_
      filter_upwards [low, D.rz.pos, jo.cd] with _ lh pos cd
      filter_upwards [cd.continuousAt.eventually (gt_mem_nhds lh)] with x hx
      rw [spike,gate_zero pos hx.le,zero_smul]
    · filter_upwards [hz.ev hy,low,D.rz.pos,(D.station_valid ht).germ _ yo.near]
        with _ h l pos st'
      have a := le_mul_of_one_le_left pos.le (by norm_num : (1:ℝ) ≤ 2)
      refine ⟨?_,fun hi => ((l.trans_le a).not_gt hi).elim,fun _ => ⟨h,st'⟩⟩
      rw [D.hat_low pos l.le]
      exact (st'.self_of_nhds.lorentz.isSymm.pull _).smul _
  have w : Ev (D.ζ ^ 2 ≤ v (D.y z)) := by
    have r := ((hz.map_nhds hy.self_of_nhds.cd_r.continuousAt).mul D.rz.near).ev_lt
      (.const _) (by rw [mul_zero]; exact one_pos)
    filter_upwards [hz.ev hy,ev_not.mpr low,D.rz.pos,r] with _ h l pos r
    apply le_of_mul_le_mul_left _ h.pos
    rw [h.scale,sq,←mul_assoc]
    exact (mul_le_of_le_one_left pos.le r.le).trans (not_lt.mp l)
  have vpos : Ev (0 < v (D.y z)) := filter_all _ => (¡(D.rz.pow_pos 2)).trans_le ¡w
  have e := D.exterior_ef ht yo.near w
  constructor
  · have skinny : TinyJet (losses D.ζ) (scriPull D.ext - D.station.g) (D.y z) := by
      refine ⟨?_, D.resolution
        (limited_of_near (yo.near.map_nhds (continuous_apply 0).continuousAt)) ?_⟩
      · filter_upwards [e,vpos,st] with _ e pos st
        have vcd := EndAPI.smooth_v (radius_of_v pos.le)
        exact ((vcd.pow 2).smul (e.regular.pullback
          (EndAPI.smooth_ef pos) (EndAPI.det_ef_ne_zero pos)).contDiffAt).sub st.cd
      · filter_upwards [w,hz.ev hy] with _ w h
        exact ⟨w,lt_of_le_of_lt (le_abs_self _) h.port.1,h.port.2.1.le⟩
    exact (skinny.comp (yo.moderate _)).smul (D.rz.gate_moderate (jo.moderate _))
  · filter_upwards [e,vpos,st,ev_not.mpr low,hz.ev hy,D.rz.pos] with _ e vp st l h pos
    refine ⟨?_,fun _ => ?_,fun hl => (l hl).elim⟩
    · rw [D.chart_hat h pos]
      have s : (scriPull D.ext (D.y z)).IsSymm := (e.regular.isSymm.pull _).smul _
      have t := st.lorentz.isSymm
      exact ((t.add ((s.sub t).smul _)).pull _).smul _
    · have cd := EndAPI.smooth_ef vp
      refine ⟨(cd.comp z h.cd_y).congr_of_eventuallyEq (h.esc vp),?_,
        (h.esc vp).self_of_nhds.symm ▸ e⟩
      rw [(h.esc vp).jacmat_eq,jacmat_comp (cd.differentiableAt (by decide))
        (h.cd_y.differentiableAt (by decide)),Matrix.det_mul]
      exact mul_ne_zero (EndAPI.det_ef_ne_zero vp) h.det

lemma ready_chart [Sparse] [ArenaAPI] [Canvas.API] {p : V 4}
    (hs : ∀ᶠ x in 𝓝 p, D.Spot x) (hy : ∀ᶠ x in 𝓝 p, D.Chart x) :
    D.Ready p := by
  refine ⟨hs.self_of_nhds,fun z hz => ?_,fun z hz => (D.chart_point hs hy hz).2⟩
  have yo := hy.mono fun _ h => h.cd_y
  have j := JetClose.fixed yo hz
  refine (dress_close (hy.mono fun _ h => h.cd_r) yo
    ((j.andThen (D.station_close hy.self_of_nhds.port j.near)).add
      ((D.chart_point hs hy hz).1.close hz))).congr ?_ ?_
  · exact filter_all _ => (¡((throughout_std hy).germ z hz)).mono
      fun _ h => (D.chart_hat h ¡D.rz.pos).symm
  · filter_upwards [hy] with _ h
    rw [add_zero]
    exact h.metric

end

lemma ready [Sparse] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API] [Quiet.EdgeAPI]
    {x : V 3} (hx : base x ∈ D.K) (hr : 1.34 * D.R ≤ rad x) :
    ∀ᶠ p in 𝓝 (base x), D.Ready p := by
  have hs := D.spots hx ((le_mul_of_one_le_left D.pos.le (by norm_num : (1:ℝ) ≤ 1.34)).trans hr)
  rcases (D.ok.bottom hx).lt_or_eq with lt | eq
  · have h := D.Ω_bottom hx lt
    filter_upwards [eventually_eventually_nhds.mpr hs,
      hs.self_of_nhds.cd.continuousAt.eventually (lt_mem_nhds h),
      eventually_eventually_nhds.mpr (D.play.outer x hx hr h)] with p hs' ho he
    exact D.ready_positive hs' ho he
  · have hn := rad_pos_iff.mp (eq.trans_gt D.ok.radius)
    have em : D.sl.map (D.sl.rim x) = base x :=
      (D.ok.plot_rim hn).trans (by rw [←eq,rad_smul_dir]; rfl)
    have hy := D.charts hn
    rw [em] at hy
    filter_upwards [eventually_eventually_nhds.mpr hs,eventually_eventually_nhds.mpr hy]
      with p hs' hy'
    exact D.ready_chart hs' hy'

/-! ## Equations of the patch

We have actual physical vacuum equations away from the thin
transition region, with two possible cosmological parameters.
Also, since on a neighborhood of the zero set we use the comparison
end, we inherit vanishing of compact Weyl at the zeros. -/

def phys : Hy (V 4 → Mat 4 4) :=
  fun z => (D.c.Ω z)⁻¹ ^ 2 • D.hat z

structure Equations [UIdx] (z : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ D.hat z
  sliced : Sliced (D.hat z)
  hot : 2 * D.ζ < D.c.Ω z → Coord.ricci D.phys z = (-3 * m^2) • D.phys z
  cold : D.c.Ω z < D.ζ → D.c.Ω z ≠ 0 → Coord.ricci D.phys z = 0
  weyl : D.c.Ω z = 0 → Coord.weyl D.hat z = 0

section
variable [UIdx] {z : V 4}

lemma phys_hot (hz : 0 < D.ζ) (h : 2 * D.ζ < D.c.Ω z) :
    D.phys z = Coord.pullback D.b.esc D.ext z := by
  rw [phys,D.hat_high h,compactify,inv_pow]
  exact inv_smul_smul₀ (pow_ne_zero 2 ((mul_pos (by norm_num) hz).trans h).ne') _

lemma phys_cold (hz : 0 < D.ζ) (h : D.c.Ω z < D.ζ) (hc : D.Chart z) :
    D.phys z = Coord.pullback D.y (endPhys D.station.g) z := by
  rw [phys,D.hat_low hz h.le,dress,←hc.scale,Coord.pullback,endPhys,smul_pull,
    smul_smul,mul_inv_rev,mul_pow,mul_assoc,inv_pow,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hc.pos.ne'),mul_one]

lemma equations_at [EndAPI] [CurvatureAPI] [ConformalAPI]
    (hz : 0 < D.ζ) (ho : ContinuousAt D.c.Ω z)
    (cd : ContDiffAt ℝ ∞ D.hat z)
    (sl : Sliced (D.hat z))
    (e : ∀ᶠ x in 𝓝 z, D.Options x) :
    D.Equations z := by
  refine ⟨cd,sl,fun h => ?_,fun h hn => ?_,fun zero => ?_⟩
  · obtain ⟨ce,det,ext⟩ := e.self_of_nhds.high h
    have q : D.phys =ᶠ[𝓝 z] Coord.pullback D.b.esc D.ext :=
      (ho.eventually (lt_mem_nhds h)).mono fun _ h => D.phys_hot hz h
    rw [Coord.ricci_congr q,q.self_of_nhds,
      (ext.regular.of_le (by decide)).ricci_pullback (ce.of_le (by decide)) det,
      Coord.pullback,ext.vacuum,smul_pull]
    rfl
  · obtain ⟨c,s⟩ := e.self_of_nhds.low h
    have q : D.phys =ᶠ[𝓝 z] Coord.pullback D.y (endPhys D.station.g) := by
      filter_upwards [e,ho.eventually (gt_mem_nhds h)] with _ e h
      exact D.phys_cold hz h (e.low h).1
    have n : v (D.y z) ≠ 0 := right_ne_zero_of_mul (c.scale.trans_ne hn)
    have m : Coord.IsMetricAt 2 (endPhys D.station.g) (D.y z) := by
      refine ⟨?_,s.mono (fun _ h => h.lorentz.isSymm.smul _),?_⟩
      · exact ((((EndAPI.smooth_v s.self_of_nhds.radius).pow 2).inv
          (pow_ne_zero 2 n)).smul s.self_of_nhds.cd).of_le (by decide)
      · rw [endPhys,Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ n))) s.self_of_nhds.lorentz.det_ne
    rw [Coord.ricci_congr q,m.ricci_pullback (c.cd_y.of_le (by decide)) c.det,
      Coord.pullback,s.self_of_nhds.ricci n,zero_pull]
  · have h := zero.trans_lt hz
    obtain ⟨c,s⟩ := e.self_of_nhds.low h
    have n : v (D.y z) = 0 := (mul_eq_zero.mp (c.scale.trans zero)).resolve_left c.pos.ne'
    have m : Coord.IsMetricAt 2 D.station.g (D.y z) :=
      ⟨s.self_of_nhds.cd.of_le (by decide),s.mono (fun _ h => h.lorentz.isSymm),s.self_of_nhds.lorentz.det_ne⟩
    have m' : Coord.IsMetricAt 2 D.hat z :=
      ⟨cd.of_le (by decide),e.mono (fun _ h => h.symm),sl.det_ne⟩
    rw [m'.conformal_weyl (m.pullback (c.cd_y.of_le (by decide)) c.det)
        (c.cd_r.of_le (by decide)) c.pos.ne'
        ((ho.eventually (gt_mem_nhds h)).mono fun _ h => D.hat_low hz h.le),
      m.weyl_pullback (c.cd_y.of_le (by decide)) c.det,
      s.self_of_nhds.weyl,n,zero_smul]
    have p : pull4 0 (jacmat D.y z) = 0 := by
      funext i j k l
      simp [pull4,eval4]
    rw [p,smul_zero]

end

lemma Ready.equations [EndAPI] [CurvatureAPI] [ConformalAPI] {D : Desk} {p : V 4}
    (h : D.Ready p) : Throughout p D.Equations := by
  intro z hz
  have hv := h.tracks z hz
  have sl := h.spot.vacuum.sliced.self_of_nhds
  have n := (h.spot.cd.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).eventually (by decide)
  filter_upwards [D.rz.pos,h.options.germ z hz,hv.cd,hz.ev n,
    hv.near.ev sl.eventually_symm] with _ hp e cd co s
  exact D.equations_at hp co.continuousAt cd (s e.self_of_nhds.symm) e

/-- Bringing the low part back to the sleeve. -/
lemma sleeve_hat [UIdx] {q : V 4}
    (hp : ∀ᶠ q in 𝓝 q, D.Plot q)
    (hc : D.Chart (D.sl.map q))
    (hz : 0 < D.ζ) (hl : D.c.Ω (D.sl.map q) ≤ D.ζ) :
    D.sl.factor q ^ 2 • Coord.pullback D.sl.map D.hat q = D.station.g q := by
  have inv : D.y ∘ D.sl.map =ᶠ[𝓝 q] id := hp.mono fun _ h => h.back
  have h := hp.self_of_nhds
  have r : D.r (D.sl.map q) = (D.sl.factor q)⁻¹ := by rw [Desk.r,h.back]
  rw [Coord.pullback,D.hat_low hz hl,dress,smul_pull,r,
    inv_pow,smul_inv_smul₀ (pow_ne_zero _ h.regular.pos.ne')]
  change Coord.pullback D.sl.map (Coord.pullback D.y D.station.g) q = _
  rw [←Coord.pullback_comp (hc.cd_y.differentiableAt (by decide))
    (h.regular.cd_map.differentiableAt (by decide)),
    (Coord.pullback_congr inv _).self_of_nhds, Coord.pullback_id]

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve
