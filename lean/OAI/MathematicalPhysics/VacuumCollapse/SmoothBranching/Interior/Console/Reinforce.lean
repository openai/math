module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.Quench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Kick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Mounting the interior station

First verify the wiring conditions of the console. This includes
the estimates via the abstract argument of Rack.

Then use the PB stability mechanism for the gauge of a scene with
arbitrary readings. Ward gives the constraint wave equation; stability
gives decay on the time slab in terms of acceleration defect on the
same slab. This gives both windowed Rewind and stationary Kick.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ha WJ EAlg EAlg.Reduced
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped RealArith

lemma mount {s : Setup} {P} (r : s.RightI ⊤ P) :
    ∃ o, Mounted ⟨s, P, o⟩ := by
  obtain ⟨p, hp, timed⟩ := r.timed
  let o := min (p / 4) (s.span / 64)
  have hs := r.periodic.span_pos
  refine ⟨o, ⟨⟨r.periodic, lt_min (by positivity) (by positivity), ?_, ?_⟩, r⟩⟩
  · change 32 * o < s.span
    rarith [hs, min_le_right (p / 4) (s.span / 64)]
  · exact timed.mono (show 4 * o ≤ p by rarith [min_le_left (p / 4) (s.span / 64)])

namespace Mounted

variable {d : Console} (h : d.Mounted)
include h

lemma pad : 0 < 4 * d.o := mul_pos (by norm_num) h.pos

lemma shape (δ) : Shape ⊤ (d.deck δ) :=
  ⟨⟨h.right.smooth, h.valid.paint_smooth δ ⊤⟩, ⟨_, h.pad, h.timed δ⟩, h.per.span_pos⟩

lemma initial : (d.deck 0).Periodic d.T :=
  h.valid.periodic h.span.symm h.per (fun _ => rfl)

private lemma shape₁ (δ) : Shape (⊤ + 1) (d.deck δ) :=
  (h.shape δ).of_le le_top

private lemma base : Profile ⊤ (d.deck 0).envBase :=
  (h.shape₁ 0).smooth.envBase

lemma stage : d.Stage where
  toMounted := h
  base_cd := h.base.cd
  base_bdd k := profile_bound h.per.pos (h.base.of_le le_top) h.initial.envBase
  act_cd m := ((h.shape₁ 0).act m).cd
  act_sub m n := by unfold act; rw [Ha.Scene.act_sub]; rfl
  act_smul t m := by unfold act; rw [Ha.Scene.act_smul]; rfl
  bound := by
    apply h.amp
    · exact fun i => ⟨(h.shape₁ 0).smooth.XWire i, h.initial.XWire i,
        (h.timed 0).XWire h.per.span_pos h.pad i⟩
    · exact fun i => ⟨(h.shape 0).smooth.CWire i, h.initial.CWire i, (h.timed 0).CWire i⟩
    · exact ⟨(h.shape₁ 0).smooth.scaleWire, h.initial.scaleWire,
        (h.timed 0).scaleWire h.per.span_pos h.pad⟩

variable (δ : ℤ → ℝ) (u : V 4 → V 10) (x : V 4)

omit h in
lemma setting_eq :
    d.setting δ u x = d.setup.localS.uncurry x +
      ((d.deck δ).actS (d.impulse δ u)).uncurry x :=
  orthodox.env_S (d.deck δ) (Ground.curry u) (x 0) (sp x)

omit h in
lemma stress_eq :
    (d.env δ u x).2.2.1 = ((d.deck δ).actStress (d.impulse δ u)).uncurry x :=
  orthodox.env_stress (d.deck δ) (Ground.curry u) (x 0) (sp x)

lemma setting_jet : (d.env δ u x).1 = j1 (d.setting δ u) x := by
  have g := orthodox.env_components (Ground.curry u) ((h.shape δ).of_le le_top) (x 0) (sp x)
  rw [show d.setting δ u = (d.setup.localS + (d.deck δ).actS (d.impulse δ u)).uncurry from
    funext (setting_eq δ u), ← Ground.uncurry_j1]
  exact congrArg Prod.fst g

lemma stress_off (he : ∀ y ∈ d.listens x, d.alarm δ u y = 0) :
    (d.env δ u x).2.2.1 = 0 := by
  by_cases a : d.OnAir x
  · rw [stress_eq, Ha.Scene.actStress_no_alloc _ _ h.right.no_alloc]
    rw [Ground.uncurry, Pi.neg_apply, Pi.neg_apply, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    exact smul_eq_zero_of_left (h.stage.suppress a he i) _
  · rw [(h.stage.idle a δ u).1]
    rfl

lemma scale_jet :
    (d.env δ u x).2.1 = (d.localEnv x).2.1 +
      d.reading δ u (SmoothBranching.cycle d.T (x 0)) • j1 d.roll.send.uncurry x := by
  rw [env_eq]
  change (d.localEnv x).2.1 + ((d.deck 0).act (d.impulse δ u) (x 0) (sp x)).2.1 = _
  rw [add_right_inj, Ha.Scene.act_components, ← Ground.uncurry_j1]
  change (d.impulse δ u).scale (d.cell (x 0)) • d.roll.send.j1.uncurry x = _
  by_cases z : d.roll.send.j1.uncurry x = 0
  · rw [z, smul_zero, smul_zero]
  have nz : d.roll.column (x 0) (sp x) ≠ 0 := fun e =>
    z (congrArg (fun v => v.2.1) e)
  have m := h.valid.column_cell nz
  rw [h.span] at m
  change d.cell (x 0) = d.roll.last (SmoothBranching.cycle d.T (x 0)) at m
  rw [h.scale, ite_eq_left m]

lemma outer (hx : rad (sp x) ∈ Icc 0.124 0.133) :
    d.setting δ u x = d.setup.localS.uncurry x ∧ (d.env δ u x).2.2.1 = 0 := by
  have nx : x ∉ d.setup.senders := by
    intro mem
    have lt : rad (sp x) < 0.120 := h.right.supp (.inr mem)
    exact (lt.trans (by norm_num)).not_ge hx.1
  have sx : sp x ∈ cube := by
    rw [cube, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans (hx.2.trans (by norm_num))
  rw [setting_eq, stress_eq]
  constructor
  · have z : ((d.deck δ).actX (d.impulse δ u)).uncurry x = 0 := by
      by_contra nz
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((d.deck δ).footprint_actX _ (mem_footprint sx nz))
      exact nx (mem_iUnion.mpr ⟨i, .inl (.inl hi)⟩)
    change _ + PDE.Ein.target (((d.deck δ).actX (d.impulse δ u)).uncurry x) = _
    rw [z, PDE.Ein.target_zero, add_zero]
  · by_contra nz
    rcases (d.deck δ).footprint_actStress _ (mem_footprint sx nz) with m | m
    · obtain ⟨i, hi⟩ := mem_iUnion.mp m
      exact nx (mem_iUnion.mpr ⟨i, .inl (.inr hi)⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp m
      exact nx (mem_iUnion.mpr ⟨i, .inr hi⟩)

lemma ports : d.Ports δ u x where
  idle a := h.stage.idle a δ u
  setting := h.setting_jet δ u x
  scale := h.scale_jet δ u x
  lam := orthodox.env_lam (d.deck δ) (Ground.curry u) (x 0) (sp x)
  outer := h.outer δ u x
  stress := h.stress_off δ u x
  congr := h.stage.congr δ

lemma cabinet : d.Cabinet where
  toMounted := h
  env δ u := h.base.add ((h.shape₁ δ).act (orthodox.signals (d.deck δ) u))
  denv _ u w := h.stage.act_cd (d.dimpulse u w)
  ports := h.ports
  cost := h.stage.cost

end Mounted

/-! ## Robust gauge propagation and Kick -/

namespace Mounted

variable {d : Console} (h : d.Mounted)
include h

private def normalized (d : Console) (δ : ℤ → ℝ) (u : V 4 → V 10) :=
  let v := Ground.curry u
  let s := d.deck δ
  (NC v (s.aux .c v (s.C v))).uncurry

private lemma flux_germ [WardAPI] (δ) {u : V 4 → V 10} (cd : ContDiff ℝ 3 u)
    {x} (good : Good (u x)) :
    normalized d δ u =ᶠ[𝓝 x] d.flux δ u := by
  obtain ⟨σ, sm, scale⟩ := h.cabinet.global_dell δ u
  let v := Ground.curry u
  let s := d.deck δ
  have eq : v.uncurry = u := Ground.uncurry_curry _
  filter_upwards [cd.continuous.continuousAt (isOpen_good.mem_nhds good)] with y gy
  have tint : s.Tint σ 0 v y :=
    { shape := (h.shape δ).of_le le_top
      cd := eq.symm ▸ cd.contDiffAt
      good := by rw [eq]; exact gy
      smooth := (sm.of_le (by norm_cast)).contDiffAt
      scale := .of_forall scale
      potential := .of_forall fun z => by rw [zero_mul]; exact (h.ports δ u z).lam }
  refine (tint.Cward_zero h.right.no_alloc).trans ?_
  let f := NE v (s.F v)
  change D (d.env δ u y, v.j1.uncurry y) (f.j1.uncurry y) = _
  have nf : f.uncurry = fun z => Matrix.mulVec (normE (u z)) (d.residual δ u z) := by
    conv_rhs => enter [z, 1, 1]; rw [← eq]
    rfl
  rw [Ground.uncurry_j1, Ground.uncurry_j1, nf, eq]
  rfl

omit h in
private lemma envelope {C β A t ε B : ℝ} (pC : 0 < C) (hβ : β < -2)
    (ht : 0 < t) (he : 0 ≤ ε) (pa : 0 < A) (pb : 0 < B) :
    C * (A * Real.exp (β * t) + B * ε) ≤ C * (A + B) * (Real.exp (-t) + ε) := by
  rw [mul_assoc, mul_add (A + B)]
  have r : β * t ≤ -t := by
    simpa using mul_le_mul_of_nonneg_right (show β ≤ -1 by rarith [hβ]) ht.le
  gcongr <;> rarith [pa, pb]

private lemma quench_of_kick [WardAPI] {n : ℕ} (hn : 3 ≤ n)
    {v : V 4 → V 10} {r A B L C β : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hβ : β < -2)
    (carry : ∀ δ u, d.Mild n v u δ r →
      d.Guarded n v 200 A B L δ u r ∧ (d.deck δ).Kick (Ground.curry u) d.T C β) :
    d.Quench n 201 v r (C * (A + B)) := by
  intro δ u mild R hR m x ht hx ε he err
  have rr : R ≤ 0.133 := by rcases hR with rfl | rfl <;> norm_num
  obtain ⟨guard, kick⟩ := carry _ _ mild
  let f := Ground.curry u
  let s := d.deck δ
  let w := s.C f
  have cd : ContDiff ℝ 3 u := (profile_cd mild.reg).of_le (by exact_mod_cast hn)
  have slot : d.alarm δ u x = (w.j1 (x 0) (sp x)).1 := by
    change w.uncurry x = (w.j1.uncurry x).1
    rw [Ground.uncurry_j1]
    rfl
  rw [slot, ← neg_sub]
  refine (norm_fst_le _).trans ((kick .c w hR ht ?_ ?_ (.inr ?_) _ hx).trans
    (envelope hC hβ (sub_pos.mpr ht) he hA hB))
  · exact fun _ _ hz => (guard.gauge (hz.trans rr)).1
  · intro y hy
    have hm : Foot (tx (m * d.T) y) := by unfold Foot; simpa using hy.trans rr
    exact ((guard.gauge hm).of_le (by decide)).2
  · intro z hz rz
    have hm : Foot z := rz.trans rr
    change jnorm 100 (normalized d δ u) z ≤ _
    rw [jnorm_congr (h.flux_germ δ cd (guard.good hm))]
    exact ((guard.ward hm).of_le (by decide)).2.trans
      (mul_le_mul_of_nonneg_left (err z ⟨hz, rz⟩) hB.le)

open scoped ENat

variable {k : ℕ∞} {v : Ground (V 10)} (hall : HallI d.setup v k d.T)
    (high : 1000000 ≤ k)
include hall high

lemma rest : d.Rest 500000 v.uncurry where
  toTiming := h.toTiming
  reg := by rw [Ground.curry_uncurry]; exact hall.profile.of_le (le_trans (by decide) high)
  per_time := by rw [Ground.curry_uncurry]; exact hall.periodic
  good hx := hall.good _ _ hx

section
variable [WardAPI] [SiegeAPI] {θ : Turf} (ok : θ.Valid)
    (armor : ArmorI θ d.setup v d.T)
include ok armor

lemma quench :
    ∃ r > 0, ∃ A > 0, d.Quench 500000 201 v.uncurry r A := by
  obtain ⟨δ, pδ, C, pC, β, hβ, _, move⟩ := hall.kick high armor ok
  obtain ⟨A, pA, B, pB, L, pL, a, pa, guard⟩ :=
    h.stage.guarded (h.rest hall high) (k := 200) (by decide)
  let r := min a (min δ (δ / L))
  have ra : r ≤ a := min_le_left _ _
  have rd : r ≤ δ := le_trans (min_le_right _ _) (min_le_left _ _)
  have lip : L * r ≤ δ := (le_div_iff₀' pL).mp <|
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨r, by unfold r; positivity, C * (A + B), by positivity,
    h.quench_of_kick (L := L) (by decide) pA pB pC hβ fun bias u mild => ?_⟩
  have gd := guard ra mild
  refine ⟨gd, move _ _ rfl mild.reg ((h.cabinet.env ..).of_le le_top) ?_ ?_⟩
  · intro z
    change jnorm _ ((Ground.curry u).uncurry - v.uncurry) z ≤ _
    rw [Ground.uncurry_curry]
    exact (mild.close z).trans rd
  · intro z
    have bd := gd.lip z
    unfold calm at bd
    rw [Ground.curry_uncurry] at bd
    exact bd.trans lip

lemma rewind : ∃ r > 0, ∃ A, d.Rewind 500000 201 v.uncurry r A := by
  obtain ⟨r, pr, A, _, q⟩ := h.quench hall high ok armor
  obtain ⟨s, ps, w⟩ := q.rewind h.stage (h.rest hall high) pr
  exact ⟨s, ps, A, w⟩

end

lemma environment (j : ℕ) :
    ∃ δ > 0, ∃ B > 0, ∀ u, Profile 500000 u →
      (∀ z, jnorm 500000 (u.uncurry - v.uncurry) z ≤ δ) →
      ∀ z, jnorm j (d.setup.shrink.env u).uncurry z ≤ B := by
  obtain ⟨_, _, B, bp, _, _, a, pa, cond⟩ :=
    h.stage.condition (h.rest hall high) (by decide) j
  refine ⟨a, pa, B, zero_lt_one.trans_le bp, fun u cd cl z => ?_⟩
  have m : d.Mild 500000 v.uncurry u.uncurry (d.tune u.uncurry) a :=
    ⟨by rw [Ground.curry_uncurry]; exact cd, cl, fun _ => by rw [read_tune, abs_zero]; exact pa.le⟩
  have bd := (cond le_rfl m).env z
  rw [h.env_tune, calm, Ground.curry_uncurry] at bd
  exact bd

end Mounted

open scoped ENat

lemma install {west : Setup} {v : Ground (V 10)} {k : ℕ∞} {P}
    (hall : HallI west v k P) (smooth : west.Smooth ⊤) :
    ∃ o, Mounted ⟨west, P, o⟩ := mount {hall.setup with smooth}

theorem kick [WardAPI] [SiegeAPI] : KickAPI where
  stationary {θ west v k P} ok hall armor high sm _ := by
    obtain ⟨o, h⟩ := install hall sm
    obtain ⟨r, rp, A, ap, q⟩ := h.quench hall (le_trans (by decide) high) ok armor
    refine ⟨r, rp, A, ap, fun u cd cl ε he err t x hx => ?_⟩
    have e : Ground.curry u.uncurry = u := Ground.curry_uncurry _
    have hf : Foot (tx t x) := by unfold Foot; simpa [ki] using hx
    have bd := q.stationary h.toTiming (u := u.uncurry) (by rw [e]; exact cd) cl
      he (fun _ hz => by rw [e]; exact err _ hz) hf
    rw [e, Ground.uncurry_tx] at bd
    exact bd
  env hall high sm _ j := by
    obtain ⟨_, h⟩ := install hall sm
    exact h.environment hall (le_trans (by decide) high) j

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Console.kick

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console
