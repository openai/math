module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Motor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# Ports: containment inside

Hi1–2. We give:
* the local legacy property for the unstable projection here, thanks
  to the finite lifetime past margins (using `RoofProof` and `Life`),
* manifestations of the support property on modes and on drives,
* a pulse construction testing smooth acceleration responses, before
  or after unstable projection.

Includes reductions with sensors present; in particular we check
smoothness of the pulse input in this case (base coefficients need
not be smooth globally).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Scope
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.Geometry Life
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

variable [Cal.SiteCore]

namespace Hut

variable (h : b.Hut)
include h

lemma locus : b.τ.setup.locus ⊆ b.inside := h.hem.laid.inside

lemma sensor : b.τ.setup.sensors ⊆ b.inside := fun _ hx => h.locus (.inl hx)

lemma tip (t : ℝ) : b.τ.tip.tip t ∈ b.closedInside := by
  change b.sheet.gap (tx t ((b.τ.slots t).frame.X 0)) ≤ 0
  rw [← h.red, h.gap_red]

lemma ward : ∃ ε, Ward b.τ ε b.inside univ := by
  obtain ⟨ε, he, roomy⟩ := h.roomy
  refine ⟨_, ⟨he, roomy, ?_, ?_⟩, fun _ hx _ => subset_closure (h.sensor hx), ?_⟩
  · rw [h.closure_inside]
    exact fun _ hx _ => ⟨rad_nonneg _, (h.radius hx).le.trans (by norm_num)⟩
  · rw [h.closure_inside]
    exact fun x hx _ => h.step x hx
  · intro t _
    rw [h.closure_inside]
    exact h.tip _

lemma shift_closed (k : ℤ) (x) : x + tx (k*b.P) 0 ∈ b.closedInside ↔ x ∈ b.closedInside := by
  simp only [closedInside, mem_ofPred, h.shift_gap]

lemma shore_le : shore b.inside 0 ⊆ shore b.inside b.P := by
  simp only [shore, h.closure_inside]
  intro x hx
  simpa only [mem_ofPred, Int.cast_one, one_mul, ← tx_add, zero_add, add_zero] using
    (h.shift_closed 1 (tx 0 x)).mpr hx

lemma lifetime [Cal.HeaderFace] [Sheet.BasinAPI] : Lifetime b.τ b.inside :=
  fun _ ho hs => ((eventually_gt_atTop 0).and
    (h.catch_eventually _ ho (fun _ hx => hs hx))).exists

end Hut

variable [Cusp.Engine] [Tracks]

namespace Pod

variable (p : b.Pod) {a : Song e.θ}
include p

lemma clear : Clear b.τ := ⟨p.basic, p.k_zero⟩

section
variable [StateAPI] [Green.Cold] [Green.Dichotomy]

lemma emb_get {x} (hx : (stGauge e.θ e.θ.mid).mem x) :
    b.f.emb (b.f.get x) = b.τ.proj b.r x :=
  (p.deck.proj (mem_st_down hx (by unfold Turf.mid Turf.readLevel; linarith))).symm

variable [Cal.HeaderFace] [Sheet.BasinAPI] [LifeAPI]

lemma next (ha : b.τ.Plays a) (ha' : b.τ.Plays (Song.shift b.P 1 a))
    (tp : a.tape = 0) (rt : a.rates = 0)
    (off : ∀ x ∈ b.closedInside, x 0 ∈ Icc 0 b.P → a.force.uncurry x = 0) :
    b.f.get (b.τ.slice 0 (Song.shift b.P 1 a)) = b.A (b.f.get (b.τ.slice 0 a)) := by
  have hy := ha'.2
  rw [p.ready.slice_shift ha.1 (by rw [tp]; exact .zero),
    Int.cast_one, one_mul, zero_add] at hy ⊢
  apply p.deck.inj
  rw [p.emb_get hy, p.deck.frames.action, p.emb_get ha.2]
  rw [← p.hut.closure_inside] at off
  obtain ⟨_, w⟩ := p.hut.ward
  exact Life.projection p.clear p.ready p.deck.rate p.deck.gap w p.hut.lifetime p.hut.shore_le
    (p.ready.short ha.1) ⟨rt, tp, off⟩ ha.2 hy

lemma get_zero {x} (hx : (stGauge e.θ e.θ.mid).mem x) (hb : Blank b.inside 0 x) :
    b.f.get x = 0 := by
  apply p.deck.inj
  rw [p.emb_get hx, map_zero]
  obtain ⟨_, w⟩ := p.hut.ward
  exact LifeAPI.annihilate p.clear p.ready p.deck.rate p.deck.gap w p.hut.lifetime hx hb
end

lemma early (t : ℝ) : ∃ s < t, b.τ.Start true s :=
  let ⟨_, hk⟩ := exists_int_lt (t / b.P)
  ⟨_, (lt_div_iff₀ p.pos).mp hk, p.ready.start _⟩

variable [LifeAPI] [LawAPI] {t : ℝ}

lemma blank (ha : b.τ.Flows a) (rt : a.rates = 0) (tp : a.tape = 0)
    (slots : a.slots t = 0) {U : Set ℝ} (op : IsOpen U) (ht : t ∈ U)
    (zero : ∀ x ∈ b.inside, x 0 ∈ U → a.u.uncurry x = 0) :
    Blank b.inside t (b.τ.slice t a) := by
  have lo : 1 ≤ Cusp.buffer e.θ := by
    unfold Cusp.buffer Cusp.N
    upar at p.valid.tower
  have hi : Cusp.buffer e.θ ≤ e.θ.xt / 100 := by
    unfold Cusp.buffer Cusp.N Turf.xt
    upar at p.valid.tower
  have cd : ContDiff ℝ (Cusp.buffer e.θ) a.u.uncurry := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rw [← tx_sp x]
    exact (ha.tune p.basic).smooth.of_le hi _ trivial _
  have jet {x} (hx : x ∈ closure b.inside) (hx' : x 0 = t) :
      jnorm (Cusp.buffer e.θ) a.u.uncurry x = 0 := by
    have o : IsOpen {y : V 4 | y 0 ∈ U} := op.preimage (continuous_apply _)
    refine EqOn.closure (g := fun _ => 0) ?_ cd.continuous_jnorm continuous_const
      (o.inter_closure ⟨show x 0 ∈ U from hx'.symm ▸ ht, hx⟩)
    intro y hy
    rw [jnorm_congr (g := 0) (((o.inter p.geom.inside_open).eventually_mem hy).mono
      fun z hz => zero z hz.2 hz.1), jnorm_zero_fun]
  obtain ⟨s, st, start⟩ := p.early t
  have bare := LifeAPI.bare p.clear st start
    (p.ready.restrict ha (subset_univ _) .univ start.stage) rt tp ⟨st.le, le_rfl⟩ slots
    (jet (p.hut.closure_inside.symm ▸ p.hut.tip _) rfl)
  unfold Blank
  rw [bare.pair, LawAPI.slice_slots]
  refine ⟨slots, fun x hx => ?_⟩
  have val : a.u.uncurry (tx t x) = 0 :=
    norm_le_zero_iff.mp ((norm_le_jnorm ..).trans (jet hx rfl).le)
  have der : fderiv ℝ a.u.uncurry (tx t x) = 0 :=
    norm_le_zero_iff.mp ((fderiv_le_jnorm lo).trans (jet hx rfl).le)
  rw [Ground.fst_pair, Ground.snd_pair, ← a.u.uncurry_tx, ← a.u.dt.uncurry_tx,
    Ground.dt_eq_fderiv (cd.differentiable (by exact_mod_cast Nat.ne_zero_of_lt lo) _), der]
  exact ⟨val, rfl⟩

/-- Local propagation inside, from silence early. -/
lemma silent (ha : b.τ.Flows a) (rt : a.rates = 0) (tp : a.tape = 0)
    (off : ∀ x ∈ b.closedInside, x 0 ≤ t → a.force.uncurry x = 0)
    (past : ∃ c, ∀ s, s ≤ c → a.u s = 0 ∧ a.slots s = 0) :
    Blank b.inside t (b.τ.slice t a) ∧ a.slots t = 0 ∧
      ∀ x ∈ b.closedInside, x 0 = t → a.u.uncurry x = 0 := by
  obtain ⟨c, hc⟩ := past
  obtain ⟨s, hs, start⟩ := p.early (min c t)
  obtain ⟨sc, st⟩ := lt_min_iff.mp hs
  obtain ⟨_, w⟩ := p.hut.ward
  have ward := w.mono (subset_univ (Icc s t))
  rw [← p.hut.closure_inside] at off ⊢
  have q := LifeAPI.silence p.clear st start ward.toYard (fun _ => ward.hears) ward.sees
    (p.ready.restrict ha (subset_univ _) .univ start.stage)
    ⟨rt, tp, fun x hx ht => off x hx ht.2⟩
    (p.blank ha rt tp (hc _ sc.le).2 isOpen_Iio sc
      (fun x _ (h : x 0 < c) => congrFun (hc _ h.le).1 _))
  have ht := right_mem_Icc.mpr st.le
  refine ⟨q.blank _ ht, (q.bare _ ht).slots, fun x hx e => ?_⟩
  exact congrArg Prod.fst (q.jet x hx (e.symm ▸ ht))

end Pod

namespace Played

omit [Cal.SiteCore] [Cusp.Engine]

variable {f : Ground G} {a : Song e.θ}

lemma rates (h : b.Played f a) : a.rates = 0 := congrArg Drive.rates h.drive
lemma tape (h : b.Played f a) : a.tape = 0 := congrArg Drive.tape h.drive
lemma force (h : b.Played f a) : a.force = f := congrArg Drive.force h.drive

end Played

variable [LifeAPI] [LawAPI]
variable {a : Song e.θ} {f : Ground G} {t : ℝ} {z : Sky}

namespace Pod

variable (p : b.Pod) (m : b.Macros)
include p m

lemma ret_quiet (hf : RetForce f)
    (off : ∀ x ∈ b.closedInside, x 0 ≤ t → f.uncurry x = 0) :
    Blank b.inside t (b.τ.slice t (b.ret f)) ∧ (b.ret f).slots t = 0 ∧
      ∀ x ∈ b.closedInside, x 0 = t → (b.ret f).u.uncurry x = 0 := by
  have r := m.ret hf
  exact p.silent r.plays.1 r.rates r.tape (by rw [r.force]; exact off)
    ⟨_, m.ret_zero hf hf.2.choose_spec⟩

lemma read_off [Sky.ReadAPI] (hf : RetForce f)
    (hz : z ∈ b.recv) (off : ∀ x ∈ b.closedInside, x 0 ≤ z.t → f.uncurry x = 0) :
    b.read (b.ret f) z = 0 := by
  have q {u} (h : u ≤ z.t) := p.ret_quiet m hf (t := u)
    (fun _ hx hu => off _ hx (hu.trans h))
  rw [← show b.read 0 z = 0 by rw [map_zero]; rfl]
  exact (((m.ret hf).reads hz).congr (c := 0)
    (fun u hu => (q hu).2.2 _ (p.past_heart hz hu).1 rfl)
    ((eventually_le_atBot z.t).mono fun _ hu => (q hu).2.1)).2.symm

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Sheet.BasinAPI]

lemma ret_before (hf : RetForce f)
    (off : ∀ x ∈ b.closedInside, x 0 ≤ 0 → f.uncurry x = 0) :
    b.f.get (b.τ.slice 0 (b.ret f)) = 0 :=
  p.get_zero (m.ret hf).plays.2 (p.ret_quiet m hf off).1

lemma detect {v} (quiet : EqOn (b.mode v).u.uncurry 0 b.inside) (slots : (b.mode v).slots = 0) :
    v = 0 := by
  have r := m.mode v
  have h := p.get_zero r.plays.2 (p.blank r.plays.1 r.rates r.tape
    (congrFun slots _) isOpen_univ trivial (fun _ hx _ => quiet hx))
  rwa [m.mode_slice, p.deck.frames.left] at h

/-- No unstable output for brief pulses that leave no response inside
in the future. -/
lemma leaves_nothing (hf : Brief f)
    (slots : ∀ s, t < s → (b.ret f).slots s = 0)
    (field : ∀ x ∈ b.closedInside, t < x 0 → (b.ret f).u.uncurry x = 0) :
    b.B f = 0 := by
  obtain ⟨s, hs⟩ := hf.2.2
  obtain ⟨k, hk⟩ := exists_int_gt (max s t / b.P)
  obtain ⟨h₀, h₁⟩ := max_lt_iff.mp ((div_lt_iff₀ p.pos).mp hk)
  apply (b.A ^ k).injective
  rw [← m.B_shift hf, map_zero, m.B_future (hf.shift _)
    ((hs.shift _).mono (sub_nonpos.mpr h₀.le))]
  have r := m.ret (hf.shift (k * b.P)).ret
  apply p.get_zero r.plays.2
  refine p.blank r.plays.1 r.rates r.tape ?_ isOpen_Ioi
    (show t - k * b.P < 0 from sub_neg.mpr h₁) ?_
  · rw [← m.ret_shift hf.ret]
    exact slots (0+k*b.P) (by rwa [zero_add])
  · intro x hx ht
    have g := field _ ((p.hut.shift_closed k x).mpr (p.geom.inside_heart hx).1)
      (sub_lt_iff_lt_add.mp ht)
    simp only [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero] at g
    rw [← m.ret_shift hf.ret]
    exact g

lemma B_zero (hf : Brief f) (off : EqOn f.uncurry 0 b.closedInside) :
    b.B f = 0 :=
  let h t := p.ret_quiet m hf.ret (t := t) (fun _ hx _ => off hx)
  p.leaves_nothing m hf (t := 0) (fun s _ => (h s).2.1)
    (fun _ hx _ => (h _).2.2 _ hx rfl)

end Pod

/-! ## Pulse localization -/

namespace Hut

omit [Cusp.Engine] [Tracks] [LifeAPI] [LawAPI]

lemma ki (h : b.Hut) {x} (hx : x ∈ b.closedInside) : sp x ∈ Ha.ki :=
  (h.radius hx).le.trans (by norm_num)

lemma compact (h : b.Hut) (s t : ℝ) :
    IsCompact (b.closedInside ∩ {x | x 0 ∈ Icc s t}) := by
  apply (isCompact_closedBall (0 : V 4) (max (max (-s) t) 0.12)).of_isClosed_subset
    (h.closedInside_closed.inter (isClosed_Icc.preimage (continuous_apply _)))
  rintro x ⟨hx, (ht : x 0 ∈ Icc s t)⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp x, norm_tx, Real.norm_eq_abs]
  exact max_le_max (abs_le'.mpr ⟨ht.2.trans (le_max_right ..),
    (neg_le_neg ht.1).trans (le_max_left ..)⟩) ((norm_le_rad _).trans (h.radius hx).le)

end Hut

namespace Pod

variable (p : b.Pod)
include p

omit [LawAPI] in
/-- No free fields inside. This formulation doesn't require slot data
or fit across the outer rim. -/
lemma wave_zero {v : Ground G} {k} (high : 1000 ≤ k) (reg : v.Class (k+1) univ)
    (zero : EqOn (b.τ.linF true v).uncurry 0 b.closedInside)
    (past : ∃ c, Past c v) {x} (hx : x ∈ b.closedInside) :
    jnorm k v.uncurry x = 0 := by
  obtain ⟨c, hc⟩ := past
  let t := x 0
  obtain ⟨s, hs, start⟩ := p.early (min c t)
  obtain ⟨sc, st⟩ := lt_min_iff.mp hs
  have ap : Local .base b.τ true b.inside (Icc s t) (k+1) v := by
    have cont : Continuous (jnorm (k+1) v.uncurry) := continuous_iff_continuousAt.mpr (by
      intro y; rw [← tx_sp y]; exact (reg _ trivial _).continuousAt_jnorm)
    obtain ⟨C, hC⟩ := (p.hut.compact s t).exists_bound_of_continuousOn cont.continuousOn
    refine ⟨.of_forall (reg.mono (subset_univ _)), fun y hy ht =>
      Budget.base.of_bound (bound_one_iff.mpr ⟨C, ?_⟩), fun y hy _ => ?_⟩
    · rw [p.hut.closure_inside] at hy
      filter_upwards [hy, ht] with i hy ht using hC _ ⟨hy, ht⟩
    · rw [p.hut.closure_inside] at hy
      apply Budget.strict_base.mpr
      apply near_zero_iff.mp
      apply tendsto_const_nhds.congr'
      filter_upwards [hy] with i h
      rw [zero h]
      exact norm_zero.symm
  have ic : PairZero b.inside s (v.pair s) := by
    intro y _
    have eq : (fun u => v u y) =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds sc).mono fun u hu => congrFun (hc _ hu.le) _
    refine ⟨eq.self_of_nhds, ?_⟩
    rw [Ground.snd_pair, Ground.dt_apply, eq.deriv_eq, deriv_const]
  obtain ⟨_, w⟩ := p.hut.ward
  have ward := w.mono (subset_univ (Icc s t))
  rw [← p.hut.closure_inside] at hx
  have tiny := (LifeAPI.license p.clear _).wave st (.of_forall start) (.of_forall ward.toYard)
    (fun _ => .of_forall ward.hears) (high.trans (Nat.le_succ k)) ap
    (TinyPair.of_zero _ (.of_forall ic)) x (.of_forall hx) (.of_forall ⟨st.le, le_rfl⟩)
  exact tendsto_nhds_unique tendsto_const_nhds (near_zero_iff.mpr tiny.strict)

end Pod

/-- The hypotheses on a pulse before applying the response theory. -/
structure Flash (b : Scope e n) (v f : Ground G) : Prop where
  brief : Brief v
  tip : ∀ t, v.uncurry =ᶠ[𝓝 (b.τ.tip.tip t)] 0
  drive : b.τ.linF true v = f
  force : Brief f
  linear : ∀ w : Ground G, w.Class 2 univ →
    b.τ.linF true (w - v) = b.τ.linF true w - b.τ.linF true v

namespace Pod

variable (p : b.Pod) (m : b.Macros) {v : Ground G}
include p m

lemma flash_response (h : b.Flash v f) :
    EqOn (b.ret f).u.uncurry v.uncurry b.closedInside ∧ (b.ret f).slots = 0 := by
  obtain ⟨d, hd⟩ := h.brief.ret.2
  obtain ⟨c, hc⟩ := h.force.ret.2
  have halt := m.ret_zero h.force.ret hc
  let w := (b.ret f).u
  have r := m.ret h.force.ret
  have low : 1000 ≤ Cusp.buffer e.θ := by
    unfold Cusp.buffer Cusp.N; upar at p.valid.tower
  have high : Cusp.buffer e.θ + 1 ≤ e.θ.xt / 100 := by
    unfold Cusp.buffer Cusp.N Turf.xt; upar at p.valid.tower
  have tune := r.plays.1.tune p.basic
  have jet {x} (hx : x ∈ b.closedInside) :
      jnorm (Cusp.buffer e.θ) (w-v).uncurry x = 0 := by
    apply p.wave_zero low ((tune.smooth.of_le high).sub ((h.brief.1.of_le le_top).class)) _ _ hx
    · rw [h.linear _ (tune.smooth.of_le (by omega)), h.drive]
      intro y hy
      apply sub_eq_zero.mpr
      conv_rhs => rw [← r.force]
      exact tune.eqn _ trivial (p.hut.ki hy)
    · refine ⟨min c d, fun s hs => ?_⟩
      rw [Pi.sub_apply, hd s (le_min_iff.mp hs).2, sub_zero]
      exact (halt _ (le_min_iff.mp hs).1).1
  refine ⟨fun x hx => sub_eq_zero.mp (norm_le_zero_iff.mp
    ((norm_le_jnorm _ (w-v).uncurry x).trans (jet hx).le)), funext fun t => ?_⟩
  obtain ⟨s, hs, start⟩ := p.early (min c t)
  obtain ⟨sc, st⟩ := lt_min_iff.mp hs
  refine (LifeAPI.tail p.clear st start
    (p.ready.restrict r.plays.1 (subset_univ _) .univ start.stage)
    r.rates r.tape (halt _ sc.le).2 ?_ t ⟨st.le, le_rfl⟩).slots
  intro u _
  rw [← jet (p.hut.tip u)]
  apply jnorm_congr
  filter_upwards [h.tip u] with y hy
  change w.uncurry y = w.uncurry y - v.uncurry y
  rw [hy, Pi.zero_apply, sub_zero]

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Sheet.BasinAPI]

lemma flash_zero (h : b.Flash v f) : b.B f = 0 := by
  obtain ⟨eq, sl⟩ := p.flash_response m h
  obtain ⟨t, ht⟩ := h.brief.2.2
  exact p.leaves_nothing m h.force (t := t) (fun s _ => congrFun sl s)
    (fun _ hx hs => (eq hx).trans (congrFun (ht _ hs.le) _))

end Pod

end Scope
end

section
namespace Scope
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg MeasureTheory Branching.Ha SmoothBranching.Ha
open scoped ContDiff SmoothBranching.FastInstances

local notation "G" => Ten ℝ

/-! ## Extending tests -/

/-- A soft spatial stencil; we can then repeat. -/
structure Bib where
  χ : V 4 → ℝ
  cd : ContDiff ℝ ∞ χ
  one {x} : rad (sp x) ≤ 0.2 → χ x = 1
  zero {x} : 0.3 ≤ rad (sp x) → χ x = 0

namespace Bib

open SmoothBranching.PDE hiding cube

lemma exists_bib : Nonempty Bib := by
  have c : Continuous fun x : V 4 => rad (sp x) :=
    continuous_rad.comp (by unfold sp; fun_prop)
  obtain ⟨χ, cd, _, eq, zr⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_le c (continuous_const (y := 0.2)))
    (isClosed_le (continuous_const (y := 0.3)) c)
    (Set.disjoint_left.mpr fun _ h k => (show ¬ (0.3:ℝ) ≤ 0.2 by norm_num) (le_trans k h))
  exact ⟨χ, cd, fun h => subset_of_mem_nhdsSet eq h, fun h => subset_of_mem_nhdsSet zr h⟩

variable (w : Bib)

def repeatTest (h : V 4 → G) : Ground G :=
  fun t x => periodize4 (fun y => w.χ y • h y) (tx t x)

variable {h : V 4 → G} {U : Set (V 4)} {x : V 4}

lemma repeat_val (h) (x) : (w.repeatTest h).uncurry x =
    periodize4 (fun y => w.χ y • h y) x := by
  rw [Ground.uncurry_apply, repeatTest, tx_sp]

lemma off (h) (hx : 0.3 ≤ torRad (sp x)) : (w.repeatTest h).uncurry x = 0 := by
  rw [w.repeat_val, periodize4]
  rw [w.zero, zero_smul]
  rw [sp_reduce4]
  obtain ⟨m, hm⟩ := exists_reduce (sp x)
  rw [hm]
  exact hx.trans (torRad_min _ _)

lemma germ (h) (hx : sp x ∈ Ha.cube) :
    (w.repeatTest h).uncurry =ᶠ[𝓝 x] fun y => w.χ y • h y := by
  by_cases hh : ‖sp x‖ < 1/2
  · have c : Continuous fun y : V 4 => ‖sp y‖ := by unfold sp; fun_prop
    filter_upwards [(isOpen_lt c continuous_const).eventually_mem hh] with y hy
    rw [w.repeat_val, periodize4_eq _ hy]
  · have c : Continuous fun y : V 4 => torRad (sp y) :=
      continuous_torRad.comp (by unfold sp; fun_prop)
    have lt : 0.3 < torRad (sp x) := by
      rw [torRad_eq hx]
      exact lt_of_lt_of_le (by norm_num) ((not_lt.mp hh).trans (norm_le_rad _))
    filter_upwards [(isOpen_lt continuous_const c).eventually_mem lt] with y hy
    have le := (show 0.3 < torRad (sp y) from hy).le
    rw [w.off _ le, w.zero (le.trans (torRad_le _)), zero_smul]

lemma here (h) (hx : sp x ∈ ki) :
    (w.repeatTest h).uncurry =ᶠ[𝓝 x] h := by
  have lt : rad (sp x) < 0.2 := (show rad (sp x) ≤ 0.133 from hx).trans_lt (by norm_num)
  have c : Continuous fun y : V 4 => rad (sp y) := continuous_rad.comp (by unfold sp; fun_prop)
  filter_upwards [w.germ h (ki_cube hx), (isOpen_lt c continuous_const).eventually_mem lt]
    with y eq hy
  rw [eq, w.one (le_of_lt hy), one_smul]

lemma profile (ht : Test h U) : Profile ⊤ (w.repeatTest h) := by
  refine ⟨?_, fun t => perOn_periodize4 (I := univ) _ t trivial⟩
  rw [funext (w.repeat_val h)]
  apply contDiff_periodize4 (w.cd.smul ht.cd) (show 0.3 < (1:ℝ)/2 by norm_num) (a := 0)
  intro x hx
  change w.χ x • h x = _
  rw [w.zero (hx.le.trans (norm_le_rad _)), zero_smul]

lemma footprint_sub (ht : Test h U) : footprint (w.repeatTest h) ⊆ U := by
  rintro x ⟨hx, cu⟩
  apply ht.support
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _) hx
  filter_upwards [w.germ h cu, notMem_tsupport_iff_eventuallyEq.mp hn] with y e hy
  rw [e, hy, Pi.zero_apply, smul_zero]

lemma at_time {t} (ht : ∀ x ∈ tsupport h, x 0 ≠ t) : w.repeatTest h t = 0 := by
  funext y
  have zr : h (reduce4 (tx t y)) = 0 := by
    by_contra hn
    exact ht _ (subset_tsupport _ hn) rfl
  rw [repeatTest, periodize4, zr, smul_zero]
  rfl

lemma times {C} (ht : ∀ x ∈ tsupport h, |x 0| < C) :
    Past (-C) (w.repeatTest h) ∧ Future C (w.repeatTest h) :=
  ⟨fun _ le => w.at_time (fun x hx e => (abs_lt.mp (ht x hx)).1.not_ge (e.trans_le le)),
    fun _ le => w.at_time (fun x hx e => (abs_lt.mp (ht x hx)).2.not_ge (le.trans_eq e.symm))⟩

lemma brief (ht : Test h U) : Brief (w.repeatTest h) := by
  obtain ⟨C, hC⟩ := ht.compact.exists_bound_of_continuousOn
    (continuous_apply 0).continuousOn
  obtain ⟨p, f⟩ := w.times (fun x hx => lt_add_of_le_of_pos (hC x hx) zero_lt_one)
  exact ⟨w.profile ht, ⟨_, p⟩, _, f⟩

open Branching.Micro SmoothBranching.Micro

lemma tame {β} {H : Hy (V 4 → G)} {K} (hc : IsCompact K)
    (ht : Ev (Test H K))
    (hj : ∀ y : Hy (V 4), AllJetAt β 1 H y) :
    TameBrief β (w.repeatTest H) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
  have t := ht.mono fun h => w.times
    (fun x hx => lt_add_of_le_of_pos (hC x (h.support hx)) zero_lt_one)
  refine ⟨⟨ht.mono w.profile, ⟨_, t.mono fun h => h.1⟩, fun x hx => ?_⟩, _, t.mono fun h => h.2⟩
  let k : Hy (Λ 3) := (cube_shift (sp x)).choose
  let y : Hy (V 4) := tx 0 (grid k) + x
  have cu : Ev (sp y ∈ Ha.cube) := .of_forall (by
    intro i
    rw [show y = tx 0 (grid k) + x from rfl, sp_add, sp_tx, add_comm]
    exact (cube_shift (sp x)).choose_spec)
  obtain ⟨M, hM⟩ := bound_one_iff.mp hx
  have ch : AllJetAt β 1 w.χ y := by
    refine .of_compact (isCompact_closedBall 0 (max M (1/2)))
      (fun _ _ => w.cd.contDiffAt) ?_
    filter_upwards [hM, cu] with i hM cu
    rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp y, norm_tx]
    apply max_le_max _ (mem_cube.mp cu)
    simpa only [y, Pi.add_apply, tx_zero, zero_add, Real.norm_eq_abs]
  have j := ch.smul (hj y)
  simp only [one_mul] at j
  have r : AllJetAt β 1 (w.repeatTest H).uncurry y :=
    j.congr (cu.mono fun h => w.germ H h)
  refine (r.comp_add_left _).congr ?_
  filter_upwards [ht] with i h
  refine Eventually.of_forall fun z => ?_
  simp only [Ground.uncurry_apply, sp_add, sp_tx, Pi.add_apply, tx_zero, zero_add]
  rw [add_comm]
  exact ((w.profile h).per _ _ _).symm

end Bib

/-! ## In the warm region -/

open Branching.WJ SmoothBranching.WJ
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {x : V 4}

abbrev weather (b : Scope e n) := b.τ.scene.env b.τ.u
abbrev datum (b : Scope e n) := b.τ.scene.state b.τ.u
abbrev measureEnv (b : Scope e n) := b.τ.scene.denv b.τ.u
abbrev duty (b : Scope e n) := orthodox.duty b.τ.scene b.τ.u
abbrev delay (b : Scope e n) := b.τ.scene.delay b.τ.u
abbrev pushF (b : Scope e n) := b.τ.scene.dF b.τ.u
abbrev pushC (b : Scope e n) := b.τ.scene.dC b.τ.u

lemma warm_ki (hx : x ∈ b.warm) : sp x ∈ ki := hx.2.1.le.trans (by norm_num)
lemma warm_sm (hx : x ∈ b.warm) : Sm b.τ.u.uncurry x := hx.2.2.2

variable [Cal.SiteCore] [Cusp.Engine] [Tracks]

namespace Pod

variable (p : b.Pod)
include p

lemma shape (k : ℕ∞) : Shape k b.τ.scene := by
  rw [p.basic.shrink]
  exact p.hut.right.shape.of_le le_top

lemma sensors : b.τ.scene.sensors ⊆ b.warm := by
  rw [p.basic.shrink, Setup.shrink_sensors]
  exact fun _ h => p.hut.warm (p.hut.inside_heart (p.hut.sensor h))

lemma senders : b.τ.scene.senders ⊆ b.warm := by
  rw [p.basic.shrink, Setup.shrink_senders]
  exact fun _ h => p.hut.warm (p.hut.inside_heart (p.hut.locus (.inr h)))

lemma good (hx : sp x ∈ ki) : Reduced.Good (b.τ.u.uncurry x) :=
  p.basic.studio.good _ _ hx

lemma weather_ok : Profile ⊤ b.weather := (p.shape _).env _ _
lemma clear_ok : Profile ⊤ b.τ.scene.envBase := (p.shape _).smooth.envBase
lemma measure_ok (v) : Profile ⊤ (b.measureEnv v) := (p.shape _).denvξ _ _ _ _

lemma datum_cd (hx : x ∈ b.warm) : ContDiffAt ℝ ∞ b.datum.uncurry x := by
  have j : ContDiffAt ℝ ∞ b.τ.u.j2.uncurry x := by
    rw [Ground.uncurry_j2]
    exact j2_cd (warm_sm hx).cd le_rfl
  exact p.weather_ok.cd.contDiffAt.prodMk j

lemma safe (hx : sp x ∈ ki) : orthodox.form.smoothAt
    ((b.datum.uncurry x).1, (b.datum.uncurry x).2.1.1) :=
  Reduced.form_smoothAt (p.good hx)

lemma lc_sm (hx : x ∈ b.warm) : Sm b.lc x := by
  filter_upwards [p.geom.warm_open.eventually_mem hx] with y hy
  exact (p.safe (warm_ki hy)).lin.comp y (p.datum_cd hy)

lemma df_cd (hx : x ∈ b.warm) :
    ContDiffAt ℝ ∞ (fderiv ℝ orthodox.form.resid ∘ b.datum.uncurry) x :=
  ((p.safe (warm_ki hx)).resid.fderiv_right le_rfl).comp x (p.datum_cd hx)

lemma dc_cd {S} (h : Profile ⊤ S) (hx : x ∈ b.warm) :
    ContDiffAt ℝ ∞ (fderiv ℝ orthodox.C ∘ (fun y => (S.uncurry y, b.τ.u.j1.uncurry y))) x := by
  have c : ContDiffAt ℝ ∞ orthodox.C (S.uncurry x, b.τ.u.j1.uncurry x) :=
    Reduced.C_cd contDiffAt_id (p.good (warm_ki hx))
  refine ContDiffAt.comp x (c.fderiv_right le_rfl) (h.cd.contDiffAt.prodMk ?_)
  rw [Ground.uncurry_j1]
  exact j1_cd (warm_sm hx).cd le_rfl

lemma feed_cd (hx : x ∈ b.warm) : ContDiffAt ℝ ∞ b.duty.feed.uncurry x :=
  (p.dc_cd p.clear_ok hx).clm_comp contDiffAt_const

lemma recv_cd (hx : x ∈ b.warm) : ContDiffAt ℝ ∞ b.duty.recv.uncurry x :=
  (p.df_cd hx).clm_comp contDiffAt_const

open Branching.Micro SmoothBranching.Micro

lemma uper (t) : TPer (b.τ.u t) := p.basic.per t trivial

lemma datum_per (t) : TPer (b.datum t) :=
  fun _ _ => Prod.ext (p.weather_ok.per _ _ _) (tper_j2 p.uper _ _ _)

lemma pair_per {S : Ground Reduced.Param} (h : Profile ⊤ S) (t) : TPer (fun y => (S t y, b.τ.u.j1 t y)) :=
  fun _ _ => Prod.ext (h.per _ _ _) (tper_j1 p.uper _ _ _)

lemma sensor_profile (i) : Profile ⊤ (b.delay.sensor i) :=
  Duty.delay_sensor_profile b.duty (p.shape _).smooth
    (fun _ _ _ => congrArg orthodox.feedLin (p.pair_per p.clear_ok _ _ _))
    (fun _ hx => p.feed_cd (p.sensors hx)) i

lemma sender_profile (i) : Profile ⊤ (b.delay.sender i) :=
  Duty.delay_sender_profile b.duty (p.shape _).smooth
    (fun _ _ _ => congrArg orthodox.recvLin (p.datum_per _ _ _))
    (fun _ hx => p.recv_cd (p.senders hx)) i

lemma linF (v) : b.τ.linF true v = b.pushF v := by
  simp [Take.linF, Take.dF, p.k_zero, pushF]

lemma push_sub {v w : Ground G} (hv : v.Class 2 univ) (hw : w.Class 2 univ) :
    b.pushF (w - v) = b.pushF w - b.pushF v := by
  have fc : orthodox.FeedCont b.τ.scene b.τ.u (b.τ.scene.region univ) :=
    fun _ hx => (p.feed_cd (p.sensors hx.1)).continuousAt
  have add := Doctrine.FeedCont.deval_add (p.shape 0)
    (fun _ _ _ => subset_univ _) fc (hw.sub hv) hv
  rw [sub_add_cancel] at add
  exact eq_sub_of_add_eq (funext fun t => (add (mem_univ t)).symm)

end Pod

section
omit [Cal.SiteCore] [Cusp.Engine] [Tracks]

lemma drop {v : Ground G} (vg : v.uncurry =ᶠ[𝓝 x] 0) (no : (b.measureEnv v).uncurry x = 0) :
    (b.pushF v).uncurry x = 0 ∧ (b.pushC v).uncurry x = 0 := by
  have j : v.j2.uncurry x = 0 := by
    have rel : v.uncurry =ᶠ[𝓝 x] ((0:ℝ) • v).uncurry := by
      rw [zero_smul]; exact vg
    rw [Ground.uncurry_j2, j2_congr rel, ← Ground.uncurry_j2, Ground.uncurry_apply,
      j2_smul_at, zero_smul]
  have j' : v.j1.uncurry x = 0 := congrArg Prod.fst j
  constructor
  · exact (congrArg (fderiv ℝ orthodox.form.resid (b.datum.uncurry x))
      (congrArg₂ Prod.mk no j)).trans (map_zero _)
  · exact (congrArg (fderiv ℝ orthodox.C (b.weather.uncurry x, b.τ.u.j1.uncurry x))
      (congrArg₂ Prod.mk no j')).trans (map_zero _)

end

namespace Pod

variable (p : b.Pod) {v : Ground G}
include p

lemma drop_span {T} (listen : Listens b.τ.scene.setup.span T)
    (vg : ∀ y, y 0 ∈ T → v.uncurry =ᶠ[𝓝 y] 0)
    {t} (ht : t ∈ T) : b.pushF v t = 0 ∧ b.pushC v t = 0 := by
  have no : b.measureEnv v t = 0 := by
    have a : b.measureEnv 0 t = 0 := congrFun (Doctrine.denv_zero _ _ _) _
    refine Eq.trans ?_ a
    refine (p.shape 0).denvξ_congr listen orthodox (fun _ _ => rfl) ?_ (fun _ _ => rfl) ht
    intro y hy
    rw [Ground.uncurry_j1, Ground.uncurry_j1]
    exact j1_congr (vg _ hy.2)
  have h (y) : b.pushF v t y = 0 ∧ b.pushC v t y = 0 := by
    rw [← (b.pushF v).uncurry_tx, ← (b.pushC v).uncurry_tx]
    apply drop (vg _ ht)
    rw [Ground.uncurry_tx, no]
    rfl
  exact ⟨funext fun y => (h y).1, funext fun y => (h y).2⟩

lemma drop_out (cu : sp x ∈ cube) (cold : x ∉ b.warm)
    (sub : footprint v ⊆ b.warm) :
    (b.pushF v).uncurry =ᶠ[𝓝 x] 0 ∧ (b.pushC v).uncurry =ᶠ[𝓝 x] 0 := by
  have vg : v.uncurry =ᶠ[𝓝 x] 0 :=
    eventually_zero_of_notMem_footprint cu (fun h => cold (sub h))
  have no : (b.measureEnv v).uncurry =ᶠ[𝓝 x] 0 :=
    eventually_zero_of_notMem_footprint cu (fun h =>
      cold (p.senders (orthodox.denvξ_subset _ _ _ _ h)))
  exact eventually_and.mp ((vg.eventuallyEq_nhds.and no).mono fun _ h => drop h.1 h.2)

lemma pushes (hv : Profile ⊤ v) (sub : footprint v ⊆ b.warm) :
    Profile ⊤ (b.pushF v) ∧ Profile ⊤ (b.pushC v) := by
  have q1 : Profile ⊤ v.j1 := hv.j1
  have q2 : Profile ⊤ v.j2 := hv.j2
  have j1 := (p.measure_ok v).prodMk q1
  have j2 := (p.measure_ok v).prodMk q2
  constructor
  · apply Profile.of_footprint
    · exact fun t y k => congrArg₂ (fun z r => fderiv ℝ orthodox.form.resid z r)
        (p.datum_per _ _ _) (j2.per _ _ _)
    · intro z hz
      have hot : z ∈ b.warm := by
        by_contra cold
        exact notMem_tsupport_iff_eventuallyEq.mpr (p.drop_out hz.2 cold sub).1 hz.1
      exact (p.df_cd hot).clm_apply j2.cd.contDiffAt
  · apply Profile.of_footprint
    · exact fun t y k => congrArg₂ (fun z r => fderiv ℝ orthodox.C z r)
        (p.pair_per p.weather_ok _ _ _) (j1.per _ _ _)
    · intro z hz
      have hot : z ∈ b.warm := by
        by_contra cold
        exact notMem_tsupport_iff_eventuallyEq.mpr (p.drop_out hz.2 cold sub).2 hz.1
      exact (p.dc_cd p.weather_ok hot).clm_apply j1.cd.contDiffAt

lemma flash (hv : Brief v) (sub : footprint v ⊆ b.warm) :
    b.Flash v (b.pushF v) ∧ Profile ⊤ (b.pushC v) ∧
      ∃ s t, ∀ u, u ∉ Icc s t → b.pushC v u = 0 := by
  obtain ⟨hp, hc⟩ := p.pushes hv.1 sub
  have span := (p.shape 0).span_pos
  obtain ⟨s₀, hs⟩ := hv.2.1
  obtain ⟨t₀, ht⟩ := hv.2.2
  obtain ⟨s, lt⟩ := exists_lt s₀
  obtain ⟨k, hk⟩ := exists_int_gt (t₀ / b.τ.scene.setup.span)
  let t := k * b.τ.scene.setup.span
  have gt : t₀ < t := (div_lt_iff₀ span).mp hk
  have past (u) (hu : u ≤ s) := p.drop_span (v := v) (Listens.Iic s) (by
    intro y (hy : _ ≤ s)
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (hy.trans_lt lt))] with z hz
    exact congrFun (hs _ hz.le) _) hu
  have fut (u) (hu : t ≤ u) := p.drop_span (v := v) (Listens.Ici span k) (by
    intro y hy
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (gt.trans_le hy))] with z hz
    exact congrFun (ht _ hz.le) _) hu
  refine ⟨⟨hv, ?_, p.linF _, ⟨hp, ⟨s, fun _ h => (past _ h).1⟩, t, fun _ h => (fut _ h).1⟩,
    ?_⟩, hc, s, t, ?_⟩
  · intro u
    refine eventually_zero_of_notMem_footprint (ki_cube (p.hut.ki (p.hut.tip _)))
      (fun h => (sub h).1 ?_)
    change sp (tx u ((b.τ.slots u).frame.X 0)) = (b.shell.red u).1
    rw [sp_tx, p.hut.red]
  · intro w hw
    rw [p.linF, p.linF, p.linF]
    exact p.push_sub ((hv.1.of_le le_top).class) hw
  · intro u hu
    by_cases le : s ≤ u
    · exact (fut u (le_of_not_gt fun h => hu ⟨le, h.le⟩)).2
    · exact (past _ (le_of_not_ge le)).2

variable [LawAPI] [Life.LifeAPI] [StateAPI] [Green.Cold] [Green.Dichotomy]
  [Cal.HeaderFace] [Geometry.Sheet.BasinAPI]

theorem support (m : b.Macros) : b.Support where
  next := p.next
  ret_before := p.ret_before m
  B_zero := p.B_zero m
  detect := p.detect m
  extend {h} ht :=
    let ⟨w⟩ := Bib.exists_bib
    ⟨w.repeatTest h, w.brief ht, fun _ hx => (w.here h hx).self_of_nhds⟩
  pulse {h} ht :=
    let ⟨w⟩ := Bib.exists_bib
    let ⟨f, c⟩ := p.flash (w.brief ht) (w.footprint_sub ht)
    ⟨_, f.brief, fun _ hx => (w.here h hx).self_of_nhds, f.force, p.flash_zero m f, c⟩

end Pod

end Scope
end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Cal

theorem containment [SiteCore] [SiteData] [Tracks] [Stage] [Cusp.Engine]
    [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI] [MacroAPI]
    [LawAPI] [Life.LifeAPI] [StateAPI] [Green.Cold] [Green.Dichotomy]
    [HeaderFace] [Geometry.Sheet.BasinAPI] : SupportAPI where
  support h := h.pod.support h.macros

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.containment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
