module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# A posteriori estimate for PEC sweeps

We work on a drained compact set L, near a given solution. This file derives
a real perturbation lemma (`estimate`) from compact sweep stability.

* Perturb the bottom, produce an approximation (guide), measure error
  (PDE, wall, bottom) by σ-small jets.
* Then solutions exist, and solutions are O(σ)-close to the normalized guide.
  Through a neighborhood and with jets (derivative loss).
* Only finite regularity required, except certain smooth inputs like the
  bottom near corners (also corner compatibility).
* Through-wall values matter; we normalize extensions **relative to a fixed
  field**, ultimately to match even across seams.

The proof uses WP to repair the approximation, propagation to compare
with any solution, and a fixed extension operator.

Later used for ADn3: not just to perturb along ordinary parameter filters
but also with a separate comparison scale (secants), and against packets.
We will want conclusions along iterated filters. To support those without
additional countability assumptions, we formulate first as a real estimate.

Filter corollaries:

* `Site.perturb`: existence and stability in ordinary perturbations.
* `PlaysStep.compare`: secant estimate using proposed bulk changes with
  small errors (at secant scale) for **differences** of residuals.
  This is set up for packets; the comparison solution can drift.
* We only need to compare to solutions on a fixed neighborhood,
  not to arbitrary solutions on possibly small neighborhoods.
* `Solution.smooth` supplements this with recovery of smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra CEFE Sweep
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## The ambient problem -/

abbrev Wave := V 4 → State
abbrev Slice := V 3 → State

/-- The fields we hold fixed throughout. Include an anchor field `m` for normalization. -/
structure Room where
  d : Drum
  P : Problem
  m : Wave

variable (R : Room)

/-- Compatible corners for some bottom data. -/
def Corners (b : Slice) : Prop :=
  ∀ x ∈ R.d.rim, SmoothNear b x ∧ R.P.Corner R.d b x

/-- Normalization. -/
def normed (v : Wave) : Wave :=
  R.m + R.d.extend (v - R.m)

/-- Solving with a prescribed bottom. -/
structure Solution (U : Set (V 4)) (b : Slice) (v : Wave) : Prop where
  norm : normed R v = v
  sol : ∀ p ∈ U ∩ R.d.tube, R.P.Sol R.d v p
  bottom : ∀ x, tx 0 x ∈ U ∩ R.d.tube → v (tx 0 x) = b x

/-- Background hypotheses for perturbation at a required order `k`.
The anchor needn't be the reference solution `y`. -/
structure Site (L : Set (V 4)) (y : Wave) (k : ℕ) : Prop where
  two_le : 2 ≤ k
  alpha : R.P.α = 1
  corner : ∀ x ∈ R.d.rim, SmoothNear R.P.a (tx 0 x)
  regular : ∀ p ∈ L, ContDiffAt ℝ (price k) R.m p ∧
    ContDiffAt ℝ (price k) R.P.a p ∧ ContDiffAt ℝ (price k) y p
  exact : ∀ p ∈ L, ∀ᶠ q in 𝓝[R.d.tube] p, R.P.Sol R.d y q ∧ R.P.Nice R.d q
  drained : Drained R.d (R.P.lor y) L

def JLe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (σ : ℝ) (f : E → State) (p : E) : Prop :=
  ContDiffAt ℝ k f p ∧ jnorm k f p ≤ σ

def readBC (w : Wave) : Wave :=
  R.P.gap R.d w ∘ R.d.retract

/-- Perturbation test at a point of the tube. Think `σ` measures equation and data errors,
`δ` is the radius allowed for the guide. -/
structure Test (y : Wave) (k : ℕ) (w : Wave) (b : Slice) (δ σ : ℝ) (p : V 4) : Prop where
  closeness : JLe (price k) δ (w - y) p
  resid : JLe (price k - 1) σ (R.P.resid w) p
  gap : p ∈ R.d.wall → JLe (price k) σ (readBC R w) p
  bottom : p 0 = 0 → JLe (price k) σ (w ∘ tx 0 - b) (sp p)

structure Approximation (U : Set (V 4)) (y : Wave) (k : ℕ)
    (w : Wave) (b : Slice) (δ σ : ℝ) : Prop where
  pos : 0 < σ
  small : σ ≤ δ
  corners : Corners R b
  test : ∀ p ∈ U ∩ R.d.tube, Test R y k w b δ σ p

structure Result (U V : Set (V 4)) (k : ℕ)
    (w : Wave) (b : Slice) (r : ℝ) : Prop where
  exists_sol : ∃ z, Solution R V b z ∧ ∀ p ∈ V, ContDiffAt ℝ k z p
  estimate : ∀ z, Solution R U b z → ∀ p ∈ V, JLe k r (z - normed R w) p

/-! ## Normalization algebra -/

lemma normed_eq (w : Wave) {p : V 4} (hp : p ∈ R.d.tube) :
    normed R w p = w p := by
  rw [normed, Pi.add_apply, Drum.extend, R.d.collar.extend_eq hp, Pi.sub_apply, add_sub_cancel]

lemma normed_normed (w : Wave) : normed R (normed R w) = normed R w := by
  apply congrArg (R.m + ·)
  exact R.d.collar.extend_of_eqOn fun p hp => by
    rw [Pi.sub_apply, Pi.sub_apply, normed_eq R w hp]

lemma normed_m : normed R R.m = R.m := by
  rw [normed, sub_self, Drum.extend, R.d.collar.extend_zero, add_zero]

lemma normed_sub (v w : Wave) : normed R v - normed R w = R.d.extend (v - w) := by
  rw [normed, normed, add_sub_add_left_eq_sub, ← R.d.collar.extend_sub,
    sub_sub_sub_cancel_right]

private lemma extend_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) (h : V 4 → F) :
    R.d.extend (t • h) = t • R.d.extend h :=
  R.d.collar.extend_map (t • (LinearMap.id : F →ₗ[ℝ] F)) h

lemma normed_inc (v : Wave) (t : ℝ) (h : Wave) :
    normed R (v + t • h) = normed R v + t • R.d.extend h := by
  rw [← sub_eq_iff_eq_add', normed_sub, add_sub_cancel_left]
  exact extend_smul R t h

lemma normed_germ {v w : Wave} {p : V 4}
    (h : ∀ y ∈ R.d.collar.touch p, v =ᶠ[𝓝[R.d.tube] y] w) :
    normed R v =ᶠ[𝓝 p] normed R w :=
  .add .rfl (R.d.collar.extend_eventuallyEq fun y hy => (h y hy).sub .rfl)

variable {R} {L U U' : Set (V 4)} {y : Wave} {k : ℕ}

namespace Solution

variable {b : Slice} {v : Wave}

lemma mono (h : Solution R U b v) (hs : U' ⊆ U) : Solution R U' b v :=
  ⟨h.norm, fun p hp => h.sol p ⟨hs hp.1, hp.2⟩, fun x hx => h.bottom x ⟨hs hx.1, hx.2⟩⟩

lemma near_sol (h : Solution R U b v) {p : V 4} (hp : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝[R.d.tube] p, R.P.Sol R.d v q :=
  eventually_nhdsWithin_iff.mpr <|
    eventually_mem_set.mpr hp |>.mono fun q hq hq' => h.sol q ⟨hq, hq'⟩

lemma near_bottom (h : Solution R U b v) {x : V 3} (hx : U ∈ 𝓝 (tx 0 x)) :
    ∀ᶠ z in 𝓝[R.d.base] x, v (tx 0 z) = b z :=
  ((R.d.tendsto_tx 0 x).eventually
    ((eventually_mem_set.mpr hx).filter_mono nhdsWithin_le_nhds |>.and
      eventually_mem_nhdsWithin)).mono fun z hz => h.bottom z hz

end Solution

lemma Solution.uniqueness [Propagation] {b b' : Slice} {v w : Wave}
    (hv : Solution R U b v) (hw : Solution R U' b' w)
    (hα : R.P.α = 1) (hd : Drained R.d (R.P.lor v) L)
    (hU : ∀ p ∈ L, U ∈ 𝓝 p) (hU' : ∀ p ∈ L, U' ∈ 𝓝 p)
    (hb : ∀ x, tx 0 x ∈ L → b =ᶠ[𝓝[R.d.base] x] b') :
    ∀ p ∈ L, v =ᶠ[𝓝 p] w := by
  have h := Propagation.unique hα hd.toEmpty
    (fun p hp => (hv.near_sol (hU p hp)).and (hw.near_sol (hU' p hp)))
    (fun x hx => by
      filter_upwards [hv.near_bottom (hU _ hx), hw.near_bottom (hU' _ hx), hb x hx]
        with _ h₁ h₂ h₃ using h₁.trans (h₃.trans h₂.symm))
    (fun _ hp => hp.elim)
  intro p hp
  rw [← hv.norm, ← hw.norm]
  apply normed_germ
  rw [R.d.collar.touch_eq (hd.sub hp)]
  rintro _ rfl
  exact h _ hp

lemma Site.nice (s : Site R L y k) {p} (hp : p ∈ L) : R.P.Nice R.d p :=
  (mem_of_mem_nhdsWithin (s.drained.sub hp) (s.exact p hp)).2

lemma Site.sol (s : Site R L y k) {p} (hp : p ∈ L) : R.P.Sol R.d y p :=
  (mem_of_mem_nhdsWithin (s.drained.sub hp) (s.exact p hp)).1

lemma le_price : k ≤ price k := by unfold price; omega

/-! ## Nonstandard estimates -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {a : E}
    {f g : Hy (E → State)} {f₀ : E → State} {δ σ : Hy ℝ}

private lemma limited {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {f₀ : E → F} (h : NearJet k f f₀ x a) :
    JetAt .base k 1 f x := by
  obtain ⟨C, -, hb⟩ := h.jnorm.bounded
  exact ⟨h.cd, Budget.bound_base.mpr <| bound_one_iff.mpr ⟨C, hb.mono fun h => h.le⟩⟩

private lemma jet (h : Ev (JLe k σ f x)) : JetAt .base k σ f x :=
  ⟨h.mono (·.1), Budget.bound_base.mpr
    (Bound.of_le (.of_forall <| jnorm_nonneg ..) (h.mono (·.2)))⟩

private lemma promote (h : NearJet k f f₀ x a) (hd : JetAt .base k σ (g-f) x)
    (hσ : σ ≺ 1) : NearJet k g f₀ x a := by
  apply h.trans _ (near_zero_iff.mpr ((Budget.bound_base.mp hd.bound).trans_strict hσ))
  exact (hd.cd.and h.cd).mono fun h => by
    simpa only [Pi.sub_apply, sub_add_cancel] using h.1.add h.2

private lemma boundJLe (h : JetAt .base k σ f x)
    (hd : δ ≺ 1) (hp : Ev (0 < σ)) (hq : Ev (0 < δ)) :
    Ev (JLe k (σ / δ) f x) := by
  have hlt := (Budget.bound_base.mp h.bound).mul_strict hd (hp.mono fun h => h.ne')
  refine (h.cd.and ((hlt.lt.and hp).and hq)).mono ?_
  rintro _ ⟨hc, ⟨hlt, hp⟩, hq⟩
  rw [mul_one, abs_of_pos hp] at hlt
  exact ⟨hc, (le_div_iff₀ hq).mpr ((le_abs_self _).trans hlt.le)⟩

end

/-- Full halo access from an infinitesimal thickening. -/
private lemma near_of_thick {δ : Hy ℝ} (hc : IsCompact L) (hd : δ ≺ 1)
    {p : Hy (V 4)} (hp : Ev (p ∈ Metric.cthickening δ L)) :
    ∃ a ∈ L, Near (𝓝 a) p := by
  refine (near_set_iff hc p).mp fun s hs => ?_
  obtain ⟨r, hr, hus⟩ := (Metric.hasBasis_nhdsSet_cthickening hc).mem_iff.mp hs
  exact (((near_zero_iff.mpr hd).ev (ge_mem_nhds hr)).and hp).mono fun h =>
    hus (Metric.cthickening_mono h.1 _ h.2)

/-- Relative halo equality implies full halo germ equality for normalized extensions. -/
private lemma germ {v w : Hy Wave} (sub : L ⊆ R.d.tube)
    (he : ∀ p : Hy (V 4), R.d.Halo L p → Ev (v p = w p))
    {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝 a) p) :
    Ev (normed R v =ᶠ[𝓝 p] normed R w) := by
  have h : Ev (∀ q ∈ R.d.collar.touch p, v =ᶠ[𝓝[R.d.tube] q] w) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have hqn : R.d.Halo L q :=
      .of_within ha (R.d.collar.near_touch_here (sub ha) hp hq)
    exact hqn.germ (fun q => v q = w q) he
  exact h.mono fun h => normed_germ R h

/-- Lift positive regularity through the normalization on full halo. -/
private lemma Site.reg_normed [Seeley.Theory] (s : Site R L y k)
    {v : Hy Wave} (hc : ∀ q : Hy (V 4), R.d.Halo L q → Ev (ContDiffAt ℝ k v q))
    {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝 a) p) :
    Ev (ContDiffAt ℝ k (normed R v) p) := by
  have hm := (s.regular a ha).1.of_le (Nat.cast_le.mpr le_price)
  have h : Ev (∀ q ∈ R.d.collar.touch p, ContDiffWithinAt ℝ k (v-R.m) R.d.tube q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have hqn := R.d.collar.near_touch_here (s.drained.sub ha) hp hq
    have hqa : Near (𝓝 a) q := (tendsto_nhdsWithin_iff.mp hqn).1
    exact ((hc _ (.of_within ha hqn)).and (hm.nearJet hqa).cd).mono fun h =>
      (h.1.sub h.2).contDiffWithinAt
  exact ((hm.nearJet hp).cd.and h).mono fun h =>
    h.1.add (R.d.collar.cd_extend (cast_le_infty _) h.2)

/-! ## Applying WP with the given guide -/

/-- An approximation with infinitesimal tolerance; used internally to prove `estimate`. -/
structure TrialSetup (R : Room) (L U : Set (V 4)) (y : Wave) (k : ℕ)
    (δ σ : Hy ℝ) (w : Hy Wave) (b : Hy Slice) : Prop extends Site R L y k where
  nbd : U ∈ 𝓝ˢ L
  infinitesimal : δ ≺ 1
  approx : Ev (Approximation R U y k w b δ σ)

namespace TrialSetup

variable {δ σ : Hy ℝ} {w : Hy Wave} {b : Hy Slice}
    (s : TrialSetup R L U y k δ σ w b)
include s

private lemma mem {p : Hy (V 4)} (hp : R.d.Halo L p) : Ev (p ∈ U ∩ R.d.tube) :=
  Ev.and (p := (p ∈ U)) (hp.near_hood.tendsto (mem_inf_of_left s.nbd)) hp.mem

private lemma test {p : Hy (V 4)} (hp : R.d.Halo L p) :
    Ev (Test R y k w b δ σ p) :=
  (s.approx.and (s.mem hp)).mono fun h => h.1.test _ h.2

private lemma near {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝[R.d.tube] a) p) :
    NearJet (price k) w y p a :=
  promote ((s.regular a ha).2.2.nearJet (tendsto_nhdsWithin_iff.mp hp).1)
    (jet ((s.test (.of_within ha hp)).mono (·.closeness))) s.infinitesimal

private lemma trial : Trial R.d L (price k) σ R.P b w where
  compact := s.drained.compact
  sub := s.drained.sub
  pos := s.approx.mono (·.pos)
  small :=
    (Bound.of_le (s.approx.mono (·.pos.le)) (s.approx.mono (·.small))).trans_strict s.infinitesimal
  nice _ hp := hp.ev fun _ ha => (s.exact _ ha).mono fun _ => And.right
  α_bound := Bound.const _
  c_bound := Bound.const _
  a_bound _ hp := by
    obtain ⟨a, ha, hn⟩ := hp.near
    exact limited ((s.regular a ha).2.1.nearJet hn)
  force_bound _ hp τ hτ := by
    obtain ⟨a, ha, hn⟩ := hp.near
    obtain ⟨c, hc⟩ := bound_one_iff.mp hτ
    obtain ⟨b, hb⟩ := exists_near_of_norm_le (x := τ) hc
    exact limited ((((s.nice ha).smooth_force b).cd.of_le
      (cast_le_infty _)).nearJet (hn.prodMk hb))
  shadow_bound _ hp hw := by
    obtain ⟨a, ha, hn⟩ := hp.near
    have hw' := R.d.isClosed_wall.mem_of_tendsto hn.tendsto hw
    exact limited ((((s.nice ha).smooth_wall hw').cd.of_le (cast_le_infty _)).nearJet hn)
  bound _ hp := by
    obtain ⟨_, ha, hn⟩ := hp.within
    exact limited (s.near ha hn)
  robust _ hp := by
    obtain ⟨a, ha, hn⟩ := hp.within
    exact ⟨_, (s.sol ha).thread,
      (Problem.nearJet_cof (s.near ha hn)
        ((s.regular a ha).2.1.nearJet (tendsto_nhdsWithin_iff.mp hn).1)).near⟩
  resid _ hp := jet ((s.test hp).mono (·.resid))
  gap _ hp hw := jet (((s.test hp).and hw).mono fun h => h.1.gap h.2)
  bottom _ hx := jet ((s.test hx).mono fun h => by
    have e := h.bottom (tx_zero ..)
    rw [sp_tx] at e
    exact e)
  corner _ _ hr := (hr.and s.approx).mono fun h => ⟨s.corner _ h.1, h.2.corners _ h.1⟩

variable {z : Hy Wave}
    (hz : Repair R.d L k σ R.P b w z)
include hz

private lemma close {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝[R.d.tube] a) p) :
    NearJet k z y p a :=
  promote ((s.near ha hp).of_le le_price) (hz.close _ (.of_within ha hp)) s.trial.small

private lemma reg [Seeley.Theory] {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝 a) p) :
    Ev (ContDiffAt ℝ k (normed R z) p) :=
  s.reg_normed (fun _ h => by
    obtain ⟨_, ha', hq⟩ := h.within
    exact (s.close hz ha' hq).cd) ha hp

private lemma sol [Seeley.Theory] {p : Hy (V 4)} (hp : R.d.Halo L p) :
    Ev (R.P.Sol R.d (normed R z) p) := by
  obtain ⟨_, ha, hn⟩ := hp.near
  refine ((hz.sol _ hp).and (hp.mem.and (s.reg hz ha hn))).mono fun h =>
    h.1.congr h.2.1 (h.2.2.of_le ?_)
      (eventually_mem_nhdsWithin.mono fun _ h => (normed_eq R _ h).symm)
  exact_mod_cast s.two_le

private lemma metric {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝[R.d.tube] a) p) :
    NearJet 1 (R.P.metric z) (R.P.metric y) p a :=
  (Problem.nearJet_metric (s.close hz ha hp)
    (((s.regular a ha).2.1.nearJet (tendsto_nhdsWithin_iff.mp hp).1).of_le le_price)).of_le
    (le_trans (by decide) s.two_le)

private lemma tracks : Tracks R.d (R.P.lor y) L (R.P.metric z) where
  bound _ hp := by
    obtain ⟨_, ha, hn⟩ := hp.within
    exact limited (s.metric hz ha hn)
  symm _ hp := (hz.sol _ hp).mono (·.upright.sliced.isSymm)
  limit p hp :=
    ⟨_, (s.metric hz hp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds, .of_forall fun _ => s.drained.sub hp⟩).near,
      (s.toSite.sol hp).upright, fun _ => id⟩

private lemma unique [Propagation] {v : Hy Wave} (hv : Ev (Solution R U b v)) :
    ∀ p : Hy (V 4), R.d.Halo L p → Ev (z p = v p) :=
  Propagation.unique_hy (.of_forall s.alpha) s.drained.toEmpty
    (Problem.plumb fun p hp => (s.exact p hp).mono fun _ => And.left)
    (s.tracks hz)
    (fun p hp => (hz.sol p hp).and ((hv.and (s.mem hp)).mono fun h => h.1.sol _ h.2))
    (fun x hx => ((hz.bottom x hx).and (hv.and (s.mem hx))).mono fun h =>
      h.1.trans (h.2.1.bottom _ h.2.2).symm)
    (fun _ hp => by obtain ⟨_, h, -⟩ := hp.near; exact h.elim)

variable [Seeley.Theory]

private lemma estimate [Propagation] {v : Hy Wave} (hv : Ev (Solution R U b v))
    {p : Hy (V 4)} {a : V 4} (ha : a ∈ L) (hp : Near (𝓝 a) p) :
    Ev (JLe k (σ / δ) (v - normed R w) p) := by
  have h : JetAt .base k σ (R.d.extend (z-w)) p :=
    R.d.collar.jetAt_extend_here (s.drained.sub ha) hp
      (fun q hq => hz.close q (.of_within ha hq))
  apply boundJLe (h.congr ?_) s.infinitesimal s.trial.pos
    (s.approx.mono fun h => h.pos.trans_le h.small)
  exact (hv.and (germ s.drained.sub (s.unique hz hv) ha hp)).mono fun h => by
    rw [← h.1.norm, ← normed_sub]
    exact h.2.symm.sub .rfl

private lemma solution : Ev (Solution R (Metric.cthickening δ L) b (normed R z)) := by
  have hs : Ev (∀ p ∈ Metric.cthickening δ L ∩ R.d.tube, R.P.Sol R.d (normed R z) p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
      s.sol hz ⟨hp.right, near_of_thick s.drained.compact s.infinitesimal hp.left⟩
  have hb : Ev (∀ x, tx 0 x ∈ Metric.cthickening δ L ∩ R.d.tube →
      normed R z (tx 0 x) = b x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hp =>
      ((hz.bottom x ⟨hp.right, near_of_thick s.drained.compact s.infinitesimal hp.left⟩).and
        hp.right).mono fun h => (normed_eq R _ h.2).trans h.1
  exact (hs.and hb).mono fun h => ⟨normed_normed .., h.1, h.2⟩

omit hz in
private lemma result [Propagation] [WP] :
    Ev (Result R U (Metric.cthickening δ L) k w b (σ / δ)) := by
  obtain ⟨z, hz⟩ := WP.solve s.trial
  have hr : Ev (∀ p ∈ Metric.cthickening δ L, ContDiffAt ℝ k (normed R z) p) := by
    refine ev_forall.mpr fun _ => ev_imp.mpr fun hp => ?_
    obtain ⟨_, ha, hn⟩ := near_of_thick s.drained.compact s.infinitesimal hp
    exact s.reg hz ha hn
  have he : Ev (∀ v, Solution R U b v → ∀ p ∈ Metric.cthickening δ L,
      JLe k (σ / δ) (v - normed R w) p) := by
    refine ev_forall.mpr fun _ => ev_imp.mpr fun hv =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hp => ?_
    obtain ⟨_, ha, hn⟩ := near_of_thick s.drained.compact s.infinitesimal hp
    exact s.estimate hz hv ha hn
  exact (((s.solution hz).and hr).and he).mono fun h => ⟨⟨_, h.1⟩, h.2⟩

end TrialSetup

/-- PEC perturbation estimate. `V` and `δ` are independent of the guide.
Through-neighborhood conclusion including the normalized extension. -/
theorem estimate [WP] [Propagation] [Seeley.Theory] (s : Site R L y k) (hU : U ∈ 𝓝ˢ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V ∈ 𝓝ˢ L, ∀ w b σ, Approximation R U y k w b δ σ →
      Result R U V k w b (σ / δ) := by
  have claim : ∀ᶠ δ : ℝ in 𝓝 0, ∀ w b σ, Approximation R U y k w b δ σ →
      Result R U (Metric.cthickening δ L) k w b (σ / δ) :=
    eventually_iff_near.mpr fun _ hd =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
        ev_imp.mpr fun h => TrialSetup.result ⟨s, hU, near_zero_iff.mp hd, h⟩
  obtain ⟨δ, hd, h⟩ :=
    (eventually_mem_nhdsWithin.and (claim.filter_mono nhdsWithin_le_nhds)
      (f := 𝓝[>] 0)).exists
  exact ⟨δ, hd, _, (Metric.hasBasis_nhdsSet_cthickening s.drained.compact).mem_of_mem hd, h⟩

/-! ## Preparations for filters -/

variable {ι : Type} {l : Filter ι}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g : E → State} {ε : ℝ}

lemma JLe.mono {ε' : ℝ} (h : JLe k ε f x) (he : ε ≤ ε') : JLe k ε' f x :=
  ⟨h.1, h.2.trans he⟩

lemma JLe.smul (h : JLe k ε f x) (t : ℝ) : JLe k (|t| * ε) (t • f) x :=
  ⟨h.1.const_smul t, by
    rw [jnorm_const_smul _ h.1]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)⟩

lemma JLe.undo {t : ℝ} (h : JLe k ε (t⁻¹ • f) x) (ht : t ≠ 0) :
    JLe k (|t| * ε) f x := by
  simpa only [smul_inv_smul₀ ht] using h.smul t

lemma JLe.undo_sub {t : ℝ} {S : Set E} (h : JLe k ε (t⁻¹ • (f - g)) x) (ht : t ≠ 0)
    (hg : ContDiffAt ℝ k g x)
    (hd : UniqueDiffOn ℝ S) (hx : x ∈ S) (he : g =ᶠ[𝓝[S] x] 0) :
    JLe k (|t| * ε) f x := by
  have h' := h.undo ht
  have hf := h'.1.add hg
  simp only [Pi.sub_apply, sub_add_cancel] at hf
  have e : f =ᶠ[𝓝[S] x] f - g :=
    he.mono fun y hy => by rw [Pi.sub_apply, hy, Pi.zero_apply, sub_zero]
  exact ⟨hf, (jnorm_congr_rel hd hx hf h'.1 e).trans_le h'.2⟩

lemma JLe.neg (h : JLe k ε f x) : JLe k ε (-f) x :=
  ⟨h.1.neg, by rw [jnorm_neg]; exact h.2⟩

variable {a : ι → E → State}

lemma tends_iff :
    TendsCAt k l a 0 x ↔
      ∀ ε, 0 < ε → ∀ᶠ p in l ×ˢ 𝓝 x, JLe k ε (a p.1) p.2 := by
  constructor
  · intro h ε hε
    have hn := h.tendsto_jnorm_sub le_rfl
    simp only [sub_zero] at hn
    exact (h.eventually_contDiffAt le_rfl (by simp)).and (hn.eventually (ge_mem_nhds hε))
  · intro h
    refine .of_tendsto_jnorm ((h _ one_pos).mono fun _ => And.left) ?_
    refine tendsto_order.mpr ⟨fun c hc => .of_forall fun _ => hc.trans_le (jnorm_nonneg ..), ?_⟩
    exact fun c hc => (h _ (half_pos hc)).mono fun _ h => h.2.trans_lt (half_lt_self hc)

end

/-! ## Stepping from a family of solutions -/

/-- A step, sometimes the small parameter one varies against fixed packets,
possibly indexed by iterated filters. `v` is at the old bottom `b`; `b'` steps
along `h` (approximately). -/
structure StepData (ι : Type) where
  b : ι → Slice
  b' : ι → Slice
  t : ι → ℝ
  v : ι → Wave
  h : ι → Wave

def StepData.w (s : StepData ι) (i : ι) : Wave :=
  s.v i + s.t i • s.h i

variable (R L U y k l) (s : StepData ι)

/-- We assume neighborhood decay, not merely decay as one moves to L.
This is how the fixed-neighborhood input estimates can be met.
The PDE and boundary errors are **differences of residuals** (from
the unperturbed base), divided by the step size. -/
structure PlaysStep : Prop extends Site R L y k where
  nbd : U ∈ 𝓝ˢ L
  size : ∀ᶠ i in l, 0 < |s.t i| ∧ |s.t i| ≤ 1
  solution : ∀ᶠ i in l, Solution R U (s.b i) (s.v i)
  cd_bottom : ∀ x, tx 0 x ∈ L → ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ (price k) (s.b p.1) p.2
  tends : ∀ p ∈ L, ∀ᶠ q in 𝓝 p, TendsCAt (price k) l s.v y q
  corners : ∀ᶠ i in l, Corners R (s.b' i)
  tiny : ∀ p ∈ L, Faint (price k) l (fun i => s.t i • s.h i) p
  pde : ∀ p ∈ L, Faint (price k - 1) l
    (fun i => (s.t i)⁻¹ • (R.P.resid (s.w i) - R.P.resid (s.v i))) p
  wall : ∀ p ∈ L ∩ R.d.wall, Faint (price k) l
    (fun i => (s.t i)⁻¹ • (readBC R (s.w i) - readBC R (s.v i))) p
  bottom : ∀ x, tx 0 x ∈ L → Faint (price k) l
    (fun i => (s.t i)⁻¹ • (s.b' i - s.b i) - s.h i ∘ tx 0) x

variable {R L U y k l s}

namespace PlaysStep

variable (hs : PlaysStep R L U y k l s) {p : V 4}
include hs

private lemma ne : ∀ᶠ i in l, s.t i ≠ 0 :=
  hs.size.mono fun _ h => abs_pos.mp h.1

private lemma close (hp : p ∈ L) :
    Faint (price k) l (fun i => s.w i - y) p := by
  filter_upwards [hs.tends p hp, hs.tiny p hp] with q h g
  have ht : TendsCAt (price k) l s.w (y + 0) q := h.add g
  rw [add_zero] at ht
  rw [← sub_self y]
  exact ht.sub h.contDiffAt.tendsCAt

private lemma ev_nbd (hp : p ∈ L) :
    ∀ᶠ q in 𝓝 p, U ∈ 𝓝 q :=
  eventually_eventually_nhds.mpr (mem_nhdsSet_iff_forall.mp hs.nbd p hp)

private lemma ev_pde (hp : p ∈ L) :
    ∀ᶠ q in 𝓝 p, ∀ ε, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ R.d.tube →
      JLe (price k - 1) (|s.t z.1| * ε) (R.P.resid (s.w z.1)) z.2 := by
  have cd := (hs.regular p hp).2.1.eventually (by simp)
  have hn := eventually_nhdsWithin_iff.mp (hs.exact p hp)
  filter_upwards [hs.pde p hp, hs.tends p hp,
    eventually_eventually_nhds.mpr ((hs.ev_nbd hp).and (cd.and hn))]
    with q h ht hq
  intro ε hε
  filter_upwards [tends_iff.mp h ε hε, ht.eventually_contDiffAt le_rfl (by simp),
      tendsto_fst.eventually (hs.ne.and hs.solution), tendsto_snd.eventually hq]
    with z hz ht hz' hq
  intro hx
  have hsol := hz'.2.near_sol hq.1
  refine hz.undo_sub hz'.1 ?_ R.d.uniqueDiffOn_tube hx
    (hsol.mono fun _ h => h.eqn)
  have hle : ((price k - 1 : ℕ) : ℕ∞ω) + 1 ≤ price k := by
    exact_mod_cast Nat.sub_add_cancel (le_trans (le_trans (by decide : 1 ≤ 2) hs.two_le)
      le_price) |>.le
  exact Problem.cd_resid (ht.of_le hle) (hq.2.1.of_le hle)
    (((hq.2.2 hx).2.smooth_force _).cd.of_le (cast_le_infty _))
    (mem_of_mem_nhdsWithin hx hsol).thread.det

private lemma ev_wall (hp : p ∈ L) :
    ∀ᶠ q in 𝓝 p, ∀ ε, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ R.d.wall →
      JLe (price k) (|s.t z.1| * ε) (readBC R (s.w z.1)) z.2 := by
  by_cases h : p ∈ R.d.wall
  · filter_upwards [hs.wall p ⟨hp, h⟩,
      eventually_eventually_nhds.mpr (hs.ev_nbd hp)] with q hg hq
    intro ε hε
    filter_upwards [tends_iff.mp hg ε hε, tendsto_fst.eventually (hs.ne.and hs.solution),
        tendsto_snd.eventually hq]
      with z hz hz' hq
    intro hx
    have he : readBC R (s.v z.1) =ᶠ[𝓝 z.2] 0 := by
      refine (Drum.tendsto_retract hx).eventually (p := fun p => R.P.gap _ _ p = 0) ?_
      refine eventually_nhdsWithin_iff.mpr ((eventually_mem_set.mpr hq).mono fun _ hu hw => ?_)
      exact (hz'.2.sol _ ⟨hu, R.d.wall_subset_tube hw⟩).bc hw
    exact hz.undo_sub hz'.1 (contDiffAt_const.congr_of_eventuallyEq he)
      uniqueDiffOn_univ (mem_univ _) (he.filter_mono nhdsWithin_le_nhds)
  · filter_upwards [eventually_eventually_nhds.mpr (R.d.isClosed_wall.isOpen_compl.mem_nhds h)]
      with q hq
    exact fun _ _ => (tendsto_snd.eventually hq).mono fun _ h hw => (h hw).elim

omit hs in
private lemma rewrite_bottom {i : ι} (h : s.t i ≠ 0) :
    -((s.t i)⁻¹ • (s.b' i - s.b i) - s.h i ∘ tx 0) =
    (s.t i)⁻¹ • (s.w i ∘ tx 0 - s.b' i - (s.v i ∘ tx 0 - s.b i)) := by
  have gg : s.w i ∘ tx 0 = s.v i ∘ tx 0 + s.t i • (s.h i ∘ tx 0) := rfl
  rw [gg]
  simp only [smul_sub, smul_add, inv_smul_smul₀ h]
  abel

omit hs in
private lemma nearby {X : Type} [TopologicalSpace X] {x : X} {F : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, F z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 y, F z := by
  obtain ⟨_, hi, _, hx, hok⟩ := eventually_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr hx).mono fun _ hy =>
    eventually_prod_iff.mpr ⟨_, hi, _, hy, hok⟩

private lemma ev_bottom (hp : p ∈ L) :
    ∀ᶠ q in 𝓝 p, ∀ ε, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ R.d.tube → z.2 0 = 0 →
      JLe (price k) (|s.t z.1| * ε) (s.w z.1 ∘ tx 0 - s.b' z.1) (sp z.2) := by
  by_cases h : p 0 = 0
  · have hsp : tx 0 (sp p) ∈ L := (show tx 0 (sp p) = p by rw [← h, tx_sp]).symm ▸ hp
    filter_upwards [hs.tends p hp, eventually_eventually_nhds.mpr (hs.ev_nbd hp),
        continuous_sp.continuousAt.eventually (hs.bottom _ hsp),
        continuous_sp.continuousAt.eventually (nearby (hs.cd_bottom _ hsp))]
      with q ht hq hg hc
    intro ε hε
    have t : Tendsto (Prod.map id sp) (l ×ˢ 𝓝 q) (l ×ˢ 𝓝 (sp q)) :=
      tendsto_id.prodMap continuous_sp.continuousAt
    filter_upwards [t.eventually (tends_iff.mp hg ε hε), t.eventually hc,
        tendsto_fst.eventually (hs.ne.and hs.solution), ht.eventually_contDiffAt le_rfl (by simp),
        tendsto_snd.eventually hq]
      with z hz hc hv ht hq
    intro hx hx0
    dsimp only [Prod.map, id_eq] at hz hc
    have hz' := hz.neg
    rw [rewrite_bottom hv.1] at hz'
    have eq : tx 0 (sp z.2) = z.2 := by rw [← hx0, tx_sp]
    refine hz'.undo_sub hv.1 ?_ R.d.uniqueDiffOn_base hx ?_
    · rw [← eq] at ht
      exact (ht.comp _ (contDiffAt_const.tx contDiffAt_id)).sub hc
    · exact (hv.2.near_bottom (x := sp z.2) (by rw [eq]; exact hq)).mono
        fun _ h => sub_eq_zero.mpr h
  · filter_upwards [eventually_eventually_nhds.mpr
      ((continuous_apply 0).continuousAt.eventually_ne h)]
      with q hq
    exact fun _ _ => (tendsto_snd.eventually hq).mono fun _ h _ hx => (h hx).elim

private lemma ev_tests :
    ∀ᶠ q in 𝓝ˢ L, ∀ ε δ, 0 < ε → 0 < δ →
      ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ R.d.tube →
        Test R y k (s.w z.1) (s.b' z.1) δ (|s.t z.1| * ε) z.2 := by
  refine mem_nhdsSet_iff_forall.mpr fun p hp => ?_
  filter_upwards [hs.close hp, hs.ev_pde hp, hs.ev_wall hp, hs.ev_bottom hp]
    with q hc hd hw hb
  intro ε δ hε hδ
  filter_upwards [tends_iff.mp hc δ hδ, hd ε hε, hw ε hε, hb ε hε]
    with _ hc hd hw hb using fun hx => ⟨hc, hd hx, hw, hb hx⟩

variable [WP] [Propagation] [Seeley.Theory]

private lemma ev_result :
    ∃ V ∈ 𝓝ˢ L, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, Result R U V k (s.w i) (s.b' i) (|s.t i| * ε) := by
  obtain ⟨W, ⟨hW, hc⟩, hw⟩ :=
    hs.drained.compact.nhdsSet_basis_isCompact.mem_iff.mp
      (hs.ev_tests.and (eventually_mem_set.mpr hs.nbd))
  obtain ⟨δ, hδ, V, hV, success⟩ := estimate hs.toSite hW
  refine ⟨V, hV, fun ε hε => ?_⟩
  let η := min δ (δ * ε)
  have hη : 0 < η := lt_min hδ (mul_pos hδ hε)
  have ev : ∀ᶠ i in l, ∀ p ∈ W, p ∈ R.d.tube →
      Test R y k (s.w i) (s.b' i) δ (|s.t i| * η) p :=
    hc.eventually_all fun _ hp => (hw hp).1 η δ hη hδ
  filter_upwards [hs.size, hs.corners, ev] with i hi hb ht
  have hσ : |s.t i| * η ≤ δ :=
    (mul_le_of_le_one_left hη.le hi.2).trans (min_le_left ..)
  have hz := success (s.w i) (s.b' i) _ ⟨mul_pos hi.1 hη, hσ, hb, fun _ h => ht _ h.1 h.2⟩
  refine ⟨hz.exists_sol, fun _ hv _ hp =>
    (hz.estimate _ (hv.mono fun _ h => (hw h).2) _ hp).mono ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hδ).mpr (min_le_right ..)) hi.1.le

lemma existence : ∃ V ∈ 𝓝ˢ L, ∀ᶠ i in l,
    ∃ z, Solution R V (s.b' i) z ∧ ∀ p ∈ V, ContDiffAt ℝ k z p := by
  obtain ⟨V, hV, h⟩ := hs.ev_result
  exact ⟨V, hV, (h _ one_pos).mono fun _ h => h.exists_sol⟩

/-- A step in the bottom following a step in the bulk. For the new solutions,
the discrepancy of secants, **after normalizing the bulk step**, tends to zero
through a neighborhood. -/
lemma compare {u : ι → Wave} (hu : ∀ᶠ i in l, Solution R U (s.b' i) (u i))
    (hp : p ∈ L) :
    Faint k l (fun i => (s.t i)⁻¹ • (u i - s.v i) - R.d.extend (s.h i)) p := by
  obtain ⟨V, hV, h⟩ := hs.ev_result
  filter_upwards [eventually_eventually_nhds.mpr (mem_nhdsSet_iff_forall.mp hV p hp)]
    with q hq
  refine tends_iff.mpr fun ε hε => ?_
  filter_upwards [tendsto_fst.eventually (h ε hε), tendsto_fst.eventually hu,
      tendsto_snd.eventually hq, tendsto_fst.eventually hs.solution, tendsto_fst.eventually hs.ne]
    with ⟨i, p⟩ h hu hp hv ht
  dsimp only at h hu hp hv ht ⊢
  have j := (h.estimate _ hu _ hp).smul (s.t i)⁻¹
  rwa [abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht), StepData.w, normed_inc, hv.norm,
    ← sub_sub, smul_sub, inv_smul_smul₀ ht] at j

end PlaysStep

/-! ## Steps with zero proposed bulk change, and ordinary perturbation -/

lemma step_zero (s : Site R L y k) (hU : U ∈ 𝓝ˢ L)
    {t : ι → ℝ} {b b' : ι → Slice} {v : ι → Wave}
    (ht : ∀ᶠ i in l, 0 < |t i| ∧ |t i| ≤ 1)
    (hv : ∀ᶠ i in l, Solution R U (b i) (v i))
    (hb : ∀ x, tx 0 x ∈ L →
      ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ (price k) (b p.1) p.2)
    (htends : ∀ p ∈ L, ∀ᶠ q in 𝓝 p, TendsCAt (price k) l v y q)
    (hc : ∀ᶠ i in l, Corners R (b' i))
    (hsec : ∀ x, tx 0 x ∈ L → Faint (price k) l (fun i => (t i)⁻¹ • (b' i - b i)) x) :
    PlaysStep R L U y k l ⟨b, b', t, v, fun _ => 0⟩ := by
  refine ⟨s, hU, ht, hv, hb, htends, hc, ?_, ?_, ?_, ?_⟩
  · intro p _
    simp only [smul_zero]
    exact .of_forall fun _ => tendsCAt_fixed
  · intro p _
    simp only [StepData.w, smul_zero, add_zero, sub_self]
    exact .of_forall fun _ => tendsCAt_fixed
  · intro p _
    simp only [StepData.w, smul_zero, add_zero, sub_self]
    exact .of_forall fun _ => tendsCAt_fixed
  · simpa only [Pi.zero_comp, sub_zero] using hsec

/-- Ordinary perturbation. Compare new solutions to the reference. -/
lemma Site.perturb [WP] [Propagation] [Seeley.Theory]
    (s : Site R L y k) (hU : U ∈ 𝓝ˢ L)
    {b : Slice} (hy : Solution R U b y)
    {b' : ι → Slice} (hc : ∀ᶠ i in l, Corners R (b' i))
    (ht : ∀ x, tx 0 x ∈ L → ∀ᶠ q in 𝓝 x, TendsCAt (price k) l b' b q) :
    (∃ V ∈ 𝓝ˢ L, ∀ᶠ i in l,
      ∃ z, Solution R V (b' i) z ∧ ∀ p ∈ V, ContDiffAt ℝ k z p) ∧
    (∀ u : ι → Wave, (∀ᶠ i in l, Solution R U (b' i) (u i)) →
      ∀ p ∈ L, ∀ᶠ q in 𝓝 p, TendsCAt k l u y q) := by
  have cy p (hp : p ∈ L) :=
    (s.regular p hp).2.2.eventually (by simp)
  have ps : PlaysStep R L U y k l ⟨fun _ => b, b', fun _ => 1, fun _ => y, fun _ => 0⟩ := by
    refine step_zero s hU (by simp) (.of_forall fun _ => hy)
      (fun x hx => tendsto_snd.eventually ((ht x hx).mono fun _ h => h.contDiffAt))
      (fun p hp => (cy p hp).mono fun _ h => h.tendsCAt) hc ?_
    simp only [inv_one, one_smul]
    intro x hx
    filter_upwards [ht x hx] with _ h
    rw [← sub_self b]
    exact h.sub h.contDiffAt.tendsCAt
  refine ⟨ps.existence, fun u hu p hp => ?_⟩
  have h := ps.compare hu hp
  simp only [inv_one, one_smul, Drum.extend, ExtCollar.extend_zero, sub_zero] at h
  filter_upwards [h, cy p hp] with q hh hq
  simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add] using
    hh.add (hq.of_le (Nat.cast_le.mpr le_price)).tendsCAt

/-! ## Smoothness for normalized solutions -/

lemma Solution.smooth [Propagation] [Seeley.Theory]
    {b : Slice} {v : Wave} (hv : Solution R U b v)
    (hα : R.P.α = 1) (hd : Drained R.d (R.P.lor v) L)
    (hU : ∀ p ∈ L, U ∈ 𝓝 p)
    (hc : ∀ p ∈ L, ContDiffAt ℝ (price 0) v p)
    (hn : ∀ p ∈ L, ∀ᶠ q in 𝓝[R.d.tube] p, R.P.Nice R.d q)
    (ha : ∀ p ∈ L, SmoothNear R.P.a p)
    (hm : ∀ p ∈ L, SmoothNear R.m p)
    (hb : ∀ x, tx 0 x ∈ L → SmoothNear b x)
    (hbc : Corners R b) :
    ∀ p ∈ L, SmoothNear v p := by
  -- The absolute extension obeys `Clean` and agrees throughout the tube.
  have eq := R.d.collar.eqOn_extend v
  have hd' : Drained R.d (R.P.lor (R.d.extend v)) L := by
    refine hd.change fun _ _ => eventually_mem_nhdsWithin.mono fun q hq _ hw => ?_
    have e : R.P.metric (R.d.extend v) q = R.P.metric v q := by
      unfold Problem.metric Problem.raw
      rw [show R.d.extend v q = v q from eq hq]
    change (Cone.ofSlice (R.P.metric v q)).causal _
    rw [← e]
    exact hw
  have hs : ∀ p ∈ L, SmoothNear (R.d.extend v) p := by
    refine Propagation.smooth (b := b) hα hd' (R.d.collar.clean_extend v) ?_ ?_ ?_ ?_
    · intro p hp
      filter_upwards [hv.near_sol (hU p hp), self_mem_nhdsWithin,
        (((hc p hp).eventually (by simp)).filter_mono nhdsWithin_le_nhds)] with q h hq hc
      exact ⟨h.extend hq, R.d.collar.cd_extend_here
        (cast_le_infty _) hq hc.contDiffWithinAt⟩
    · exact fun p hp => (hn p hp).and ((ha p hp).eventually.filter_mono nhdsWithin_le_nhds)
    · refine fun x hx => ⟨hb x hx, ?_⟩
      filter_upwards [hv.near_bottom (hU _ hx), self_mem_nhdsWithin] with y he hy
      exact (eq (show tx 0 y ∈ R.d.tube by simpa [Drum.tube] using hy)).trans he
    · exact fun _ _ => eventually_mem_nhdsWithin.mono fun _ h => (hbc _ h).2
  intro p hp
  have hm' := R.d.collar.smooth_extend_here (hd.sub hp) (hm p hp)
  rw [← hv.norm, normed, Drum.extend, R.d.collar.extend_sub]
  filter_upwards [hm p hp, hm', hs p hp] with _ hm hm' hs using hm.add (hs.sub hm')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver
