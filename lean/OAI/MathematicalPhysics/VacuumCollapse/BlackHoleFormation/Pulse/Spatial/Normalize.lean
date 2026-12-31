module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Normal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.LocalTwin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Unzoom

/-!
# Normalization across the two wings
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Filter SmoothBranching.Ultra
open scoped Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Dropping orders in wing costs
-/

namespace Estimate.O

variable {j k : ℕ} {w : Wing} {A d α : Hy ℝ} {a : Hy (V 3)}
    {H : Hy (Bool → Crit)} {P : Hy (Pt → Prop)}

lemma crit_drop (h : O α (critCost d k H)) (le : j ≤ k) :
    O α (critCost d j H) :=
  critCost_iff.mpr fun _ hw hr => (critCost_iff.mp h _ hw hr).of_le le

lemma interior_drop {s : Hy (Bool → Raw)}
    (h : O α (interiorCost w P a d k H s)) (le : j ≤ k) :
    O α (interiorCost w P a d j H s) :=
  interiorCost_iff.mpr fun _ hp hr hx =>
    let ⟨u,v⟩ := interiorCost_iff.mp h _ hp hr hx
    ⟨u.of_le le,v.of_le le⟩

lemma seam_drop {s : Hy (Bool → Pt → Pt)}
    (h : O α (seamCost A a d k s)) (le : j ≤ k) :
    O α (seamCost A a d j s) := by
  simp only [seamCost, Estimate.o_all, Estimate.o_jet] at h ⊢
  exact fun p hp => (h p hp).of_le le

lemma seed_double {s : Hy (Bool → Seed)} (h : O α (seedCost w A a d k s)) (i : Bool) :
    O α (seedCost w A a d k (fun _ => s i)) := by
  simp only [seedCost, critCost, Estimate.o_all, Estimate.o_both, Estimate.o_jet] at h ⊢
  exact ⟨fun p hp => .single ((h.1 p hp).member i),
    fun p hp => ⟨.single ((h.2.1 p hp).1.member i), .single ((h.2.1 p hp).2.member i)⟩,
    fun p hp => ⟨.single ((h.2.2 p hp).1.member i), .single ((h.2.2 p hp).2.member i)⟩⟩

end Estimate.O

/-!
## Package the a priori wing estimate over all partial solutions
-/

/-- All pairs of partial solutions, also allowing data from the
same seed twice (for a one-solution continuation criterion). -/
def forPartial (w : Wing) (A : ℝ) (a : V 3) (d : ℝ) (k : ℕ)
    (seeds : Bool → Seed) : Estimate :=
  .both (critCost d k (fun i => (seeds i).crit)) <|
  .all (fun _ : Box => True) fun b =>
    .all (fun s => ∀ i, Partial w A (seeds i) b (s i)) fun s =>
      .both (.exactOnly (∀ i, Safe (b.Within w) (s i)))
        (interiorCost w (b.Within w) a d k (fun i => (seeds i).crit) s)

lemma WingTheory.allEstimate [WingTheory]
    {w : Wing} {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ} (r : Regime A a d α)
    {k : ℕ} {seeds : Hy (Bool → Seed)}
    (h : Ev (∀ i, Seed.Ok w A (seeds i)))
    (cost : Estimate.O α (seedCost w A a d (k+36) seeds)) :
    Estimate.O α (forPartial w A a d k seeds) := by
  unfold forPartial
  rw [Estimate.o_both]
  refine ⟨(seedCost_iff.mp cost).1.crit_drop (by omega), ?_⟩
  rw [Estimate.o_all]
  intro b _
  rw [Estimate.o_all]
  intro s hs
  rw [Estimate.o_both, Estimate.o_exactOnly]
  exact WingTheory.estimate r h cost hs

/-!
## Get the continuation criterion from the normalized estimates

Here we are back at standard scale. On compact subsets of a truncated
wing with x positive, the lens used to state the estimates is
nondegenerate, as is rescaling the state. Thus a uniform cost bound
implies uniform ordinary C^k bounds. We do this for a fixed input;
in particular there is no issue of uniform regularity at x=0.
-/

section

open Set
open scoped ContDiff
open AP hiding Pt

lemma criterion_of_cost [KP.ModelTheory]
    {A : ℝ} (ha : 1 ≤ A) {w : Wing} {seed : Seed} (ok : seed.Ok w A)
    {a : V 3} {d C : ℝ} {j k : ℕ} (le : j ≤ k)
    (bound : (forPartial w A a d k (fun _ => seed)).holds C) :
    Criterion j w A seed where
  large := ha
  ok := ok
  safe {b s} sol := (bound.2 b trivial (fun _ => s) (fun _ => sol)).1 false
  bounds {b s} sol {p} pb {z} near hq hx := by
    have boundO : Estimate.O 1 (forPartial w A a d k (fun _ => seed)) :=
      ⟨C, .of_forall (by simpa only [abs_one, mul_one] using bound)⟩
    simp only [forPartial, Estimate.o_both, Estimate.o_all] at boundO
    have hc := (boundO.2 b (.of_forall trivial) (fun _ => s) (sol.mono fun h _ => h)).2
    have tw := twin_local_gen hc boundO.1 (sol.mono fun h _ => h.equiv) near hq
      ((sol.and pb).mono fun h => ⟨h.1.box.depth_mem h.2.1, h.2.2.2⟩)
      (pb.mono fun h _ hu => ⟨h.1,h.2.1,hu⟩) (near.fst.snd.ev_pos hx) (fun _ => hx)
    exact ((tw.unzoom_pt (s := fun _ x => s x.ap) near.fst.snd hx.ne').of_le le).left

end

/-!
## Continuation under normalized input bounds
-/

/-- Consistent choice of whole-wing solution whenever one exists. -/
def crossing (w : Wing) (A : ℝ) (seed : Seed) : Raw :=
  Classical.epsilon (Extends w A seed)

theorem whole_cost
    {w : Wing} {A d C : ℝ} {a : V 3} {seeds : Bool → Seed} {s : Bool → Raw}
    {k : ℕ} (ha : 0 < A)
    (hc : (forPartial w A a d k seeds).holds C)
    (he : ∀ i, Extends w A (seeds i) (s i)) :
    (∀ i, Safe (w.domain A) (s i)) ∧
    (interiorCost w (w.domain A) a d k (fun i => (seeds i).crit) s).holds C := by
  have trunc (r) (hr : 1 ≤ r) (i) :
      Partial w A (seeds i) (w.grow A r) (s i) := by
    have hsub : ∀ p, (w.grow A r).Within w p → w.domain A p :=
      fun _ hp => hp.domain (Wing.grow_ok hr) ha rfl
    exact ⟨⟨Wing.grow_ok hr, rfl⟩, {
        cd := fun p hp => (he i).works.cd p (hsub p hp)
        full := fun p hp => (he i).works.full p (hsub p hp)
        equiv := fun p hp => (he i).works.equiv p (hsub p hp)
      }, fun p _ => (he i).band p, fun p hp => (he i).foot p (hsub p hp), (he i).equiv⟩
  constructor
  · intro i p hp
    obtain ⟨r, hr, hp'⟩ := Wing.covers ha hp
    exact (hc.2 _ trivial s (trunc r hr)).1 i p (hp'.self_of_nhds hp)
  · rintro p ⟨hp, hq, hx⟩
    obtain ⟨r, hr, hp'⟩ := Wing.covers ha hp
    exact (hc.2 _ trivial s (trunc r hr)).2 p ⟨hp'.self_of_nhds hp, hq, hx⟩

/-- Extend across one whole wing with estimates. -/
theorem crossings [WingTheory] [ContinuationTheory] [AP.KP.ModelTheory]
    (k : ℕ) :
    ∃ m, k ≤ m ∧
    ∀ {w : Wing} {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ}, Regime A a d α →
    ∀ {seeds : Hy (Bool → Seed)},
    Ev (∀ i, Seed.Ok w A (seeds i)) →
    Estimate.O α (seedCost w A a d m seeds) →
    Ev (∀ i, Extends w A (seeds i) (crossing w A (seeds i))) ∧
    Ev (∀ i, Safe (w.domain A) (crossing w A (seeds i))) ∧
    Estimate.O α (interiorCost w (w.domain A) a d k (fun i => (seeds i).crit)
      (fun i => crossing w A (seeds i))) := by
  obtain ⟨j, hj⟩ := ContinuationTheory.existence
  refine ⟨max k j + 36, by omega, ?_⟩
  intro w A a d α r seeds ok cost
  have ha : Ev (1 ≤ A) := near_atTop.mp r.large 1
  have ext (i : Bool) : Ev (Extends w A (seeds i) (crossing w A (seeds i))) := by
    have dbl := cost.seed_double i
    have di : Ev (∀ _ : Bool, Seed.Ok w A (seeds i)) := ok.mono fun ho _ => ho i
    obtain ⟨C, hc⟩ := WingTheory.allEstimate r (seeds := fun _ => seeds i) di dbl
    filter_upwards [ha, ok, hc] with _ ha ho hc
    exact Classical.epsilon_spec (hj (criterion_of_cost ha (ho i) (le_max_right ..) hc))
  have he : Ev (∀ i, Extends w A (seeds i) (crossing w A (seeds i))) :=
    eventually_all.mpr ext
  obtain ⟨C, hc⟩ := WingTheory.allEstimate r ok cost
  refine ⟨he, ?_, Estimate.O.interior_drop ⟨C, ?_⟩ (le_max_left k j)⟩
  · filter_upwards [ha, hc, he] with _ ha hc he
    exact (whole_cost (zero_lt_one.trans_le ha) hc he).1
  · filter_upwards [ha, hc, he] with _ ha hc he
    exact (whole_cost (zero_lt_one.trans_le ha) hc he).2

/-!
## Extraction of a fixed aperture threshold
-/

namespace Estimate

/-- If an estimate holds at every unlimited aperture `A` with
an infinitesimal size, it still holds (with infinitesimal size)
at each sufficiently large *standard* aperture. `X` packages the
auxiliary arguments over which the estimate is uniform.

Extract an ordinary estimate from an ultrapower one. We take size
sufficiently small, aperture and multiplicative factor sufficiently large
independently; this estimate then implies the fixed-aperture one. -/
theorem fix_aperture {X : Type} (before after : ℝ → X → Estimate)
    (h : ∀ (A : Hy ℝ), Near atTop A → ∀ r : Hy ℝ, Ev (0 < r) → r ≺ 1 →
      ∀ x : Hy X, O r (before A x) → O r (after A x)) :
    ∀ᶠ (A : ℝ) in atTop, ∀ r : Hy ℝ, Ev (0 < r) → r ≺ 1 →
      ∀ x : Hy X, O r (before A x) → O r (after A x) := by
  have e : ∀ᶠ z : ℝ × ℝ × ℝ in atTop ×ˢ (atTop ×ˢ 𝓝 0),
      0 < z.2.2 → ∀ x, (before z.1 x).holds |z.2.2| →
        (after z.1 x).holds (z.2.1 * |z.2.2|) := by
    apply eventually_iff_near.mpr
    intro z hz
    simp only [ev_imp, ev_forall]
    intro hp x hx
    have ht := hz.tendsto
    have out := h z.1 ht.fst z.2.2 hp (near_zero_iff.mp ht.snd.snd) x
      ⟨1, by simpa only [one_mul]⟩
    exact (o_iff ..).mp out z.2.1 ht.snd.fst
  filter_upwards [e.curry] with A e
  obtain ⟨D,hD⟩ := e.curry.exists
  rintro r hr tiny x ⟨C,hC⟩
  let b := max C 1
  have pos : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  have near := (Near.const b).mul (near_zero_iff.mpr tiny)
  rw [mul_zero] at near
  refine ⟨D*b, ?_⟩
  filter_upwards [hr,hC,near.ev hD] with _ hr hx gate
  specialize gate (mul_pos pos hr) x
  rw [abs_mul, abs_of_pos pos] at gate
  rw [mul_assoc]
  exact gate ((before A x).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) hx)

end Estimate

/-!
## Proof of normalized spatial solution theorem

Pay the derivative loss in the second wing, in the change of AP gauge,
and then in the first wing. The resulting total budget depends only on
the desired order. We then pass from the unlimited-aperture result to a
large standard aperture.
-/

section

variable [recipe : SeamTheory]

def plan (A : ℝ) (a : V 3) (s : Sent) : Wings :=
  let p := crossing .past A s.seed
  { raw := fun
      | .past => p
      | .future => crossing .future A (SeamTheory.recipe.seed a p s.crit)
    seam := SeamTheory.recipe.transition a p }

/-- Free parameters and inputs; we want a uniform estimate. -/
structure Trial where
  a : V 3
  d : ℝ
  input : Bool → Sent

def before (K : ℕ) (A : ℝ) (x : Trial) : Estimate :=
  .both (.bound (‖x.a‖ ^ 2)) <|
  .both (.exactOnly (0 < x.d ∧ x.d ≤ 1)) <|
  .both (.exactOnly (∀ i, Sent.Ok A (x.input i))) <|
  .both (seedCost .past A x.a x.d K (fun i => (x.input i).seed))
    (critCost x.d K (fun i => (x.input i).crit))

def after (k : ℕ) (A : ℝ) (x : Trial) : Estimate :=
  let y := fun i => plan A x.a (x.input i)
  .both (.exactOnly (∀ i, Wings.Ok A (y i))) <|
  .both (.exactOnly (∀ i, Wings.Back recipe A x.a (y i))) <|
  .both (.exactOnly (∀ i, Extends .past A (x.input i).seed ((y i).raw .past))) <|
  .both (interiorCost .past (Wing.past.domain A) x.a x.d k
          (fun i => (x.input i).seed.crit) (fun i => (y i).raw .past)) <|
  .both (interiorCost .future (Wing.future.domain A) (-x.a) x.d k
          (fun i => (x.input i).crit) (fun i => (y i).raw .future))
    (seamCost A x.a x.d k (fun i => (y i).seam))

variable [WingTheory] [ContinuationTheory] [AP.KP.ModelTheory]

theorem fixed (k : ℕ) :
    ∃ K, k ≤ K ∧ ∀ᶠ (A : ℝ) in atTop, ∀ α : Hy ℝ, Ev (0 < α) → α ≺ 1 →
      ∀ x : Hy Trial, Estimate.O α (before K A x) → Estimate.O α (after k A x) := by
  obtain ⟨m, km, second⟩ := crossings k
  obtain ⟨K, mK, first⟩ := crossings (m + 20)
  refine ⟨K, by omega, Estimate.fix_aperture (before K) (after k) ?_⟩
  intro A ha α pos small x
  simp only [before, after, Estimate.o_both, Estimate.o_bound, Estimate.o_exactOnly]
  rintro ⟨spin, pair, ok, past, future⟩
  have r : Regime A x.a x.d α := ⟨⟨pair, pos, small, spin⟩, ha⟩
  have r' : Regime A (-x.a) x.d α := { r with spin := by simpa only [norm_neg] using spin }

  obtain ⟨ep, hp, cp⟩ := first (w := .past) (A := A) (a := x.a) (d := x.d)
    (α := α) (seeds := fun i => (x.input i).seed) r (ok.mono fun h i => (h i).seed) past

  obtain ⟨okf, glue, futureCost, seam, robust⟩ := SeamTheory.estimate (k := m) r
    (ep.mono fun h i => (h i).works)
    (ok.mono fun h i => ⟨(h i).seed.good, (h i).good, (h i).flip⟩)
    ((seedCost_iff.mp past).1.crit_drop mK) (future.crit_drop (by omega)) cp

  obtain ⟨ef, hf, cf⟩ := second r' okf futureCost

  have back : Ev (∀ i, Wings.Back recipe A x.a (plan A x.a (x.input i))) := by
    filter_upwards [robust, ef] with _ robust ef
    exact fun i => ⟨robust i, (ef i).band, rfl⟩
  refine ⟨?_, back, ep, cp.interior_drop (by omega), cf, seam.seam_drop km⟩
  filter_upwards [ep, hp, glue, ef, hf] with _ ep hp glue ef hf
  intro i
  exact {
    works
      | .past => (ep i).works
      | .future => (ef i).works
    equiv
      | .past => (ep i).equiv
      | .future => (ef i).equiv
    safe
      | .past => hp i
      | .future => hf i
    seam := glue i _ (ef i).band
  }

public theorem normalTheory : NormalTheory where
  solve k := by
    obtain ⟨K, kK, h⟩ := fixed k
    filter_upwards [h] with A h
    refine ⟨K, kK, plan A, recipe, ?_⟩
    intro a d α r s ok past future
    have h := h α r.pos r.small ⟨a, d, s⟩
    simp only [before, after, Estimate.o_both, Estimate.o_bound, Estimate.o_exactOnly] at h
    exact h ⟨r.spin, r.pair, ok, past, future⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
