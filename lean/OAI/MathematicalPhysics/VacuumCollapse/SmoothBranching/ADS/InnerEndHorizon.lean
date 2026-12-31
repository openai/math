module

public import Mathlib.Topology.Algebra.Group.Order
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# Horizon identification, maximality and observer lemmas

Abstract causal geometry of collapse: a pre-region, two extensions,
one horizon running from singular tip to wall. The concrete regions, metrics
and fields will be supplied by the gluing in `Reflect.Inner.Build`.

* `View`: geometry inputs.
* Frontier and horizon calculations (ADm).
* Strict access: a limit causal pair to a generator gives **strict**
  access to later points, in particular its corner on the wall (ADo2).
* Any embedding into another reflecting development, matching a common
  Cauchy disk and covering its past, is onto. This uses the same tip
  obstruction and emitter for all would-be frontier points. (ADm1.3)
* Physical observer consequences of the phase-volume bound at the tip
  and horizon geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

section
namespace Runaway

open Lor Set Filter Topology
open scoped ContDiff

/-- Local causality kit on a region of the conformal spacetime. -/
structure Access {M : Mfd 4} (g : Lor M) (U : Set M) : Prop extends g.GoodOn U where
  push : g.PushUp U
  openLeft {x y} : g.Chron U x y → ∀ᶠ z in 𝓝[U] x, g.Chron U z y
  openRight {x y} : g.Chron U x y → ∀ᶠ z in 𝓝[U] y, g.Chron U x z
  step {x} : x ∈ U → ∃ y, g.Chron U x y
  ray {x} : x ∈ U → ∃ p, g.Ray U p ∧ p 0 = x
  reverse {x} : x ∈ U → ∃ p, g.reverse.Ray U p ∧ p 0 = x

variable {X : Universe}

/-- Geometry for the causal proof.

Here `X.U` is the candidate greatest development; `S` and `D` are smooth
and rough extensions. This structure does **not** ask `X.MG`; it can be set
up before the maximality argument.
-/
structure View (r : Runaway X) (k : ℕ) : Prop where
  high : 30 ≤ k
  wallU : X.W.Good ∞ X.U
  wallS : X.W.Good ∞ r.S
  wallD : X.W.Good k r.D
  connS : IsConnected r.S
  connD : IsConnected r.D
  us : X.U ⊆ r.S
  sd : r.S ⊆ r.D
  closed : closure X.U ⊆ r.D
  boundary : closure X.U \ X.U = r.H.complete
  retains : r.S ∩ r.H.complete = r.retained
  past : X.h.PastSet r.D X.U
  strong : X.h.StronglyCausal r.D
  pre : Access X.h X.U
  small : Access X.h r.S
  full : Access X.h r.D
  cylinder : r.H.IsNull X.h k
  cylinder_end : r.H.NullEnd X.Ω r.D r.cut
  cylinder_phys : r.H.image = r.H.complete ∩ interior r.D
  cd : ∀ p ∈ Cylinder.domain, CdAt cyl X.M k r.H.e p
  smooth : ∀ p ∈ Cylinder.domain, p.2 ≠ r.H.star → ∀ᶠ q in 𝓝 p, CdAt cyl X.M ∞ r.H.e q
  cut : range r.cutMap ⊆ X.W.dom r.D
  panels : X.g.Panels X.phys r.H.good
  tipEnd : r.TipEnd
  escape {p} : X.h.Ray (closure X.U) p → Tendsto p atTop r.tip
  emit : ∀ i, X.g.IsEmitter X.phys true i (r.a i) (r.γ i)
  approach : ∀ i, Tendsto (fun s => (r.γ i s).base) (𝓝[<] 0) r.tip

namespace View
variable {r : Runaway X} {k : ℕ} (v : r.View k)
include v

variable {x y : X.M} {t s : ℝ} {θ : sph 2}

lemma order : 2 ≤ k := Nat.le_trans (by decide) v.high

lemma ud : X.U ⊆ r.D := v.us.trans v.sd

lemma bd (hy : y ∈ r.H.complete) : y ∈ closure X.U ∧ y ∉ X.U := v.boundary.symm.subset hy

lemma hd : r.H.complete ⊆ r.D := fun _ hy => v.closed (v.bd hy).1

lemma preUnion : X.U ∪ r.H.complete = closure X.U := by
  rw [← v.boundary, union_sdiff_self, union_eq_self_of_subset_left subset_closure]

lemma cylinder_mem (ht : t ≤ 1) : r.H.e (t, θ) ∈ r.D :=
  v.hd ⟨_, ht, rfl⟩

lemma cylinder_int (ht : t < 1) : r.H.e (t, θ) ∈ interior r.D :=
  (v.cylinder_phys.subset ⟨_, ht, rfl⟩).2

lemma isClosed : IsClosed r.H.complete := by
  have sub : r.H.image ⊆ closure X.U :=
    fun _ hx => (v.bd (v.cylinder_phys.subset hx).1).1
  rw [← v.cylinder_end.closure_eq,
    inter_eq_self_of_subset_right ((closure_minimal sub isClosed_closure).trans v.closed)]
  exact isClosed_closure

lemma inj : InjOn r.H.e Cylinder.domain :=
  injOn_iff_injective.mpr v.cylinder.embedding.injective

lemma closed_generator (θ : sph 2) (ht : t ≤ 1) :
    IsClosed ((fun s => r.H.e (s, θ)) '' Iic t) := by
  have emb : IsClosedEmbedding (Cylinder.domain.domRestrict r.H.e) :=
    ⟨v.cylinder.embedding, by rw [range_domRestrict]; exact v.isClosed⟩
  have eq : (fun s => r.H.e (s, θ)) '' Iic t =
      Cylinder.domain.domRestrict r.H.e '' (Subtype.val ⁻¹' (Iic t ×ˢ {θ})) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨(s, θ), le_trans hs ht⟩, ⟨hs, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨s, φ⟩, _⟩, ⟨hs, hφ⟩, rfl⟩
      change φ = θ at hφ
      subst φ
      exact ⟨s, hs, rfl⟩
  rw [eq]
  exact emb.isClosedMap _ ((isClosed_Iic.prod isClosed_singleton).preimage continuous_subtype_val)

variable [PathTheory]

lemma generator (θ : sph 2) : X.h.CausalOn (fun t => r.H.e (t, θ)) (Iic 1) :=
  CausalOn.of_vel
    (fun t ht => CdAt.comp (f := fun t => (t, θ)) t (v.cylinder.cd _ ht)
      (reg_line.id.cdAt.prodMk cdAt_const))
    (fun t ht => v.cylinder.causal (t, θ) ht)

lemma follow (θ : sph 2) (h : s ≤ t) (ht : t ≤ 1) :
    X.h.Causal r.D (r.H.e (s, θ)) (r.H.e (t, θ)) :=
  (v.generator θ).causal_of_le (fun _ h' => v.cylinder_mem h') h
    (fun _ ha => ha.2.trans ht)

lemma tail {P : Set X.M} (θ : sph 2) (hP : ∀ s ≤ t, r.H.e (s, θ) ∈ P) (ht : t ≤ 1) :
    X.h.reverse.Ray P (fun u => r.H.e (-(u - t), θ)) := by
  have h (u) (hu : 0 ≤ u) : -(u - t) ≤ t := by linarith
  refine ⟨(v.generator θ).reverse.reparam (φ := (· - t))
      (fun _ hu => (h _ hu).trans ht)
      (continuousOn_id.sub continuousOn_const) (fun _ _ _ _ h => by simpa),
    fun u hu => hP _ (h _ hu), fun x _ lim => ?_⟩
  have tail (a) (ha : a ≤ 1) := (v.closed_generator θ ha).mem_of_tendsto lim
    ((eventually_ge_atTop (t - a)).mono fun u hu => ⟨_, by change -(u-t) ≤ a; linarith, rfl⟩)
  obtain ⟨s, hs, rfl⟩ := tail 1 le_rfl
  obtain ⟨a, ha⟩ := exists_lt s
  obtain ⟨b, hb, e⟩ := tail a (ha.le.trans hs)
  have ne : b < s := lt_of_le_of_lt hb ha
  exact ne.ne (congrArg Prod.fst (v.inj (ne.le.trans hs) hs e))

/-! ## Chronology of the horizon -/

lemma back (h : X.h.Chron r.D x y) (hy : y ∈ X.U) : X.h.Chron X.U x y :=
  v.past.chron v.full.toGoodOn h hy

lemma before (h : X.h.Chron r.D x y) (hy : y ∈ closure X.U) : x ∈ X.U := by
  have he := eventually_nhdsWithin_iff.mp (v.full.openRight h)
  obtain ⟨_, hz, h⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually he).exists
  exact (v.back (h (v.ud hz)) hz).left_mem

lemma achronal (hx : x ∈ r.H.complete) (hy : y ∈ r.H.complete) : ¬ X.h.Chron r.D x y :=
  fun h => (v.bd hx).2 (v.before h (v.bd hy).1)

lemma light (hy : y ∈ r.H.complete) : ∀ᶠ x in r.tip, X.h.Chron r.D x y := by
  obtain ⟨⟨t, θ⟩, ht, rfl⟩ := hy
  have h := v.tipEnd.reaches ∅ isCompact_empty (empty_subset _)
  rw [sdiff_empty, v.preUnion] at h
  obtain ⟨s, hs, h⟩ := ((eventually_le_atBot t).and h).exists
  exact (h θ).mono fun _ hc => v.full.push.left (hc.mono v.closed) (v.follow θ hs ht)

omit [PathTheory] in
lemma alive : r.tip.NeBot := (v.approach false).neBot

lemma closure_future (hy : y ∈ r.H.complete) : y ∈ closure X.future := by
  have := v.alive
  obtain ⟨x, ⟨-, hx⟩, h⟩ := Filter.nonempty_of_mem (inter_mem v.tipEnd.future (v.light hy))
  refine mem_closure_iff_frequently.mpr ?_
  have hf := mem_closure_iff_frequently.mp (v.bd hy).1
  exact (hf.and_eventually (eventually_nhdsWithin_iff.mp (v.full.openRight h))).mono fun z ⟨hz, hz'⟩ =>
    ((v.back (hz' (v.ud hz)) hz).causal v.pre.toGoodOn).mem_future hx

variable [LimitAPI]

/-- Every event strictly precedes the horizon. -/
lemma sees (hx : x ∈ X.U) : ∃ y ∈ r.H.complete, X.h.Chron r.D x y := by
  obtain ⟨y, h⟩ := v.pre.step hx
  obtain ⟨p, hp, rfl⟩ := v.pre.ray h.right_mem
  rcases v.tipEnd.exit ordConnected_Ici nonempty_Ici hp.causalOn hp.mapsTo with
    ⟨y, hy, lim⟩ | tip
  · have hy : y ∈ r.H.complete :=
      hy.resolve_left (fun hu => hp.future _ hu (by simpa [upperEnd_Ici] using lim))
    exact ⟨y, hy, v.full.push.left (h.mono v.ud)
      (hp.causalOn.causal_upper ordConnected_Ici (hp.mapsTo.mono_right v.ud)
        self_mem_Ici lim (v.hd hy))⟩
  · rw [upperEnd_Ici] at tip
    let y := r.H.e (1, r.H.star)
    have hy : y ∈ r.H.complete := ⟨_, le_refl (1 : ℝ), rfl⟩
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and (tip.eventually (v.light hy))).exists
    have hz := (h.causal v.pre.toGoodOn).trans (hp.causal le_rfl ht)
    exact ⟨y, hy, v.full.push.right (hz.mono v.ud) ht'⟩

/-! ## Domain of dependence -/

omit [PathTheory] in
lemma ray_meet {p : ℝ → X.M} (hc : X.Dev) (hp : X.h.reverse.Ray X.U p)
    (hx : p 0 ∈ X.future) : ∃ t, 0 ≤ t ∧ p t ∈ X.initial := by
  obtain ⟨q, hq, e⟩ := v.pre.ray hp.zero_mem
  obtain ⟨f, hf, -, ef⟩ := hq.glue hp e
  obtain ⟨t, ht⟩ := hc.cauchy.meets hf
  rcases le_total t 0 with h | h
  · exact ⟨-t, neg_nonneg.mpr h, (show f t = p (-t) from ef h) ▸ ht⟩
  · obtain ⟨y, hy, hyx⟩ := hx
    have e : f 0 = p 0 := (ef self_mem_Iic).trans (by simp)
    have hxy := e ▸ hf.causal h
    exact ⟨0, le_rfl, (hc.cauchy.acausal hy ht hyx hxy) ▸ hy⟩

omit [PathTheory] [LimitAPI] in
lemma hit {S : Set X.M} (hs : IsPreconnected S) (hsub : S ⊆ r.D)
    (h₁ : (S ∩ X.U).Nonempty) (h₂ : (S \ X.U).Nonempty) : (S ∩ r.H.complete).Nonempty := by
  obtain ⟨x, hx, hx'⟩ := h₁
  obtain ⟨y, hy, hy'⟩ := h₂
  have hu : S ⊆ closure X.U ∪ closure (r.D \ X.U) := by
    intro z hz
    by_cases h : z ∈ X.U
    · exact .inl (subset_closure h)
    exact .inr (subset_closure ⟨hsub hz, h⟩)
  obtain ⟨z, hz, hcl, hcl'⟩ := (isPreconnected_closed_iff.mp hs) _ _
    isClosed_closure isClosed_closure hu ⟨_, hx, subset_closure hx'⟩
    ⟨_, hy, subset_closure ⟨hsub hy, hy'⟩⟩
  refine ⟨_, hz, v.boundary.subset ⟨hcl, fun h => ?_⟩⟩
  have he := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[{x | 0 ≤ X.Ω x}] z, x ∈ X.U from
    v.wallU.isOpen.mem z h)
  obtain ⟨w, ⟨hw, hw'⟩, hw''⟩ := ((mem_closure_iff_frequently.mp hcl').and_eventually he).exists
  exact hw' (hw'' (v.wallD.isOpen.subset hw))

variable {P : Set X.M}

lemma dependence (hc : X.Dev) (up : X.U ⊆ P) (pd : P ⊆ r.D) (hp : Access X.h P)
    (tails : ∀ t θ, t ≤ 1 → r.H.e (t, θ) ∈ P → ∀ s ≤ t, r.H.e (s, θ) ∈ P) :
    X.h.futureDepend P X.initial = X.future := by
  ext x
  constructor
  · rintro ⟨hx, meet⟩
    obtain ⟨p, h, rfl⟩ := hp.reverse hx
    obtain ⟨t, ht, ht'⟩ := meet _ h rfl
    by_cases hu : p 0 ∈ X.U
    · exact ⟨_, ht', v.past.causal ((h.causal le_rfl ht).of_reverse.mono pd) hu⟩
    exfalso
    obtain ⟨_, ⟨s, hs, rfl⟩, ⟨u, θ⟩, hu, he⟩ :=
      v.hit (isPreconnected_Ici.image _ h.causalOn.continuousOn)
        (h.mapsTo.image_subset.trans pd)
        ⟨_, ⟨t, ht, rfl⟩, hc.cauchy.subset ht'⟩ ⟨_, ⟨0, self_mem_Ici, rfl⟩, hu⟩
    have tail := v.tail θ (tails u θ hu (he.symm ▸ h.mapsTo hs)) hu
    obtain ⟨q, hq, e, e'⟩ := tail.prepend hs (h.causalOn.mono Icc_subset_Ici_self)
      (h.mapsTo.mono_left Icc_subset_Ici_self) (by simpa using he.symm)
    obtain ⟨a, ha, ha'⟩ := meet _ hq (e ⟨le_rfl, hs⟩)
    have ha' := hc.cauchy.subset ha'
    change u ≤ 1 at hu
    rcases le_total a s with has | hsa
    · rw [e ⟨ha, has⟩] at ha'
      have hs' := v.past ((h.causal ha has).of_reverse.mono pd) ha'
      exact (v.bd ⟨_, hu, he⟩).2 hs'
    · refine (v.bd (y := q a) ?_).2 ha'
      rw [e' hsa]
      exact ⟨_, show -(a-s-u) ≤ 1 by linarith, rfl⟩
  · intro hx
    have hu : x ∈ X.U := by obtain ⟨_, _, h⟩ := hx; exact h.right_mem
    refine ⟨up hu, ?_⟩
    rintro p h rfl
    exact v.ray_meet hc (h.mono up (fun t ht => v.past ((h.causal le_rfl ht).of_reverse.mono pd) hu)) hx

lemma beyond {m : ℕ∞ω} (hc : X.Dev) (up : X.U ⊆ P) (pd : P ⊆ r.D)
    (hw : X.W.Good m P) (conn : IsConnected P) (hp : Access X.h P)
    (tails : ∀ t θ, t ≤ 1 → r.H.e (t, θ) ∈ P → ∀ s ≤ t, r.H.e (s, θ) ∈ P) :
    X.Beyond m P (P ∩ r.H.complete) := by
  refine ⟨hw, conn, v.strong.mono pd, up, fun _ _ h => v.past (h.mono pd), ?_, ?_⟩
  · rw [← v.boundary, inter_sdiff_assoc]
  · unfold horizon
    rw [v.dependence hc up pd hp tails]
    have sub : X.future ⊆ X.U := by rintro _ ⟨_, _, h⟩; exact h.right_mem
    ext x
    constructor
    · rintro ⟨⟨hx, hcl⟩, hn⟩
      refine ⟨hx, v.boundary.subset ⟨closure_mono sub hcl, fun hu => ?_⟩⟩
      obtain ⟨y, h⟩ := v.pre.step hu
      obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
        (eventually_nhdsWithin_iff.mp (v.pre.openLeft h))).exists
      exact hn ⟨y, ((hz' (sub hz)).causal v.pre.toGoodOn).mem_future hz, h.mono up⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨⟨hx, v.closure_future hx'⟩, ?_⟩
      rintro ⟨_, hy, h⟩
      exact (v.bd hx').2 (v.back (h.mono pd) (sub hy)).left_mem

lemma beyondD (hc : X.Dev) : X.Beyond k r.D r.H.complete := by
  simpa only [inter_eq_self_of_subset_right v.hd] using
    v.beyond hc v.ud Subset.rfl v.wallD v.connD v.full
      (fun _ _ ht _ _ hs => v.cylinder_mem (hs.trans ht))

omit [PathTheory] [LimitAPI] in
lemma retained_iff (ht : t ≤ 1) : r.H.e (t, θ) ∈ r.S ↔ θ ≠ r.H.star := by
  constructor
  · intro h
    obtain ⟨q, ⟨hq, hq'⟩, e⟩ := v.retains.subset ⟨h, _, ht, rfl⟩
    obtain rfl := v.inj hq ht e
    exact hq'
  · exact fun h => (v.retains.symm.subset ⟨_, ⟨ht, h⟩, rfl⟩).1

lemma beyondS (hc : X.Dev) : X.Beyond ∞ r.S r.retained := by
  rw [← v.retains]
  refine v.beyond hc v.us v.sd v.wallS v.connS v.small (fun t θ ht h s hs => ?_)
  exact (v.retained_iff (hs.trans ht)).mpr ((v.retained_iff ht).mp h)

end View

/-! ## Strict access

A local observation: in a convex normal patch, two nontrivial continua
attached at a point y, each extending a common prompt segment z-to-y
causally without a chronological shortcut, can't branch there.
In reverse time this applies at a meeting point on a generator.
-/

private lemma no_branch {M : Mfd 4} {g : Lor M} {U S T : Set M} {y z x₁ x₂ : M}
    [NormalAPI]
    (hn : g.Normal U) (h : g.Causal U z y) (hne : z ≠ y)
    (hs : IsPreconnected S) (ht : IsPreconnected T) (hy : y ∈ S ∩ T)
    (hx₁ : x₁ ∈ S) (hne₁ : y ≠ x₁) (hx₂ : x₂ ∈ T) (hne₂ : y ≠ x₂)
    (prompt : ∀ x ∈ S ∪ T, g.Causal U y x ∧ ¬ g.Chron U z x) :
    ∃ x ∈ S ∩ T, x ≠ y := by
  have hz := h.left_mem
  have sub : S ∪ T ⊆ U := fun x hx => (prompt x hx).1.right_mem
  let e := M.chart z
  let v := Tangent.coord M e ∘ g.log U z
  let f := fun x => ‖v x‖
  have cf : ContinuousOn f U := by
    intro x hx
    have cl : ContinuousAt (g.log U z) x :=
      (hn.continuousAt_log hz hx).comp (continuousAt_const.prodMk_nhds continuousAt_id)
    have cv : ContinuousAt v x := ((Tangent.tendsto_iff z (M.mem z)).mp cl).2
    exact cv.norm.continuousWithinAt
  have iv : InjOn v U := by
    intro a ha b hb he
    have eq : g.log U z a = g.log U z b := by
      apply (Tangent.chart M z).injOn (Tangent.mem_chart (g.log U z a))
        (Tangent.mem_chart (g.log U z b))
      exact congrArg (fun w => vprod _ _ (e z, w)) he
    rw [← hn.exp_log hz ha, ← hn.exp_log hz hb, eq]
  have radial x (hx : x ∈ S ∪ T) : ∃ r ≥ (1 : ℝ), v x = r • v y ∧ f x = r * f y := by
    obtain ⟨r, hr, he⟩ := hn.log_collinear h (prompt x hx).1 (prompt x hx).2 hne
    have e : v x = r • v y := by
      have eq : g.log U z x = r • g.log U z y := Tangent.ext rfl he
      unfold v
      rw [Function.comp_apply, eq, Tangent.coord_smul]
      rfl
    exact ⟨r, hr, e, by simp [f, e, norm_smul, abs_of_pos (zero_lt_one.trans_le hr)]⟩
  have inj : InjOn f (S ∪ T) := by
    intro a ha b hb eq
    obtain ⟨r, -, hr, hr'⟩ := radial a ha
    obtain ⟨s, -, hs, hs'⟩ := radial b hb
    apply iv (sub ha) (sub hb)
    rw [hr, hs]
    rw [hr', hs'] at eq
    rcases mul_eq_mul_right_iff.mp eq with h | h
    · rw [h]
    · rw [norm_eq_zero.mp h, smul_zero, smul_zero]
  have lt x (hx : x ∈ S ∪ T) (hn : y ≠ x) : f y < f x := by
    obtain ⟨r, hr, -, e⟩ := radial x hx
    exact lt_of_le_of_ne ((le_mul_of_one_le_left (norm_nonneg _) hr).trans_eq e.symm)
      (fun eq => hn (inj (.inl hy.1) hx eq))
  rcases le_total (f x₁) (f x₂) with h | h
  · obtain ⟨a, ha, e⟩ := ht.intermediate_value hy.2 hx₂
      (cf.mono (subset_union_right.trans sub)) ⟨(lt x₁ (.inl hx₁) hne₁).le, h⟩
    obtain rfl := inj (.inr ha) (.inl hx₁) e
    exact ⟨a, ⟨hx₁, ha⟩, hne₁.symm⟩
  · obtain ⟨a, ha, e⟩ := hs.intermediate_value hy.1 hx₁
      (cf.mono (subset_union_left.trans sub)) ⟨(lt x₂ (.inr hx₂) hne₂).le, h⟩
    obtain rfl := inj (.inl ha) (.inr hx₂) e
    exact ⟨a, ⟨ha, hx₂⟩, hne₂.symm⟩

private lemma near_left {α : Type} [TopologicalSpace α] {f : ℝ → α} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) {U : Set α} (h : U ∈ 𝓝 (f b)) :
    ∃ s < b, a ≤ s ∧ MapsTo f (Icc s b) U := by
  have ha := Icc_mem_nhdsLE hab
  have hl : Tendsto f (𝓝[≤] b) (𝓝 (f b)) :=
    (hf _ (right_mem_Icc.mpr hab.le)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ha))
  obtain ⟨s, hs, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (inter_mem ha (hl h))
  exact ⟨s, hs, (h ⟨le_rfl, hs.le⟩).1.1, fun _ hz => (h hz).2⟩

private lemma near_right {α : Type} [TopologicalSpace α] {f : ℝ → α} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) {U : Set α} (h : U ∈ 𝓝 (f a)) :
    ∃ s > a, s ≤ b ∧ MapsTo f (Icc a s) U := by
  have hb := Icc_mem_nhdsGE hab
  have hl : Tendsto f (𝓝[≥] a) (𝓝 (f a)) :=
    (hf _ (left_mem_Icc.mpr hab.le)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hb))
  obtain ⟨s, hs, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (inter_mem hb (hl h))
  exact ⟨s, hs, (h ⟨hs.le, le_rfl⟩).1.2, fun _ hz => (h hz).2⟩

namespace View
variable [PathTheory] [GeoAPI] [NormalAPI]
variable {r : Runaway X} {k : ℕ} (v : r.View k)
include v

/-- Strictness from a first meeting with a generator. -/
private lemma joint {p : ℝ → X.M} {θ : sph 2} {t a : ℝ}
    (ht : t < 1) (ha : 0 < a) (e : p a = r.H.e (t, θ))
    (hp : X.h.CausalOn p (Icc 0 a)) (hm : MapsTo p (Icc 0 a) r.D)
    (first : ∀ s ∈ Ico 0 a, ∀ u ≤ t, p s ≠ r.H.e (u, θ)) :
    X.h.Chron r.D (p 0) (r.H.e (1, θ)) := by
  by_contra nc
  let f := fun s => r.H.e (s, θ)
  change p a = f t at e
  obtain ⟨B, sub, reg⟩ := v.wallD.regularNear
  have reg' : X.h.reverse.Regular 2 B :=
    (reg.of_le (by exact_mod_cast v.order)).reverse
  obtain ⟨U, hn, hy, hu⟩ := reg'.exists_normal (sub (v.cylinder_mem (θ := θ) ht.le))
    (mem_interior_iff_mem_nhds.mp (v.cylinder_int ht))
  have ho : U ∈ 𝓝 (f t) := hn.isOpen.mem_nhds hy
  have ud : U ⊆ r.D := hu.trans inter_subset_right
  obtain ⟨b, ba, b0, mp⟩ := near_left ha hp.continuousOn (e.symm ▸ ho)
  have hf := v.generator θ
  obtain ⟨d, td, hd, mf⟩ := near_right ht (hf.continuousOn.mono Icc_subset_Iic_self) ho
  have lsub (c) : Icc c t ⊆ Iic 1 := fun _ hs => hs.2.trans ht.le
  obtain ⟨r₀, hr₀⟩ := exists_lt t
  obtain ⟨c, ct, -, mf'⟩ := near_left hr₀ (hf.continuousOn.mono (lsub r₀)) ho
  have hz : X.h.reverse.Causal U (f d) (f t) :=
    ((hf.mono (fun _ hs => hs.2.trans hd)).causal td.le mf).reverse
  have ne {s} (hs : s ≤ 1) (hne : s ≠ t) : f s ≠ f t :=
    fun he => hne (congrArg Prod.fst (v.inj hs ht.le he))
  have hp' := hp.mono (Icc_subset_Icc b0 le_rfl)
  have hf' := hf.mono (lsub c)
  have nb := no_branch hn hz (ne hd td.ne')
    (isPreconnected_Icc.image p hp'.continuousOn)
    (isPreconnected_Icc.image f hf'.continuousOn)
    ⟨⟨a, ⟨ba.le, le_rfl⟩, e⟩, t, ⟨ct.le, le_rfl⟩, rfl⟩
    ⟨b, ⟨le_rfl, ba.le⟩, rfl⟩ (first b ⟨b0, ba⟩ t le_rfl).symm
    ⟨c, ⟨le_rfl, ct.le⟩, rfl⟩ (ne (ct.le.trans ht.le) ct.ne).symm
  refine (not_exists.mpr ?_) (nb ?_)
  · rintro _ ⟨⟨⟨s, hs, rfl⟩, u, hu, he⟩, ne⟩
    rcases hs.2.eq_or_lt with rfl | hs'
    · exact ne e
    · exact first s ⟨b0.trans hs.1, hs'⟩ u hu.2 he.symm
  · rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩)
    · have h₁ := hp.causal_of_le hm (b0.trans hs.1) (Icc_subset_Icc le_rfl hs.2)
      have h₂ := hp'.causal_of_le mp hs.2 (Icc_subset_Icc hs.1 le_rfl)
      exact ⟨e ▸ h₂.reverse, fun h =>
        nc (v.full.push.left (v.full.push.right h₁ (h.of_reverse.mono ud)) (v.follow θ hd le_rfl))⟩
    · exact ⟨(hf'.causal_of_le mf' hu.2 (Icc_subset_Icc hu.1 le_rfl)).reverse, fun h =>
        v.achronal ⟨(u, θ), hu.2.trans ht.le, rfl⟩ ⟨(d, θ), hd, rfl⟩ (h.of_reverse.mono ud)⟩

lemma strict_causal {x : X.M} {t : ℝ} {θ : sph 2} (hx : x ∈ X.U) (ht : t < 1)
    (h : X.h.Causal r.D x (r.H.e (t, θ))) :
    X.h.Chron r.D x (r.H.e (1, θ)) := by
  obtain ⟨p, hp, hm, rfl, e⟩ := h
  have hc := isCompact_Icc.of_isClosed_subset
    (hp.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (v.closed_generator θ ht.le))
    inter_subset_left
  obtain ⟨a, ⟨ha, u, hu, he⟩, first⟩ :=
    hc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, t, self_mem_Iic, e.symm⟩
  have hu' := lt_of_le_of_lt hu ht
  have ha' : 0 < a := by
    by_contra! h
    obtain rfl := le_antisymm h ha.1
    exact (v.bd ⟨(u, θ), hu'.le, he⟩).2 hx
  have sub : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ha.2
  exact v.joint hu' ha' he.symm (hp.mono sub) (hm.mono_left sub) fun s hs w hw e =>
    hs.2.not_ge (first ⟨sub ⟨hs.1, hs.2.le⟩, w, hw.trans hu, e.symm⟩)

lemma strict [LimitAPI] : r.Strict := by
  intro x hx t ht θ hp0
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_ultrafilter.mp hp0
  have h : ∀ᶠ p in (u : Filter (X.M × X.M)), X.h.Causal (closure X.U) p.1 p.2 :=
    (show ∀ᶠ p in (u : Filter (X.M × X.M)), X.h.Causal X.U p.1 p.2 from hu).mono
      fun _ h => h.mono subset_closure
  rcases (v.full.toGoodOn.mono v.closed).ray_or_limit isClosed_closure.isLocallyClosed
      (subset_closure hx) (continuous_fst.continuousAt.tendsto.mono_left lim) h
      with ⟨p, hp, rfl⟩ | ⟨y, hy, hxy⟩
  · have reach := (v.escape hp).eventually (v.light ⟨(1, θ), le_refl (1 : ℝ), rfl⟩)
    obtain ⟨s, hs, h⟩ := ((eventually_ge_atTop 0).and reach).exists
    exact v.full.push.right ((hp.causal le_rfl hs).mono v.closed) h
  · obtain rfl := tendsto_nhds_unique hy (continuous_snd.continuousAt.tendsto.mono_left lim)
    exact v.strict_causal hx ht (hxy.mono v.closed)

end View

end Runaway
end

open Lor Filter Set Topology
open scoped ContDiff

variable [GeoAPI] [WallGeoAPI]

namespace Wall
variable {M : Mfd 4} {W : Wall M} {D : Set M} {k : ℕ∞ω}

/-- A physical causal geodesic with a finite future parameter endpoint in
the conformal spacetime necessarily lives through that parameter (and the
endpoint is not on the wall). -/
lemma Dirichlet.lives_of_end {p : Tangent M} {x : M} {b : ℝ} (hd : W.Dirichlet k D)
    (pn : p.vec ≠ 0) (pc : W.g.normSq p ≤ 0)
    (hb : 0 < b) (live : Ico 0 b ⊆ W.g.life (interior D) p)
    (hx : x ∈ D) (lim : Tendsto (W.g.pos (interior D) p) (𝓝[<] b) (𝓝 x)) :
    W.g.Lives (interior D) p b ∧ x ∈ interior D := by
  have hp := live (left_mem_Ico.mpr hb)
  have reg := hd.phys.of_le hd.low
  suffices h : W.g.Lives (interior D) p b by
    have c : Tendsto (W.g.pos (interior D) p) (𝓝[<] b) (𝓝 (W.g.pos (interior D) p b)) :=
      (h.continuousAt_pos reg).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    rw [← tendsto_nhds_unique c lim]
    exact ⟨h, h.pos_mem⟩
  by_contra hn
  have le : upperEnd (W.g.life (interior D) p) ≤ 𝓝[<] b := by
    rw [← upperEnd_Ico hb]
    intro s hs
    obtain ⟨t, ht, h⟩ := (eventually_upperEnd (nonempty_Ico.mpr hb)).mp hs
    refine (eventually_upperEnd ⟨_, hp⟩).mpr ⟨t, live ht, fun u hu htu => h u ⟨ht.1.trans htu, ?_⟩ htu⟩
    exact lt_of_not_ge (fun h => hn ((W.g.life_ordConnected _ _).out hp hu ⟨hb.le, h⟩))
  have hb' := Lives.base_mem hp
  rcases hd.dichotomy hx with hx | hx
  · exact reg.no_endpoint hb' pn (.inl rfl) hx (lim.mono_left le)
  · exact hn ((WallGeoAPI.upper hd pn pc hb' isOpen_interior Subset.rfl hx (lim.mono_left le)).2 hb.le)

end Wall

namespace Runaway.View

variable {X : Universe} {r : Runaway X} {k : ℕ} (v : r.View k)
include v
variable {i : Bool}

section
omit [GeoAPI] [WallGeoAPI]
lemma regular : X.g.Regular 2 X.phys := v.wallU.phys.of_le v.wallU.low

lemma emap (i) : MapsTo (fun t => (r.γ i t).base) (Ioo (r.a i) 0) X.U :=
  fun _ h => interior_subset ((v.emit i).mem _ h)

variable [PathTheory]

lemma epath (i) : X.h.CausalOn (fun t => (r.γ i t).base) (Ioo (r.a i) 0) :=
  CausalOn.of_hasVelWithinAt fun _ h => ⟨_, (v.emit i).geo.hasVelWithinAt h, by
    rw [← X.W.g_causal]
    exact (v.emit i).causal _ h⟩

lemma ecausal {s t : ℝ} (hs : r.a i < s) (hle : s ≤ t) (ht : t < 0) :
    X.h.Causal X.U (r.γ i s).base (r.γ i t).base :=
  (v.epath i).causal_of_le (v.emap i) hle (Icc_subset_Ioo hs ht)

/-- Emitters signal to every horizon point. -/
lemma elight {y : X.M} {s : ℝ} (hs : s ∈ Ioo (r.a i) 0) (hy : y ∈ r.H.complete) :
    X.h.Chron r.D (r.γ i s).base y := by
  obtain ⟨t, h, ht⟩ := Filter.nonempty_of_mem (inter_mem
    ((v.approach i).eventually (v.light hy)) (Ioo_mem_nhdsLT hs.2))
  exact v.full.push.right ((v.ecausal hs.1 ht.1.le ht.2).mono v.ud) h

end

/-! ## The maximality argument

Use the same timelike emitter for every would-be frontier point. Suppose a
physical point in the closure of the embedding were missed. Strictly before
it a timelike path is already covered, by pastness. Lift; the terminal
possibilities are:

* ordinary endpoint: then this supposedly missed point was covered;
* horizon: then the emitter maps into its past. However, the image of the
  emitter cannot stay in a compact set. Indeed, then it would have a limit;
  wall is impossible by geodesicity, physical is impossible by the continuous
  extension obstruction (emitter goes to tip);
* tip: again impossible by the obstruction.

So on physical interiors the image is clopen. Hence surjectivity there, then
surjectivity even on the conformal boundary by pastness.
-/

section Maximality

variable {N : Mfd 4} {Y : Wall N} {D : Set N} {f : X.M → N}

omit [GeoAPI] [WallGeoAPI] in
lemma tip_avoid (d : Y.Basic ∞ D) (e : X.W.Emb Y ∞ X.U D f)
    {l : Filter ℝ} [NeBot l] {p : ℝ → X.M} (tip : Tendsto p l r.tip)
    {x} (hx : x ∈ interior D) (lim : Tendsto (f ∘ p) l (𝓝 x)) : False := by
  have hd := v.tipEnd.obstruction (e.phys_emb.of_le bot_le)
    isOpen_interior d.phys.toGoodOn x hx
  have h : Tendsto (f ∘ p) l (map f r.tip) := (tendsto_map.comp tip)
  exact Filter.NeBot.ne inferInstance (disjoint_self.mp (h.disjoint hd lim))

/-- Even an endpoint at the wall of the target is impossible on
the image of the timelike emitter. -/
lemma emitter_avoid (d : Y.Dirichlet ∞ D) (e : X.W.Emb Y ∞ X.U D f)
    {x} (hx : x ∈ D) (lim : Tendsto (fun t => f (r.γ true t).base) (𝓝[<] 0) (𝓝 x)) :
    False := by
  have c := v.emit true
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr c.neg
  have iso := e.phys.of_le v.wallU.one_le
  have reg := d.phys.of_le d.low
  let p := tangentMap X.M N f (r.γ true s)
  have neg : Y.g.normSq p < 0 := by
    have eq : Y.g.normSq p = -1 := (iso.bil (c.mem _ hs) _ _).trans (c.norm _ hs)
    rw [eq]; norm_num
  have ne : p.vec ≠ 0 := by rintro h; simp [normSq, h, bil] at neg
  have life (t) (ht : t ∈ Ico 0 (-s)) :
      Y.g.Lives (interior D) p t ∧ Y.g.pos (interior D) p t = f (r.γ true (s+t)).base := by
    have h : Set.uIcc s (s+t) ⊆ Ioo (r.a true) 0 := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1)]
      exact Icc_subset_Ioo hs.1 (by linarith [ht.2])
    have ht := c.geo.lives (fun _ => c.mem _) h
    have he := c.geo.flow_sub v.regular (fun _ => c.mem _) h
    rw [add_sub_cancel_left] at ht he
    refine ⟨iso.lives v.regular reg ht, (iso.map_pos v.regular reg ht).symm.trans ?_⟩
    rw [← he]
  have ht := neg_pos.mpr hs.2
  refine v.tip_avoid d.toBasic e (v.approach true)
    ((d.lives_of_end ne neg.le ht (fun _ ht => (life _ ht).1) hx ?_).2) lim
  have tend : Tendsto (s + ·) (𝓝[<] (-s)) (𝓝[<] 0) := by simp [Tendsto, map_add_left_nhdsLT]
  exact (lim.comp tend).congr' (eventually_of_mem (Ico_mem_nhdsLT ht)
    (fun t ht => (life t ht).2.symm))

variable [PathTheory] [LimitAPI]

lemma no_capture (d : Y.Dirichlet ∞ D) (gh : Y.h.GH D) (e : X.W.Emb Y ∞ X.U D f)
    {x} (cap : ∀ t ∈ Ioo (r.a true) 0, Y.h.Causal D (f (r.γ true t).base) x) :
    False := by
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr (v.emit true).neg
  have hsx := cap s hs
  have hc := gh.diamond isCompact_singleton (singleton_subset_iff.mpr hsx.left_mem)
    isCompact_singleton (singleton_subset_iff.mpr hsx.right_mem)
  have p := e.map_causalOn v.wallU.toBasic d.toBasic (v.epath true) (v.emap true)
  have m := (e.maps v.wallU.toBasic).comp (v.emap true)
  have lim := gh.strong.tendsto_upper p ordConnected_Ioo m hc
    (by rintro _ ⟨⟨_, _, h⟩, _⟩; exact h.right_mem)
  rw [upperEnd_Ioo (v.emit true).neg] at lim
  obtain ⟨y, ⟨⟨_, _, hy⟩, -⟩, lim⟩ := lim ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hs.2)).frequently.mono
    fun t ht => ⟨⟨_, rfl, p.causal_of_le m ht.1.le (Icc_subset_Ioo hs.1 ht.2)⟩,
      x, rfl, cap _ ⟨hs.1.trans ht.1, ht.2⟩⟩)
  exact v.emitter_avoid d e hy.right_mem lim

variable [Wall.CausalAPI]

lemma phys_closed (d : Y.Local ∞ D) (gh : Y.h.GH D) (e : X.W.Emb Y ∞ X.U D f)
    (past : Y.h.PastSet D (f '' X.U)) :
    interior D ∩ closure (f '' X.U) ⊆ f '' X.U := by
  rintro y ⟨hy, hy'⟩
  have high : (30 : ℕ∞ω) ≤ ∞ := by decide
  obtain ⟨p, hp, rfl, step⟩ := d.exists_line high (interior_subset hy)
  have rel := e.relOpen_image v.wallU.toBasic d.toBasic
  have hm : MapsTo p (Iio 0) (f '' X.U) := by
    intro t ht
    have he := eventually_nhdsWithin_iff.mp (d.eventually_chron_right high (step ht))
    obtain ⟨z, hz, h⟩ := ((mem_closure_iff_frequently.mp hy').and_eventually he).exists
    exact past ((h (rel.subset hz)).causal d.goodOn) hz
  let : Nonempty X.M := ⟨X.σ 0⟩
  obtain ⟨g, inv, left⟩ := e.exists_inverse v.wallU.toBasic d.toBasic
  have right : EqOn (f ∘ g ∘ p) p (Iio 0) := by
    intro t ht
    obtain ⟨x, hx, e⟩ := hm ht
    simp only [Function.comp_apply, ← e, left hx]
  have lim : Tendsto (f ∘ g ∘ p) (𝓝[<] 0) (𝓝 (p 0)) :=
    ((hp.causalOn.continuousOn.continuousAt univ_mem).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall right.symm)
  have im := d.toBasic.mono rel
  have m := (inv.maps im).comp hm
  have ex := v.tipEnd.exit ordConnected_Iio nonempty_Iio
    (inv.map_causalOn im v.wallU.toBasic (hp.causalOn.mono (subset_univ _)) hm) m
  rw [upperEnd_Iio] at ex
  rcases ex with ⟨x, hx | hx, ht⟩ | tip
  · have l := (e.cdNear.cdAt hx).continuousAt.tendsto.comp ht
    exact ⟨x, hx, tendsto_nhds_unique l lim⟩
  · have l : Tendsto (g ∘ p) (𝓝[<] 0) (𝓝[r.D] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, eventually_nhdsWithin_of_forall (m.mono_right v.ud)⟩
    refine (v.no_capture d.toDirichlet gh e (x := p 0) fun _ hs => ?_).elim
    obtain ⟨t, ht, h⟩ := (eventually_mem_nhdsWithin.and (l.eventually
      (v.full.openRight (v.elight hs hx)))).exists
    have cap := e.map_causal v.wallU.toBasic d.toBasic ((v.back h (m ht)).causal v.pre.toGoodOn)
    exact (show f ((g ∘ p) t) = p t from right ht) ▸ cap |>.trans (hp.causal (le_of_lt ht))
  · exact (v.tip_avoid d.toBasic e tip hy lim).elim

/-- Onto criterion for the greatest-development argument. -/
lemma onto {σ : V 3 → X.M} {τ : V 3 → N}
    (d : Y.Whole D τ) (here : X.W.Whole X.U σ)
    (e : X.W.Emb Y ∞ X.U D f)
    (matchSlice : EqOn (f ∘ σ) τ disk)
    (covered : Y.h.past D (τ '' disk) ⊆ f '' X.U) :
    f '' X.U = D := by
  have rel := e.relOpen_image v.wallU.toBasic d.toBasic
  have past : Y.h.PastSet D (f '' X.U) := by
    intro x y h hy
    rcases d.past_or_future h.left_mem with hp | hf
    · exact covered hp
    · exact d.mem_smaller (here.image d.toLocal e) rel.subset matchSlice.image_eq hf hy h
  have cl := v.phys_closed d.toLocal d.gh e past
  have inside : interior D ⊆ f '' X.U := by
    have pc := d.interior_preconnected d.connected.isPreconnected
    have split : interior D ⊆ interior (f '' X.U) ∪ (closure (f '' X.U))ᶜ :=
      fun x hx => (em _).imp_left (fun h => rel.interior_eq.symm.subset ⟨cl ⟨hx, h⟩, hx⟩)
    rcases pc.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) split with h | h
    · exact h.trans interior_subset
    · obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (v.emit true).neg
      exact (h (e.phys.mapsTo ((v.emit true).mem _ ht))
        (subset_closure ⟨_, v.emap true ht, rfl⟩)).elim
  refine rel.subset.antisymm (fun x hx => ?_)
  have high : (30 : ℕ∞ω) ≤ ∞ := by decide
  obtain ⟨p, -, rfl, st⟩ := d.exists_line high hx
  have step := st (show (0 : ℝ) < 1 from zero_lt_one)
  have he := eventually_nhdsWithin_iff.mp (d.eventually_chron_right high step)
  obtain ⟨y, hy, h⟩ := ((mem_closure_iff_frequently.mp (d.closure step.right_mem)).and_eventually he).exists
  exact past ((h (interior_subset hy)).causal d.goodOn) (inside hy)

end Maximality

end Runaway.View

/-! ## Initial observer slice -/

section
open SmoothBranching.Extensions
omit [GeoAPI] [WallGeoAPI]

private noncomputable def rho (a : ℝ) (x : V 3) : ℝ := 1 + a * (x ⬝ᵥ x)

private noncomputable def fold (a : ℝ) (x : V 3) : V 3 := (Real.sqrt (rho a x))⁻¹ • x

private lemma rho_pos (x : V 3) : 0 < rho 1 x := by
  rw [rho, ← rad_sq]
  positivity

private lemma rho_disk {x : V 3} : 0 < rho (-1) x ↔ x ∈ interior disk := by
  rw [rho, ← rad_sq, mem_interior_disk]
  constructor <;> intro h <;> nlinarith [rad_nonneg x]

private lemma unfold_fold {a x} (hx : 0 < rho a x) :
    0 < rho (-a) (fold a x) ∧ fold (-a) (fold a x) = x := by
  have h := Real.sqrt_pos_of_pos hx
  have he : rho (-a) (fold a x) = (rho a x)⁻¹ := by
    conv_lhs =>
      rw [rho, fold, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (x ⬝ᵥ x), ← pow_two, inv_pow, Real.sq_sqrt hx.le]
    field_simp
    unfold rho
    ring
  rw [he, fold, he, fold, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  exact ⟨inv_pos.mpr hx, rfl⟩

private lemma cd_fold {a x} {k : ℕ∞ω} (hx : 0 < rho a x) :
    CdAt (flat 3) (flat 3) k (fold a) x := by
  rw [cdAt_flat_iff]
  have cr : ContDiffAt ℝ k (rho a) x := contDiffAt_const.add
    (contDiffAt_const.mul (contDiffAt_id.dotProduct contDiffAt_id))
  exact ((cr.sqrt hx.ne').inv (Real.sqrt_pos_of_pos hx).ne').smul contDiffAt_id

variable {X : Universe}

lemma Universe.initialSlice (h : X.Dev) :
    X.g.InitialSlice X.baseSlice ∧ IsEmbedding X.baseSlice ∧
      range X.baseSlice = X.initial ∩ X.phys := by
  have i (x : V 3) := unfold_fold (rho_pos x)
  have mem x := rho_disk.mp (i x).1
  have cd : Cd (flat 3) (flat 3) ∞ (fold 1) := fun x => cd_fold (rho_pos x)
  have inv : Function.LeftInverse (fold (-1)) (fold 1) := fun x => (i x).2
  have det x : (jac (flat 3) (flat 3) (fold 1) x).det ≠ 0 := by
    have h := congrArg Matrix.det (jac_comp x (cd_fold (i x).1) (cd_fold (rho_pos x)))
    rw [inv.id, jac_id, Matrix.det_one, Matrix.det_mul] at h
    exact right_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  have span := h.whole.span
  have sec x := span.precomp (B' := {x}) isCompact_singleton
    (fun x _ => interior_subset (mem x)) inv.injective.injOn (cdNear_of_cd cd) (fun z _ => det z)
  have eq : X.baseSlice = X.σ ∘ fold 1 := by funext x; simp [baseSlice, fold, rho]
  rw [eq]
  refine ⟨⟨fun x => ((sec x).cd.cdAt rfl).of_le h.low, fun x => (sec x).phys rfl⟩, ?_, ?_⟩
  · have := isCompact_iff_compactSpace.mp isCompact_disk
    have emb : IsEmbedding (disk.domRestrict X.σ) := (span.cd.continuousOn.domRestrict.isClosedEmbedding
      (injOn_iff_injective.mp span.injOn)).isEmbedding
    have cb : ContinuousOn (fold (-1)) (interior disk) :=
      fun x hx => (cd_fold (k := 1) (rho_disk.mpr hx)).continuousAt.continuousWithinAt
    have emb' : IsEmbedding (fun x => (⟨fold 1 x, mem x⟩ : interior disk)) :=
      IsEmbedding.of_leftInverse (fun x => (i x).2) cb.domRestrict (cd.continuous.subtype_mk mem)
    exact (emb.comp (IsEmbedding.inclusion interior_subset)).comp emb'
  · refine Subset.antisymm (range_subset_iff.mpr fun x => ⟨⟨_, interior_subset (mem x), rfl⟩,
      h.whole.maps_interior (mem x)⟩) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    rcases disk_cases hx with hx | ⟨θ, rfl⟩
    · have ex := (unfold_fold (rho_disk.mpr hx)).2
      rw [neg_neg] at ex
      exact ⟨_, congrArg X.σ ex⟩
    · exact ((h.pos hx').ne' (h.whole.boundary θ).2).elim

end

/-! ## Observer exit -/

namespace Runaway
variable {X : Universe}

/-- Phase-volume and lifetime input for trajectories lost to the tip.
We only use this on timelike geodesics for observer exit. -/
structure Guard (r : Runaway X) : Prop where
  finite : ∀ p : Tangent X.M, p.base ∈ X.phys → X.g.Time p →
    Tendsto (X.g.pos X.phys p) (upperEnd (X.g.life X.phys p)) r.tip →
    BddAbove (X.g.life X.phys p)
  avoid : ∀ reg : Reg X.M 2,
    ∃ S, (X.M.TM reg).Null 6 S ∧
      ∀ p : Tangent X.M, p.base ∈ X.phys → X.g.UnitTime p →
        Tendsto (X.g.pos X.phys p) (upperEnd (X.g.life X.phys p)) r.tip →
        ∃ t, X.g.Lives X.phys p t ∧ X.g.flow X.phys p t ∈ S
  almost : X.M.Null 3 (r.H.image \ r.H.good)

namespace View
variable {r : Runaway X} {k : ℕ} (v : r.View k)
include v

section
omit [GeoAPI] [WallGeoAPI]

lemma ctx (h : X.Dev) : X.g.ObserverCtx (interior r.D) X.phys X.baseSlice :=
  ⟨(X.initialSlice h).1, v.wallD.phys.of_le v.wallD.low, isOpen_interior,
   (X.initialSlice h).2.2.subset.trans inter_subset_right, interior_mono v.ud⟩

lemma phys_eq : X.phys = X.U ∩ interior r.D :=
  (v.wallU.isOpen.mono v.ud v.wallD.isOpen.subset).interior_eq

omit v in
lemma same : X.g.SameCones X.h := ⟨X.W.g_time, X.W.g_causal⟩

lemma phys_past : X.g.PastSet (interior r.D) X.phys := by
  rintro x y ⟨p, hp, m, rfl, rfl⟩ hy
  rw [same.causalOn] at hp
  have h := v.past ⟨p, hp, m.mono_right interior_subset, rfl, rfl⟩ (interior_subset hy)
  exact v.phys_eq.symm.subset ⟨h, m ⟨le_rfl, zero_le_one⟩⟩

lemma phys_frontier : interior r.D ∩ frontier X.phys = r.H.image := by
  have cl : closure X.phys = closure X.U :=
    (closure_mono interior_subset).antisymm (closure_minimal v.wallU.closure isClosed_closure)
  rw [v.cylinder_phys, ← v.boundary, (show IsOpen X.phys from isOpen_interior).frontier_eq, cl, v.phys_eq]
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff]
  tauto

lemma phys_retains : interior r.S ∩ r.H.image = r.H.good := by
  rw [(v.wallS.isOpen.mono v.sd v.wallD.isOpen.subset).interior_eq]
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, ⟨t, θ⟩, ht, rfl⟩
    exact ⟨_, ⟨ht, (v.retained_iff (le_of_lt ht)).mp hx⟩, rfl⟩
  · rintro ⟨⟨t, θ⟩, ⟨ht, hn⟩, rfl⟩
    exact ⟨⟨(v.retained_iff ht.le).mpr hn, v.cylinder_int ht⟩, _, ht, rfl⟩

end

variable [PathTheory]

lemma time_end {p : Tangent X.M} (hp : p.base ∈ X.phys) (ht : X.g.Time p) :
    (∃ x ∈ interior r.D, Tendsto (X.g.pos X.phys p) (upperEnd (X.g.life X.phys p)) (𝓝 x) ∧
      BddAbove (X.g.life X.phys p)) ∨
    Tendsto (X.g.pos X.phys p) (upperEnd (X.g.life X.phys p)) r.tip := by
  have neg : X.g.normSq p < 0 := (v.regular.good _ hp).neg ht
  have ne : p.vec ≠ 0 := by rintro h; simp [normSq, h, bil] at neg
  have h0 := v.regular.lives_zero hp
  have geo := v.regular.geoOn_flow p
  have ord := X.g.life_ordConnected X.phys p
  have path : X.h.CausalOn (X.g.pos X.phys p) (X.g.life X.phys p) := by
    rw [← same.causalOn]
    exact CausalOn.of_hasVelWithinAt fun _ hs => ⟨_, geo.hasVelWithinAt hs,
      Lives.isCausal hs v.regular ((v.regular.good _ hp).causal_of_time ht)⟩
  refine (v.tipEnd.exit ord ⟨_, h0⟩ path (mapsTo_pos.mono_right interior_subset)).imp_left ?_
  rintro ⟨x, hx, lim⟩
  have xd := v.closed (v.preUnion.subset hx)
  have sub := interior_mono v.ud
  rcases v.wallD.dichotomy xd with xi | xf
  · obtain ⟨b, hb, -⟩ := geo.endpoint (v.wallD.phys.of_le v.wallD.low) (mapsTo_pos.mono_right sub)
      ord h0 (by rw [flow_zero]; exact ne) xi (.inl rfl) lim
    have := upperEnd_neBot (show (X.g.life X.phys p).Nonempty from ⟨_, h0⟩)
    exact ⟨x, xi, lim, b, fun s hs => ge_of_tendsto hb (upperEnd_ge hs)⟩
  · exact (neg.ne (WallGeoAPI.upper v.wallD.toDirichlet ne neg.le hp
      isOpen_interior sub xf lim).1).elim

lemma finite (guard : r.Guard) (p : Tangent X.M) (hp : p.base ∈ X.phys) (ht : X.g.Time p) :
    BddAbove (X.g.life X.phys p) := by
  rcases v.time_end hp ht with ⟨_, _, _, h⟩ | tip
  · exact h
  · exact guard.finite _ hp ht tip

lemma observers [ObserverAPI] (guard : r.Guard) (h : X.Dev) :
    X.g.ObserverExit (interior r.S) X.phys r.H.good X.baseSlice := by
  have ctx := v.ctx h
  have obs : X.g.ObserverExit (interior r.D) X.phys r.H.image X.baseSlice := by
    obtain ⟨S, hS, avoid⟩ := guard.avoid ctx.regular.reg₂
    rw [← v.phys_frontier]
    apply ctx.observerExit v.phys_past hS
    intro p hp hu
    have hp := ctx.initial hp
    rcases v.time_end hp hu.1 with ⟨x, hx, lim, -⟩ | tip
    · exact .inl ⟨x, hx, lim⟩
    · exact .inr ⟨guard.finite _ hp hu.1 tip, avoid _ hp hu tip⟩
  apply obs.restrict ctx v.phys_past isOpen_interior (interior_mono v.us) (interior_mono v.sd)
    _ _ _ guard.almost
  · rw [← v.phys_retains]; exact inter_subset_right
  · rw [← v.phys_retains]; exact inter_subset_left
  · rw [← v.phys_retains]
    exact fun x hx => inter_mem (nhdsWithin_le_nhds (isOpen_interior.mem_nhds hx.1)) self_mem_nhdsWithin

end View
end Runaway

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
