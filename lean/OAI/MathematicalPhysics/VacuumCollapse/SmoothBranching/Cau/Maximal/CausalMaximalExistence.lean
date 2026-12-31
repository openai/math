module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.TrueSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.LorGlue

/-!
# Existence of the maximal development

We finish the Choquet-Bruhat–Geroch theorem (`CBG`, `CBG40`).
Compare [V, §§A6.3–5]. In `Maximal` we developed the maximal-overlap
relation, with its key closedness property, and gave a criterion for
one model to embed into another in terms of observer launches.

Here:
* Cauchy gluing tools.
* Amalgamation: we glue a countable family of models into a vacuum
  spacetime with a common Cauchy surface. This uses the closed graph
  theorem to get Hausdorff.
* Classical case: we select a countable subfamily of the class of
  developments, dominating in the sense of coverage of observer
  launches. Their amalgamation is maximal. We derive extended
  universal properties, including for partial data.
* For data admitting a smooth development, the classical maximal
  development also has a smooth model: smoothability propagates
  to the whole spacetime.

As in `Maximal`, the namespace `Cau.Maximal` is internal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal

set_option autoImplicit false

noncomputable section

open Lor Set Filter Topology
open scoped ContDiff Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Gluing principles

We use two principles for Cauchy sets.

* They glue across an open cover if i) they agree on the overlaps,
  ii) their futures (relative to each patch) also agree there.
  This is used for amalgamation.
* If O is an open region in U, sharing a Cauchy set, then any Cauchy
  set in O is Cauchy in U too. This will let us change marking.
-/

public section GluePrinciples

variable {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {O U S T : Set M} {W : Set N}
  {f : M → N} {k : ℕ∞ω}

lemma copy_future [PathCalc] (hf : g.IsoEmb h k U W f) (hs : S ⊆ U) :
    h.future (f '' U) (f '' S) = f '' g.future U S := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, haz⟩
    have : Nonempty M := ⟨a⟩
    have h := hf.invFunOn.map_causal haz
    rw [hf.injOn.leftInvOn_invFunOn (hs ha)] at h
    exact ⟨_, ⟨_, ha, h⟩, (Function.invFunOn_pos haz.right_mem).2⟩
  · rintro ⟨x, ⟨a, ha, hax⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, hf.map_causal' subset_rfl (mapsTo_image ..) hax⟩

lemma copy_cauchy [PathCalc] (hf : g.IsoEmb h k U W f) (hs : g.Cauchy U S) :
    h.Cauchy (f '' U) (f '' S) := by
  refine ⟨image_mono hs.subset, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z haz hzb
    have : Nonempty M := ⟨a⟩
    have h₁ := hf.invFunOn.map_causal haz
    have h₂ := hf.invFunOn.map_causal hzb
    rw [hf.injOn.leftInvOn_invFunOn (hs.subset ha)] at h₁
    rw [hf.injOn.leftInvOn_invFunOn (hs.subset hb)] at h₂
    rw [hs.acausal ha hb h₁ h₂]
    exact (Function.invFunOn_pos haz.right_mem).2
  · intro p hp
    have : Nonempty M := ⟨(hp.mem 0).choose⟩
    let q := Function.invFunOn f U ∘ p
    have e : f ∘ q = p := funext fun t => (Function.invFunOn_pos (hp.mem t)).2
    have hq : g.Line U q := by
      refine ⟨hf.invFunOn.map_causalOn (fun _ _ => hp.mem _) hp.causalOn,
        fun t => hf.invFunOn.mapsTo (hp.mem t), ?_, ?_⟩
      · intro x hx ht
        exact hp.future _ ⟨_, hx, rfl⟩ (e ▸ (hf.continuousAt hx).tendsto.comp ht)
      · intro x hx ht
        exact hp.past _ ⟨_, hx, rfl⟩ (e ▸ (hf.continuousAt hx).tendsto.comp ht)
    obtain ⟨t, ht⟩ := hs.meets hq
    exact ⟨t, _, ht, congrFun e t⟩

lemma cauchy_cover [LimitAPI] {F : Set M}
    (hs : S ⊆ U) (hf : S ⊆ F)
    (cover : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      g.Cauchy V (S ∩ V) ∧ g.future V (S ∩ V) = F ∩ V) :
    g.Cauchy U S := by
  -- Along a causal path, membership in F is preserved.
  -- Moreover, reaching S from F forces constancy.
  have step {x y} (hxy : g.Causal U x y) : x ∈ F → y ∈ F ∧ (y ∈ S → x = y) := by
    refine hxy.of_local (fun x y => x ∈ F → y ∈ F ∧ (y ∈ S → x = y)) ?_ ?_
    · intro x y z i j hx
      obtain ⟨hy, hxy⟩ := i hx
      obtain ⟨hz, hyz⟩ := j hy
      exact ⟨hz, by intro h; obtain rfl := hyz h; exact hxy h⟩
    · intro x hx
      obtain ⟨V, ho, hv, _, cau, e⟩ := cover x hx
      refine ⟨V, ho.mem_nhds hv, ?_⟩
      intro a b hab ha
      have hab := hab.mono inter_subset_right
      obtain ⟨s, hs, hsa⟩ := e.symm.subset ⟨ha, hab.left_mem⟩
      refine ⟨(e.subset ⟨s, hs, hsa.trans hab⟩).1, ?_⟩
      intro hb
      have hb' : b ∈ S ∩ V := ⟨hb, hab.right_mem⟩
      rw [← cau.acausal hs hb' hsa hab]
      exact cau.acausal hs hb' (hsa.trans hab) (.refl hab.right_mem)
  refine ⟨hs, ?_, ?_⟩
  · intro a ha b hb x hax hxb
    obtain ⟨hx, e⟩ := step hax (hf ha)
    obtain rfl := (step hxb hx).2 hb
    exact e hb
  · intro p hp
    obtain ⟨V, ho, hv, sub, cau, -⟩ := cover _ (hp.mem 0)
    obtain ⟨t, ht⟩ := cau.meets_larger ho sub hp hv
    exact ⟨t, ht.1⟩

variable [PathTheory] [LimitAPI]

/-- Convexity lemma: O contains the causal interval from a point in the
common Cauchy set to any y in O. -/
lemma interval_in (hU : g.Cauchy U S) (hO : g.Cauchy O S)
    (hg : g.GoodOn U) (ho : IsOpen O) (sub : O ⊆ U) {s x y} (hs : s ∈ S)
    (hsx : g.Causal U s x) (hxy : g.Causal U x y) (hy : y ∈ O) : x ∈ O := by
  have after {a} (ha : a ∈ O) (hsa : g.Causal U s a) : a ∈ g.future O S := by
    rcases hO.past_or_future (hg.mono sub) ho ha with ⟨b, hb, hab⟩ | h
    · rw [← hU.acausal hs hb hsa (hab.mono sub)]
      exact subset_future hO.subset hs
    exact h

  -- Travel backwards from y. As long as we remain in O, we remain
  -- in a compact subset K of O. So we remain in O all the way to x.
  let K := g.past O {y} ∩ g.future O S
  have hc : IsCompact K := hO.isCompact_past_inter_future
    (hg.mono sub) ho isCompact_singleton (singleton_subset_iff.mpr hy)
  have hk : K ⊆ O := by
    rintro _ ⟨⟨_, _, h⟩, _⟩
    exact h.left_mem
  let step a b := g.Causal U a b ∧ (g.Causal U s a → b ∈ K → a ∈ K)
  suffices step x y from
    hk (this.2 hsx ⟨⟨y, rfl, .refl hy⟩, after hy (hsx.trans hxy)⟩)
  apply hxy.of_local step
  · rintro a b c ⟨hab, hb⟩ ⟨hbc, hc⟩
    exact ⟨hab.trans hbc, fun hsa ck => hb hsa (hc (hsa.trans hab) ck)⟩
  · intro z _
    by_cases hz : z ∈ K
    · refine ⟨O, ho.mem_nhds (hk hz), fun a b hab => ⟨hab.mono inter_subset_left, ?_⟩⟩
      rintro hsa ⟨⟨y, hy, hby⟩, _⟩
      have hab := hab.mono inter_subset_right
      exact ⟨⟨y, hy, hab.trans hby⟩, after hab.left_mem hsa⟩
    · exact ⟨Kᶜ, hc.isClosed.isOpen_compl.mem_nhds hz, fun a b hab =>
        ⟨hab.mono inter_subset_left, fun _ hb => (hab.right_mem.2 hb).elim⟩⟩

lemma cauchy_larger (hU : g.Cauchy U S) (hO : g.Cauchy O S)
    (hg : g.GoodOn U) (hu : IsOpen U) (ho : IsOpen O) (sub : O ⊆ U)
    (ht : g.Cauchy O T) : g.Cauchy U T := by
  -- Hence O is causally convex.
  have inside {a b} (ha : a ∈ O) (hb : b ∈ O) ⦃x⦄
      (hax : g.Causal U a x) (hxb : g.Causal U x b) : x ∈ O := by
    rcases hU.past_or_future hg hu hxb.left_mem with ⟨s, hs, hxs⟩ | ⟨s, hs, hsx⟩
    · exact interval_in hU.reverse hO.reverse hg.reverse ho sub hs hxs.reverse hax.reverse ha
    · exact interval_in hU hO hg ho sub hs hsx hxb hb
  refine ⟨ht.subset.trans sub, ?_, ?_⟩
  · intro a ha b hb x hax hxb
    have aO := ht.subset ha
    have bO := ht.subset hb
    have xO := inside aO bO hax hxb
    exact ht.acausal ha hb (hax.restrict (inside aO xO)) (hxb.restrict (inside xO bO))
  · intro p hp
    obtain ⟨t, ht'⟩ := hU.meets hp
    exact ht.meets_larger ho sub hp (hO.subset ht')

end GluePrinciples

/-!
## Amalgamation

Given countably many models, with matching markings (possibly partial,
but with one model containing all labels), glue them by the maximal
overlap. The relation is an open cocycle; the transition maps are
isometries. Thus we get a Lorentz manifold. We check it is vacuum
and the common surface is Cauchy; here the overlap respects the
division into past and future.
-/

namespace Model

variable {ι : Type} [TopologicalSpace ι]

section Amalgamation
variable {I : Type} (A : I → Model ι) (b : I)

structure Amalgam where
  N : Mfd 4
  g : Lor N
  f : ∀ i, (A i).M → N
  hd : ∀ i j, (A i).Match (A j)
  labels : ∀ i, (A i).labels ⊆ (A b).labels
  reg : Reg N 2
  emb : ∀ i, (A i).g.IsoEmb g 40 (A i).U univ (f i)
  eq : ∀ {i j} {x} (_ : x ∈ (A i).U) {y} (_ : y ∈ (A j).U),
    f i x = f j y ↔ (A i).Mate (A j) x y
  cover : ∀ x, ∃ i, x ∈ f i '' (A i).U

lemma amalgam [PathTheory] [LimitAPI] [GeoAPI] [NormalAPI]
    [SurfaceAPI] [PDE.LocalUnq] [PushAPI] [T2Space ι] [Countable I]
    (hd : ∀ i j, (A i).Match (A j))
    (labels : ∀ i, (A i).labels ⊆ (A b).labels) :
    Nonempty (Amalgam A b) := by
  -- Topological gluing.
  have cocycle : Glue.OpenCocycle (fun i => (A i).U) (fun i j => (A i).Mate (A j)) := by
    constructor
    · exact fun i => (A i).open_U
    · intro i x hx y _
      exact ⟨fun h => h.eq_of_self.symm, by rintro rfl; exact (A i).mate_refl x hx⟩
    · intro i j _ _ _ _ h
      exact h.symm (hd i j)
    · intro i j k _ _ _ _ _ _ h
      exact h.trans
    · intro i j _ _ _ _ h
      exact ⟨_, h.value, ((A i).overlap (A j)).continuousAt h.in_dom,
        (((A i).dom_open _).eventually_mem h.in_dom).mono fun _ => mate_send⟩
    · intro i j x hx y hy h
      by_contra freq
      exact h (mate_of_limit (hd i j) hx hy freq)
  obtain ⟨Y, top, sc, t2, e, he⟩ := cocycle.realize fun i => (A i).vac.nonempty

  -- The change of sheet on any overlap is isometric.
  have compat (i j) :
      let d := (e i).trans (e j).symm
      (A i).g.IsoEmb (A j).g 40 d.source d.target d := by
    let d := (e i).trans (e j).symm
    have step (x) (hx : x ∈ d.source) : (A i).Mate (A j) x (d x) := by
      have hdx : d x ∈ (e j).source := (e j).map_target hx.2
      exact (he.eq ((he.source i).subset hx.1) ((he.source j).subset hdx)).mp
        ((e j).right_inv hx.2).symm
    have sub : d.source ⊆ (A i).dom (A j) := fun x hx => (step x hx).in_dom
    exact (((embedding (hd i j)).restrict d.open_source sub).congr
      (fun x hx => (step x hx).value.symm)).maps d.mapsTo

  -- Glue manifold and Lorentz metric.
  let G : Glue Y (40 + 1) (fun i => (A i).M) :=
    ⟨e, he.cover, by decide, fun i j => (compat i j).cd⟩
  obtain ⟨g, hg⟩ := G.lor (fun i => (A i).g) compat
  refine ⟨⟨G.mfd, g, fun i => e i, hd, labels, G.reg.of_le (by decide), ?_, he.eq, ?_⟩⟩
  · intro i
    rw [← he.source i]
    exact (hg i).maps (mapsTo_univ ..)
  · intro x
    obtain ⟨i, hx⟩ := he.cover x
    exact ⟨i, _, (he.source i).subset ((e i).map_target hx), (e i).right_inv hx⟩

variable [PathTheory] [LimitAPI] [GeoAPI]

lemma Mate.surface {A B : Model ι} {x y} (h : A.Mate B x y) (hx : x ∈ A.surface) :
    y ∈ B.surface := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [← h.value, (A.overlap B).agree ha h.in_dom]
  exact B.on_surface ((A.overlap B).marking a ha h.in_dom).1

namespace Amalgam
variable {A b} (G : Amalgam A b)

abbrev sheet (i : I) := G.f i '' (A i).U
abbrev slice := G.f b '' (A b).surface

lemma agree {i j} {x y} (h : (A i).Mate (A j) x y) :
    G.f i x = G.f j y :=
  (G.eq h.1 h.right_mem).mpr h

lemma marking {i a} (ha : a ∈ (A i).labels) :
    G.f i ((A i).σ a) = G.f b ((A b).σ a) :=
  G.agree ((G.hd i b).mate ha (G.labels i ha))

lemma slice_sub {i} : G.f i '' (A i).surface ⊆ G.slice := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨_, (A b).on_surface (G.labels i ha), (G.marking ha).symm⟩

lemma slice_inter (i) : G.slice ∩ G.sheet i = G.f i '' (A i).surface := by
  apply Subset.antisymm _ (subset_inter G.slice_sub (image_mono (A i).cauchy.subset))
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, eq⟩
  exact ⟨y, ((G.eq ((A b).cauchy.subset hx) hy).mp eq.symm).surface hx, eq⟩

lemma connected : IsConnected (univ : Set G.N) := by
  obtain ⟨x, hx⟩ := (A b).vac.nonempty
  refine ⟨⟨G.f b x, trivial⟩, isPreconnected_of_forall (G.f b x) ?_⟩
  intro y _
  obtain ⟨i, z, hz, rfl⟩ := G.cover y
  have conn (j) : IsPreconnected (G.sheet j) :=
    (A j).vac.connected.isPreconnected.image _ (G.emb j).continuousOn
  obtain ⟨a, ha, _⟩ := (A i).shadow_hits_surface hz
  have ne : (G.sheet b ∩ G.sheet i).Nonempty :=
    ⟨G.f i ((A i).σ a),
      ⟨_, (A b).mem (G.labels i ha), (G.marking ha).symm⟩, _, (A i).mem ha, rfl⟩
  exact ⟨_, subset_univ _, Or.inl ⟨_, hx, rfl⟩, Or.inr ⟨_, hz, rfl⟩,
    IsPreconnected.union' ne (conn b) (conn i)⟩

lemma vacuum [CurvatureAPI] : G.g.Vacuum 40 univ := by
  apply vacuum_of_locally isOpen_univ G.connected
  intro x _
  obtain ⟨i, hx⟩ := G.cover x
  exact ⟨_, hx, (G.emb i).vacuum_image (by decide) (A i).vac G.reg⟩

lemma cauchy : G.g.Cauchy univ G.slice := by
  let F := {x | ∃ i, x ∈ G.f i '' (A i).after}
  have sub : G.slice ⊆ F := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨b, _, (A b).after_surface hx, rfl⟩
  apply cauchy_cover (subset_univ _) sub
  intro x _
  obtain ⟨i, hx⟩ := G.cover x
  refine ⟨G.sheet i, (G.emb i).isOpen_image, hx, subset_univ _, ?_⟩
  rw [G.slice_inter]
  refine ⟨copy_cauchy (G.emb i) (A i).cauchy, ?_⟩
  rw [sheet, copy_future (G.emb i) (A i).cauchy.subset]
  refine Subset.antisymm (subset_inter (fun _ hy => ⟨i, hy⟩) (image_mono (A i).after_sub)) ?_
  rintro _ ⟨⟨j, y, hy, rfl⟩, z, hz, eq⟩
  exact ⟨z, ((G.eq ((A j).after_sub hy) hz).mp eq.symm).after hy, eq⟩

end Amalgam

end Amalgamation

end Model

/-! ## Transport of developments, including changing Cauchy set -/

lemma mark_emb {M N : Mfd 4} {g : Lor M} {h : Lor N}
    {U : Set M} {W : Set N} {f : M → N} {k : ℕ∞ω}
    {X : Type} [TopologicalSpace X] {σ : X → M} [Nonempty M]
    (hf : g.IsoEmb h k U W f) (he : IsEmbedding σ) (hm : ∀ x, σ x ∈ U) :
    IsEmbedding (f ∘ σ) :=
  hf.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp (he.codRestrict U hm)

public lemma copy_dev [SurfaceAPI] {M N : Mfd 4} {g : Lor M} {h : Lor N}
    {U : Set M} {W : Set N} {f : M → N} {k : ℕ∞ω} {σ : V 3 → M}
    (hk : 2 ≤ k) (hg : g.DevAt k U σ) (hh : h.Vacuum k W)
    (hf : g.IsoEmb h k U W f) (hc : h.Cauchy W (f '' range σ)) :
    h.DevAt k W (f ∘ σ) ∧ h.data (f ∘ σ) = g.data σ := by
  have one : 1 ≤ k := le_trans (by decide) hk
  have e : h.data (f ∘ σ) = g.data σ := by
    funext x
    have cd := cdOn_univ.mp hg.cd x
    change (h.first (flat 3) (f ∘ σ) x, h.dataK (flat 3) (f ∘ σ) x) =
      (g.first (flat 3) σ x, g.dataK (flat 3) σ x)
    exact congrArg₂ Prod.mk (hf.first_comp (cd.of_le one) (hg.mem x))
      ((hf.toLocalIso.of_le one).dataK_comp (hh.toRegular.of_le one)
        (cd.of_le hk) (hg.mem x) (hg.spacelike x))
  have : Nonempty M := ⟨σ 0⟩
  refine ⟨⟨hh, ?_, mark_emb hf hg.embedding hg.mem, ?_, ?_⟩, e⟩
  · exact (hf.cd.of_le le_self_add).comp hg.cd fun x _ => hg.mem x
  · rw [e]
    exact hg.spacelike
  · rw [range_comp]
    exact hc

lemma Model.Amalgam.dev [SurfaceAPI] [CurvatureAPI] [PathTheory] [LimitAPI] [GeoAPI]
    {ι I : Type} [TopologicalSpace ι] {A : I → Model ι} {b : I} (G : Amalgam A b)
    {σ : V 3 → (A b).M} (h : (A b).g.DevAt 40 (A b).U σ) :
    G.g.DevAt 40 univ (G.f b ∘ σ) ∧ G.g.data (G.f b ∘ σ) = (A b).g.data σ :=
  copy_dev (by decide) h G.vacuum (G.emb b)
    (cauchy_larger G.cauchy (copy_cauchy (G.emb b) (A b).cauchy)
      G.vacuum.toGoodOn isOpen_univ (G.emb b).isOpen_image (subset_univ _)
      (copy_cauchy (G.emb b) h.cauchy))

/-!
## Selection of a maximal development

For each competitor consider its schedule: the open set of (launch,time)
pairs realized by observer geodesics. The union over competitors can
already be represented by countably many. They amalgamate by the gluing
construction, giving a single development realizing every possible pair.

Now use the embedding criterion of `Maximal`: an inclusion of schedules
is sufficient for a development to embed into another one.
-/

namespace Model

def schedule (A : Model (V 3)) : Set (Initial × ℝ) :=
  {p | A.lives p.1 p.2}

section Selection

variable [SurfaceAPI] [PathTheory] [LimitAPI] [GeoAPI] [PDE.LocalUnq] [ObserverAPI]

lemma schedule_open {A : Model (V 3)} (ha : A.Valid) : IsOpen A.schedule := by
  have hc : Continuous A.launch :=
    (ha.initial.cd_launch A.reg2 ha.dev.cauchy.subset).continuous
  exact A.reg2.isOpen_lives.preimage ((hc.comp continuous_fst).prodMk continuous_snd)

lemma schedule_mono {A B : Model (V 3)} (ha : A.Valid)
    {f : A.M → B.M} (hf : A.g.IsoEmb B.g 40 A.U B.U f) (eq : f ∘ A.σ = B.σ) :
    A.schedule ⊆ B.schedule := by
  rintro ⟨l, t⟩ ht
  have e : tangentMap A.M B.M f (A.launch l) = B.launch l :=
    ha.initial.map_launch A.reg2 B.reg2 (hf.toLocalIso.of_le (by decide))
      (ha.dev.mem _) (.of_forall (congrFun eq))
  change B.g.Lives B.U (B.launch l) t
  rw [← e]
  exact (hf.toLocalIso.of_le (by decide)).lives A.reg2 B.reg2 ht

lemma select {A₀ : Model (V 3)} (ha₀ : A₀.Valid) :
    ∃ A : ℕ → Model (V 3), (∀ n, (A n).Valid) ∧ (∀ n, (A n).data = A₀.data) ∧
      ∀ B : Model (V 3), B.Valid → B.data = A₀.data →
        ∀ p ∈ B.schedule, ∃ n, p ∈ (A n).schedule := by
  let C := {A : Model (V 3) // A.Valid ∧ A.data = A₀.data}
  let seed : C := ⟨A₀, ha₀, rfl⟩
  obtain ⟨T, count, cover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun A : C => A.val.schedule) (fun A => schedule_open A.property.1)
  obtain ⟨f, hf⟩ := (count.insert seed).exists_eq_range (insert_nonempty ..)
  refine ⟨fun n => (f n).val, fun n => (f n).property.1, fun n => (f n).property.2, ?_⟩
  intro B hb he p hp
  have := cover.symm.subset (mem_iUnion.mpr ⟨⟨B, hb, he⟩, hp⟩)
  obtain ⟨b, hb, h⟩ := mem_iUnion₂.mp this
  obtain ⟨n, rfl⟩ := hf.subset (mem_insert_of_mem _ hb)
  exact ⟨n, h⟩

lemma maximal [NormalAPI] [PushAPI] [CurvatureAPI] {A₀ : Model (V 3)} (ha₀ : A₀.Valid) :
    ∃ (N : Mfd 4) (g : Lor N) (σ : V 3 → N), g.MG40 univ σ ∧ g.data σ = A₀.data := by
  obtain ⟨A, ha, he, cover⟩ := select ha₀
  obtain ⟨G⟩ := amalgam A 0
    (fun i j => match_data (ha i) (ha j) ((he i).trans (he j).symm))
    (fun _ _ _ => (ha 0).label _)
  obtain ⟨dev, ed⟩ := G.dev (ha 0).dev
  let D := ofDev dev
  have hd : D.Valid := valid_ofDev dev
  have e : D.data = A₀.data := ed.trans (he 0)
  have sub (n) : (A n).schedule ⊆ D.schedule :=
    schedule_mono (ha n) (G.emb n) (funext fun _ => G.marking ((ha n).label _))

  refine ⟨G.N, G.g, D.σ, ⟨dev, ?_⟩, e⟩
  intro _ _ _ _ h eq
  let B := ofDev h
  have hb : B.Valid := valid_ofDev h
  refine embed hb hd eq dense_univ ?_
  intro l _ t ht
  obtain ⟨n, hn⟩ := cover B hb (eq.trans e) (l, t) ht
  exact Or.inl (sub n hn)

end Selection

/-!
## The extended universal property

If a competitor matches a maximal development on a shared (possibly
partial) marking, amalgamate the two. This is still a development of the
original data using the maximal sheet's *original* Cauchy surface. So it
embeds back into that sheet, respecting the original marking. On that
sheet this is identity by rigidity. Hence we have the desired embedding
of the competitor too; around the shared marking it correctly realizes
the local identification.
-/

section Terminal

lemma determines_of_open {ι : Type} [TopologicalSpace ι]
    {M : Mfd 4} {g : Lor M} {f : ι → M} {x}
    (h : map f (𝓝 x) = 𝓝 (f x)) : Determines g f x := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ eq
  apply jac_congr
  rwa [← h, EventuallyEq, eventually_map]

variable [SurfaceAPI] [PathTheory] [LimitAPI] [GeoAPI] [PDE.LocalUnq]
  [NormalAPI] [PushAPI] [CurvatureAPI] [DevAPI]

lemma terminal {ι : Type} [TopologicalSpace ι] [T2Space ι]
    {A B : Model ι} {τ : V 3 → B.M}
    (mg : B.g.MG40 B.U τ) (hd : A.Match B) (labels : A.labels ⊆ B.labels) :
    ∃ F, A.g.IsoEmb B.g 40 A.U B.U F ∧ ∀ x y, A.Mate B x y → F x = y := by
  let C : Bool → Model ι
    | false => A
    | true => B
  have matches' : ∀ i j, (C i).Match (C j) := by
    rintro (_ | _) (_ | _)
    · exact A.match_self
    · exact hd
    · exact hd.symm
    · exact B.match_self
  obtain ⟨G⟩ := amalgam C true matches' (by
    rintro (_ | _)
    · exact labels
    · exact subset_rfl)
  obtain ⟨dev, ed⟩ := G.dev mg.toDevAt
  obtain ⟨f, hf, eq⟩ := mg.terminal dev ed
  have back : EqOn (f ∘ G.f true) id B.U :=
    mg.unique (by decide) B.regular (hf.comp (G.emb true)).toLocalIso
      B.regular.isoEmb_id.toLocalIso eq

  refine ⟨_, hf.comp (G.emb false), ?_⟩
  intro x y h
  rw [Function.comp_apply, G.agree (i := false) (j := true) h]
  exact back h.right_mem

variable {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {U : Set M} {W : Set N} {τ : V 3 → N}

/-- Competitor marked by restricted initial data. -/
lemma partial_terminal {σ : V 3 → M} {D : Set (V 3)}
    (mg : h.MG40 W τ) (hg : g.Vacuum 40 U)
    (ho : IsOpen D) (hc : CdOn (flat 3) M 30 σ D) (he : IsEmbedding (D.domRestrict σ))
    (hs : g.Cauchy U (σ '' D)) (eq : EqOn (g.data σ) (h.data τ) D) :
    ∃ f, g.IsoEmb h 40 U W f ∧ EqOn (f ∘ σ) τ D := by
  have cd (a) (ha : a ∈ D) := hc.cdAt (ho.mem_nhds ha)
  have pos (a) (ha : a ∈ D) : (g.first (flat 3) σ a).PosDef := by
    change (g.data σ a).1.PosDef
    rw [eq ha]
    exact mg.spacelike a

  let A : Model (V 3) :=
    ⟨M, g, U, hg, σ, D, fun a ha => (cd a ha).continuousAt, he,
      fun a ha => determines_slice ((cd a ha).of_le (by decide)) (pos a ha), hs⟩
  let B := ofDev mg.toDevAt
  have ha : A.Slice := ⟨ho, cd, pos⟩
  have hb : B.Valid := valid_ofDev _
  have hd := match_slice ha hb.slice fun _ h => eq h.1
  obtain ⟨f, hf, mark⟩ := terminal mg hd (fun _ _ => hb.label _)
  exact ⟨f, hf, fun a ha => mark _ _ (hd.mate ha (hb.label a))⟩

/-- Use an isometry of a collar to mark both developments.
It and its inverse witness overlap along the shared Cauchy set. -/
lemma collar_terminal {D S : Set M} {f : M → N}
    (mg : h.MG40 W τ) (hg : g.Vacuum 40 U)
    (hs : g.Cauchy U S) (sd : S ⊆ D) (du : D ⊆ U) (hd : IsPreconnected D)
    (hf : g.IsoEmb h 1 D W f) (ht : h.Cauchy W (f '' S)) :
    ∃ F, g.IsoEmb h 40 U W F ∧ EqOn F f D := by
  have : Nonempty M := ⟨hg.nonempty.choose⟩
  have hf := hf.upgrade (by decide) (hg.toRegular.mono hf.isOpen du) mg.toRegular

  let A : Model M :=
    ⟨M, g, U, hg, id, S, fun _ _ => continuousAt_id, IsEmbedding.subtypeVal,
      fun _ _ => determines_of_open map_id, by rw [image_id]; exact hs⟩
  let B : Model M :=
    ⟨N, h, W, mg.toVacuum, f, S, fun _ ha => hf.continuousAt (sd ha),
      mark_emb hf IsEmbedding.subtypeVal (fun a => sd a.2),
      fun _ ha => determines_of_open (hf.map_nhds (sd ha)), ht⟩
  have ov : A.Overlap B D f :=
    ⟨hf.toLocalIso, du, fun _ ha _ => ⟨ha, .refl _ _⟩⟩
  have inv : B.Overlap A (f '' D) (Function.invFunOn f D) :=
    ⟨hf.invFunOn.toLocalIso.maps (hf.invFunOn.mapsTo.mono_right du),
      hf.mapsTo.image_subset, fun _ ha _ => ⟨ha, (hf.isOpen.eventually_mem (sd ha)).mono
        fun _ h => hf.injOn.leftInvOn_invFunOn h⟩⟩
  have hm : A.Match B :=
    ⟨fun _ ha _ => ov.surface ha (sd ha),
      fun _ ha _ => inv.surface ha (mem_image_of_mem _ (sd ha))⟩
  obtain ⟨F, hF, ok⟩ := terminal mg hm subset_rfl

  -- F agrees with f near a marked point, hence on D.
  obtain ⟨x, hx⟩ := A.vac.nonempty
  obtain ⟨a, ha, _⟩ := A.shadow_hits_surface hx
  have sub : A.shadow (A.σ a) ⊆ D := by
    rw [A.shadow_surface (A.on_surface ha)]
    exact singleton_subset_iff.mpr (sd ha)
  have eq := (ov.near (A.mem ha) sub).mono fun _ => ok _ _
  exact ⟨F, hF, agree A.reg2 B.reg2 (hF.toLocalIso.of_le (by decide))
    (hf.toLocalIso.of_le (by decide)) (A.determines a ha) eq hd du du subset_rfl (sd ha)⟩

public theorem cbg40 [ObserverAPI] : CBG40 where
  exists_mg40 h := by
    have k := maximal (valid_ofDev h)
    exact k
  transfer := collar_terminal
  partial_terminal := Model.partial_terminal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Maximal.Model.cbg40

end Terminal

/-!
## Smooth case

The surface is in the smoothable locus, using the given smooth
development as a model. Smoothability then propagates, by a first
failure argument on each side and the PDE regularity theorem.
Whitney lets us thus take the entire spacetime smooth.
-/

variable [PathTheory] [LimitAPI] [PDE.RegularityPropagation]

section Smooth

variable {ι : Type} [TopologicalSpace ι] (A : Model ι)

lemma smooth_after (hs : ∀ x ∈ A.surface, A.g.TrueSmooth x) {x}
    (hx : x ∈ A.after) : A.g.TrueSmooth x := by
  by_contra hn
  obtain ⟨p, _, hp⟩ := exists_firstMiss A.g.isOpen_trueSmooth
    (fun y hy => hs y hy.1) hx hn
  apply hp.miss
  exact PDE.RegularityPropagation.trueSmooth_of_past
    (A.vac.toRicciFlat.mono A.open_later A.later_sub) hp.later
    (fun _ h => hp.minimal _ ⟨A.after_of_later h.left_mem, h.mono A.later_sub⟩)

lemma smooth (hs : ∀ x ∈ A.surface, A.g.TrueSmooth x) {x}
    (hx : x ∈ A.U) : A.g.TrueSmooth x := by
  rcases A.split hx with h | h
  · exact A.smooth_after hs h
  · exact reverse_trueSmooth.mp (A.rev.smooth_after (fun x hx => (hs x hx).reverse) h)

end Smooth

public theorem cbg [SurfaceAPI] [CurvatureAPI] [WhitneyAPI] [CBG40] : CBG where
  exists_mg := by
    intro M g U σ dev
    have d : g.DevAt 40 U σ := dev.of_le (by decide)
    obtain ⟨N, h, τ, mg, e⟩ := d.exists_mg40
    obtain ⟨f, hf, ef⟩ := mg.terminal d e.symm

    -- N is smoothable.
    let A := ofDev mg.toDevAt
    have seed : ∀ x ∈ A.surface, A.g.TrueSmooth x := by
      rintro _ ⟨a, _, rfl⟩
      change h.TrueSmooth (τ a)
      rw [← ef]
      exact (hf.trueSmooth_iff (by decide) (dev.mem a)).mpr
        (dev.toRegular.trueSmooth (dev.mem a))
    have sm : ∀ x, h.TrueSmooth x := fun _ => A.smooth seed trivial

    -- Replace by a smooth model.
    obtain ⟨P, k, i, vac, hi, surj⟩ := mg.toVacuum.smooth_model (by decide) (by decide) sm
    have cc : k.Cauchy univ ((i ∘ f) '' range σ) := by
      rw [image_comp, ← range_comp, ef]
      have c := copy_cauchy hi mg.cauchy
      rwa [image_univ, surj.range_eq] at c
    have hf' := ((hi.comp hf).of_le (by decide)).upgrade
      (by decide) dev.toRegular vac.toRegular
    obtain ⟨dev', ed⟩ := copy_dev (by decide) dev vac hf' cc

    -- The universal property transfers.
    refine ⟨P, k, (i ∘ f) ∘ σ, ⟨dev', ?_⟩, ed⟩
    intro _ _ _ _ v eq
    obtain ⟨φ, hφ, eφ⟩ := mg.terminal v ((eq.trans ed).trans e.symm)
    exact ⟨_, hi.comp hφ,
      by rw [Function.comp_assoc, eφ, Function.comp_assoc, ef]⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Maximal.Model.cbg

end Model

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal
