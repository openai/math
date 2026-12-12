import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.Geometry.Skein.FramedFamily.RegularFamilies

/-!
Smooth bump functions extend local vector-valued maps under convex constraints and give Euclidean
retractions near compact sets.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

variable {n : ℕ}

lemma locallyCompact (M : OpenManifold n) : LocallyCompactSpace M.X :=
  have := M.atlas.I.locallyCompactSpace
  ChartedSpace.locallyCompactSpace M.atlas.H M.X

variable (M : OpenManifold n) [T2Space M.X] [SecondCountableTopology M.X] {s t : Set M.X}

lemma bump (hs : IsClosed s) (ht : IsClosed t) (d : Disjoint s t) :
    ∃ f : M.X → ℝ, (∀ x, SmoothAt M R f x) ∧ (∀ x, f x ∈ Icc 0 1) ∧
      f =ᶠ[𝓝ˢ s] 0 ∧ f =ᶠ[𝓝ˢ t] 1 := by
  have := locallyCompact M
  obtain ⟨f, h, k, r⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.atlas.I (n := ⊤) hs ht d
  exact ⟨f, smoothAt_of_global f.contMDiff, r, h, k⟩

lemma exists_smooth_separator (hs : IsClosed s) (ht : IsClosed t) (d : Disjoint s t) :
    ∃ f : M.X → ℝ, (∀ x, SmoothAt M R f x) ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x, x ∈ s ↔ f x = 0) ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  have := locallyCompact M
  obtain ⟨f, h, k, r⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed M.atlas.I (n := ⊤) hs ht d
  exact ⟨_, smoothAt_of_global h, fun x => k (mem_range_self x), r⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k} (dim : Module.finrank ℝ E = k)

lemma convex_constraints (hs : IsClosed s) (C : M.X → Set E)
    (hC : ∀ x ∈ s, Convex ℝ (C x))
    (loc : ∀ x ∈ s, ∃ f, SmoothGermWithin M (.self E dim) f s x ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ C y) :
    ∃ f, (∀ x, SmoothAt M (.self E dim) f x) ∧ ∀ x ∈ s, f x ∈ C x := by
  have := locallyCompact M
  let D x := {v | x ∈ s → v ∈ C x}
  have hD x : Convex ℝ (D x) := fun _ a _ b _ _ i j k hx =>
    hC x hx (a hx) (b hx) i j k
  refine (exists_contMDiffMap_forall_mem_convex_of_local M.atlas.I (n := ⊤) hD ?_).elim
    (fun f h => ⟨_, smoothAt_of_global f.contMDiff, h⟩)
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨f, ⟨g, hg, e⟩, t⟩ := loc x hx
    have q : ∀ᶠ y in 𝓝 x, g y ∈ D y :=
      eventually_nhdsWithin_iff.mp
        ((e.and t).mono fun y ⟨e, t⟩ => e.symm ▸ t)
    exact ⟨_, inter_mem hg q, g, fun y hy => ContMDiffAt.contMDiffWithinAt hy.1, fun y hy => hy.2⟩
  exact ⟨_, hs.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const, fun _ hy h => (hy h).elim⟩

lemma extend_vec (hs : IsClosed s) {f}
    (hf : ∀ x ∈ s, SmoothGermWithin M (.self E dim) f s x) :
    ∃ g, (∀ x, SmoothAt M (.self E dim) g x) ∧ EqOn g f s :=
  let ⟨g, h, k⟩ := convex_constraints M dim hs (fun x => {f x}) (fun _ _ => convex_singleton _)
    (fun x hx => ⟨_, hf x hx, Eventually.of_forall fun _ => rfl⟩)
  ⟨g, h, fun _ => k _⟩

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

variable {n m : ℕ} {M : OpenManifold n} {N : OpenManifold m}

lemma compact_upgrade {X Z : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {base : Z → Prop} (good : Z → X → Prop)
    (start : ∃ z, base z)
    (step : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ∀ z, base z →
      ∃ z', base z' ∧ ∀ y ∈ s, y ∈ t ∨ good z y → good z' y) :
    ∃ z, base z ∧ ∀ y ∈ s, good z y := by
  let p := fun t : Set X => ∀ z, base z → ∃ z', base z' ∧ ∀ y ∈ s, y ∈ t ∨ good z y → good z' y
  have h : p s := by
    refine hs.induction_on ?_ ?_ ?_ step
    · exact fun z hz => ⟨z, hz, fun _ _ h => h.resolve_left (notMem_empty _)⟩
    · intro t u l hu z hz
      obtain ⟨z', h, d⟩ := hu z hz
      exact ⟨_, h, fun y hy e => d y hy (e.imp_left (fun h => l h))⟩
    · intro t u ht hu z hz
      obtain ⟨z', h, d⟩ := ht z hz
      obtain ⟨z'', k, e⟩ := hu z' h
      refine ⟨_, k, fun y hy e' => e y hy ?_⟩
      rw [mem_union, or_assoc, or_left_comm] at e'
      exact e'.imp_right (d y hy)
  obtain ⟨z, hz⟩ := start
  obtain ⟨_, k, e⟩ := h z hz
  exact ⟨_, k, fun y hy => e y hy (.inl hy)⟩

open Skein TangleCategory
variable [T2Space M.X] [SecondCountableTopology M.X]

/-- Extend from compact with local extensions to smooth near compact. -/
lemma extend_compact {s : Set M.X} (hs : IsCompact s)
    {f : M.X → N.X} (hf : ∀ x ∈ s, SmoothGermWithin M N f s x) :
    ∃ g, EqOn g f s ∧ ∀ y ∈ s, SmoothAt M N g y := by
  classical
  refine compact_upgrade hs (SmoothAt M N) ⟨f, eqOn_refl ..⟩ ?_
  intro x hx
  obtain ⟨a, hax, e⟩ := hf x hx
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo N (TangleCategory.Euclidean m), a x ∈ c.source :=
    N.atlas.exists_euclidean_chart _
  obtain ⟨u,hu,o,ux⟩ := mem_nhds_iff.mp <|
    (hax.near.and (hax.continuous.eventually (c.open_source.eventually_mem hc))).and
      (eventually_nhdsWithin_iff.mp e)
  obtain ⟨b, hb, _, b0, b1⟩ := bump M o.isClosed_compl (isClosed_singleton (X := M.X) (x := x))
    (disjoint_left.mpr fun _ h e => h (e.symm ▸ ux))
  rw [nhdsSet_singleton] at b1
  refine ⟨_, nhdsWithin_le_nhds (b1.eventually_nhds.and (o.eventually_mem ux)), ?_⟩
  intro g eq
  let v y := c (g y) + b y • (c (a y) - c (g y))
  let g' y := if b y = 0 then g y else c.symm (v y)
  have ve y (hy : y ∈ s) (h : y ∈ u) : v y = c (a y) := by
    simp [v, eq hy, (hu h).2 hy]
  have off y (hy : y ∉ u) : g' =ᶠ[𝓝 y] g :=
    (b0.filter_mono (nhds_le_nhdsSet hy)).mono fun _ h => ite_eq_left h
  refine ⟨g', ?_, ?_⟩
  · intro y hy
    by_cases h : y ∈ u
    · unfold g'
      split
      · exact eq hy
      rw [ve y hy h]
      exact (c.left_inv (hu h).1.2).trans ((hu h).2 hy)
    exact (off y h).eq_of_nhds.trans (eq hy)
  rintro y hy (⟨i,hyu⟩|k)
  · refine (hu hyu).1.1.congr ?_
    filter_upwards [i, o.eventually_mem hyu] with z (hz : b z = 1) zu
    simp only [g', v, hz, one_smul, add_sub_cancel, one_ne_zero,↓reduceIte]
    exact (c.left_inv (hu zu).1.2).symm
  by_cases h : y ∉ u
  · exact k.congr (off y h).symm
  replace h := not_not.mp h
  obtain ⟨⟨ha, ica⟩, ey⟩ := hu h
  have icg : g y ∈ c.source := by rwa [eq hy,← ey hy]
  have scg := (localDiffeoAt_partialDiffeo c icg).smoothAt.comp k
  have sv : SmoothAt M (TangleCategory.Euclidean m) v y :=
    scg.add ((hb y).smul (((localDiffeoAt_partialDiffeo c ica).smoothAt.comp ha).sub scg))
  have iv : v y ∈ c.target := ve y hy h ▸ c.map_source ica
  refine ((localDiffeoAt_partialDiffeo c.symm iv).smoothAt.comp sv).congr ?_
  filter_upwards [k.continuous.eventually (c.open_source.eventually_mem icg)] with z iz
  dsimp only [comp, g']
  split
  · rename_i hb
    simpa [v, hb] using c.left_inv iz
  rfl

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

variable {n : ℕ} {M : OpenManifold n}

open Skein TangleCategory

/-- Smooth vector-space envelope with smooth retraction near s. -/
structure EuclideanRetraction (M : OpenManifold n) (s : Set M.X) where
  rank : ℕ
  lift : M.X → Skein.Euclidean rank
  drop : Skein.Euclidean rank → M.X
  smooth_lift (x) : SmoothAt M (TangleCategory.Euclidean rank) lift x
  smooth_drop : ∀ x ∈ s, SmoothAt (TangleCategory.Euclidean rank) M drop (lift x)
  round : ∀ x ∈ s, drop ∘ lift =ᶠ[𝓝 x] id

namespace EuclideanRetraction
variable {s : Set M.X} (v : EuclideanRetraction M s) {x : M.X}

lemma at_drop (hx : x ∈ s) : v.drop (v.lift x) = x :=
  (v.round x hx).eq_of_nhds

abbrev liftDeriv (x : M.X) : ModelSpace M →L[ℝ] Skein.Euclidean v.rank :=
  derivAt M (TangleCategory.Euclidean v.rank) v.lift x

abbrev retractDeriv (x : M.X) : Skein.Euclidean v.rank →L[ℝ] ModelSpace M :=
  derivAt (TangleCategory.Euclidean v.rank) M v.drop (v.lift x)

lemma left (hx : x ∈ s) : LeftInverse (v.retractDeriv x) (v.liftDeriv x) := by
  intro w
  exact DFunLike.congr_fun (((v.smooth_drop x hx).d_comp (v.smooth_lift x)).symm.trans
    ((d_congr (v.round x hx)).trans d_id)) w

/-- Reads back smoothly locally at y. -/
private def HasLocalRetraction {m} (N : OpenManifold m) (f : M.X → N.X) (y : M.X) : Prop :=
  ∃ r, SmoothAt N M r (f y) ∧ ∀ᶠ w in 𝓝 (f y), ∀ x, f x = w → r w = x

private lemma HasLocalRetraction.of {m m'} {N : OpenManifold m} {N' : OpenManifold m'}
    {f : M.X → N.X}
    {g : M.X → N'.X} {y} (h : HasLocalRetraction N f y)
    (k : N'.X → N.X) (hk : SmoothAt N' N k (g y)) (e : k ∘ g = f) :
    HasLocalRetraction N' g y := by
  subst f
  obtain ⟨r, hr, d⟩ := h
  exact ⟨_, hr.comp (f := k) hk, (hk.continuous.eventually d).mono fun _ h _ e => h _
      (congrArg k e)⟩

variable [T2Space M.X] [SecondCountableTopology M.X]

private lemma weak_whitney (hs : IsCompact s) :
    ∃ f : Σ k : ℕ, M.X → Skein.Euclidean k, (∀ x, SmoothAt M (TangleCategory.Euclidean f.1) f.2 x) ∧
      ∀ y ∈ s, HasLocalRetraction (TangleCategory.Euclidean f.1) f.2 y := by
  have := locallyCompact M
  refine compact_upgrade hs _ ⟨⟨0, fun _ => 0⟩, fun _ => smoothAt_const _⟩ ?_
  intro x hx
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo M (TangleCategory.Euclidean n), x ∈ c.source :=
    M.atlas.exists_euclidean_chart _
  obtain ⟨t, tx, cl, sub⟩ := exists_mem_nhds_isClosed_subset (c.open_source.mem_nhds hc)
  obtain ⟨p, hp, ep⟩ := extend_vec M (TangleCategory.Euclidean n).atlas.dim cl (f := c)
    (fun _ h => (localDiffeoAt_partialDiffeo c (sub h)).smoothAt.smoothGermWithin)
  obtain ⟨b, hb, _, b0, b1⟩ := exists_smooth_separator M (isOpen_interior (s := t)).isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr tx)))
  refine ⟨_, nhdsWithin_le_nhds (interior_mem_nhds.mpr tx), ?_⟩
  rintro ⟨k, f⟩ hf
  let l := Module.finrank ℝ (Skein.Euclidean k × Skein.Euclidean n × ℝ)
  let e : (Skein.Euclidean k × Skein.Euclidean n × ℝ) ≃L[ℝ] Skein.Euclidean l :=
    .ofFinrankEq (TangleCategory.Euclidean l).atlas.dim.symm
  let g y := e (f y, p y, b y)
  refine ⟨⟨l, g⟩, fun y => ((hf y).prodVec ((hp y).prodVec (hb y))).post e e.contDiff _, ?_⟩
  have eL y :=
    (smoothAt_id (A := TangleCategory.Euclidean l) (x := y)).post e.symm e.symm.contDiff rfl
  rintro y hy (h|h)
  · have hf :=
      (eL (g y)).post (fun v => v.2.1) contDiff_snd.fst (TangleCategory.Euclidean n).atlas.dim
    have hbi : (e.symm (g y)).2.2 ≠ 0 := by
      rw [show e.symm (g y) = _ from e.symm_apply_apply _]
      exact fun a => ((b0 y).mpr a) h
    have hit : (e.symm (g y)).2.1 ∈ c.target := by
      simpa [g, ep (interior_subset h)] using c.map_source (sub (interior_subset h))
    refine ⟨_, (localDiffeoAt_partialDiffeo c.symm hit).smoothAt.comp hf, ?_⟩
    filter_upwards [e.symm.continuous.snd.snd.continuousAt.eventually_ne hbi] with v hv z hz
    subst v
    have hne : b z ≠ 0 := by simpa [g] using (show (e.symm (g z)).2.2 ≠ 0 from hv)
    have hz := interior_subset (not_not.mp (fun a => hne ((b0 z).mp a)))
    change c.symm (e.symm (g z)).2.1 = z
    simpa [g, ep hz] using c.left_inv (sub hz)
  exact h.of _ ((eL (g y)).post Prod.fst contDiff_fst (TangleCategory.Euclidean k).atlas.dim)
    (funext fun z => congrArg Prod.fst (e.symm_apply_apply _))

theorem exists_euclideanRetraction [Nonempty M.X] (hs : IsCompact s) :
    Nonempty (EuclideanRetraction M s) := by
  have := locallyCompact M
  obtain ⟨t, ht, sub⟩ := exists_compact_superset hs
  obtain ⟨⟨k, f⟩, hf, h⟩ := weak_whitney ht
  change ∀ x, SmoothAt M (TangleCategory.Euclidean k) f x at hf
  have i y (hy : y ∈ t) : invFun f (f y) = y :=
    let ⟨_, _, h⟩ := h y hy
    let h := h.self_of_nhds
    (h _ (invFun_eq ⟨_, rfl⟩)).symm.trans (h y rfl)
  have l : ∀ z ∈ f '' t, SmoothGermWithin (TangleCategory.Euclidean k) M (invFun f) (f '' t) z := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, s, d⟩ := h y hy
    refine ⟨_, s, eventually_nhdsWithin_iff.mpr (d.mono ?_)⟩
    rintro _ h ⟨w, hw, rfl⟩
    exact (h w rfl).trans (i _ hw).symm
  obtain ⟨g, e, hg⟩ :=
    extend_compact (M := TangleCategory.Euclidean k) (N := M)
      (ht.image (SmoothAt.global hf).continuous) l
  exact ⟨⟨_, _, _, hf, fun x hx => hg _ ⟨x, interior_subset (sub hx), rfl⟩,
    fun x hx => eventually_of_mem (mem_interior_iff_mem_nhds.mp (sub hx)) fun y hy =>
      (e (mem_image_of_mem f hy)).trans (i _ hy)⟩⟩

end EuclideanRetraction

end

end OAI.Geometry.Skein.FramedFamily
