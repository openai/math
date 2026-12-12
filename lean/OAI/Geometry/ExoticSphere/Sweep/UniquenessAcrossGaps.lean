import OAI.Geometry.ExoticSphere.Sweep.ExtensionAcrossGaps
import OAI.Geometry.FramedLink.SmoothHomotopy
import OAI.Geometry.Manifold.Collars.SeparatingBicollars

/-!
Compare two local evaluations of the same sweep by a homotopy covered by intervals with a persistent
gap.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.GapPerturbation
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open Skein
open TopologicalSpace (Opens)
open Manifold.Collars.InteriorCuts (openPart openInclusion)
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}
variable {w : Frame M.inside.toOpenManifold}

lemma annularChart_here (c : AnnularChart U M) (x) :
    LocalDiffeoAt (U.toOpenManifold.prod smoothCircle) M.inside.toOpenManifold c.f x :=
  c.pos.regular x

lemma annularChart_continuous (c : AnnularChart U M) : Continuous c.f :=
  continuous_iff_continuousAt.mpr fun x => (annularChart_here c x).smoothAt.continuous

lemma angle_continuous : Continuous spin :=
  continuous_iff_continuousAt.mpr fun x => (spin_here x).smoothAt.continuous

lemma open_blank (s : RegularFrame M w) : IsOpen {x | w x = 0} :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    ((s _).off (fun n => n hx)).mono (fun _ h => not_not.mp h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma generic_clear {k} (dim : Module.finrank ℝ E = k)
    (s : RegularFrame M w) (f : E × Circle → M.inside.X) :
    ∀ᶠ p in haarAE E, ∀ z,
      SmoothAt ((OpenManifold.self E dim).prod smoothCircle) M.inside.toOpenManifold f (p, z) →
      Surjective (derivAt ((OpenManifold.self E dim).prod smoothCircle) M.inside.toOpenManifold f
          (p, z)) →
      w (f (p, z)) = 0 := by
  have : SecondCountableTopology smoothCircle.X := inferInstanceAs (SecondCountableTopology Circle)
  apply haarAE_avoid dim smoothCircle
  intro p z bad
  push Not at bad
  obtain ⟨sf, sur, ne⟩ := bad
  obtain ⟨g, sg, ng⟩ := s (f (p, z))
  refine ⟨2, by decide, _, _, sg.comp sf, ?_, ?_⟩
  · rw [sg.d_comp sf, (ng.self_of_nhds.2 ne).2]
    exact (ng.self_of_nhds.2 ne).1.comp sur
  filter_upwards [sf.continuous.eventually ng] with x hx n
  exact (hx.1.mpr (fun a => n fun _ _ => a)).trans (ng.self_of_nhds.1.mpr ne).symm

theorem dense (c : AnnularChart U M) (s : RegularFrame M w) :
    IsOpen (c.uncovered w) ∧ Dense (c.uncovered w) := by
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨u, v, ou, _, xu, hv, sub⟩ := generalized_tube_lemma
      (s := {x}) isCompact_singleton isCompact_univ ((open_blank s).preimage (annularChart_continuous c))
      (by rintro ⟨_, z⟩ ⟨rfl, _⟩; exact hx z)
    exact mem_of_superset (ou.mem_nhds (xu rfl)) fun y hy z =>
      sub (a := (y, z)) ⟨hy, hv trivial⟩
  intro x
  obtain ⟨a, hx⟩ :
      ∃ a : PartialDiffeo U.toOpenManifold (TangleCategory.Euclidean 2), x ∈ a.source :=
    U.atlas.exists_euclidean_chart x
  let g := Prod.map a.symm (id : Circle → Circle)
  let f := c.f ∘ g
  have ha := localDiffeoAt_partialDiffeo a.symm (a.map_source hx)
  have tend : Tendsto a.symm (𝓝 (a x)) (𝓝 x) :=
    by
      have h : Tendsto a.symm (𝓝 (a x)) (𝓝 (a.symm (a x))) := ha.smoothAt.continuous
      rwa [show a.symm (a x) = x from a.left_inv hx] at h
  rw [mem_closure_iff_frequently]
  apply tend.frequently
  apply ((haarAE_frequently (E := Skein.Euclidean 2) (generic_clear
          (TangleCategory.Euclidean 2).atlas.dim s f) (a x)).and_eventually ha.near).mono
  rintro p ⟨avoid, hp⟩ z
  have hg :
      LocalDiffeoAt ((TangleCategory.Euclidean 2).prod smoothCircle)
        (U.toOpenManifold.prod smoothCircle) g (p, z) :=
    hp.prod localDiffeoAt_id
  have hf := (annularChart_here c _).comp hg
  exact avoid z hf.smoothAt hf.bij.2

lemma compact_neighborhood {n} (A : Manifold.Collars.OrientedManifold n) {K D : Set A.X}
    (h : IsCompact K)
    (o : IsOpen D) (sub : K ⊆ D) :
    ∃ u : Opens A.X, K ⊆ u ∧ IsCompact (closure (u : Set A.X)) ∧
      closure (u : Set A.X) ⊆ D := by
  have := locallyCompact A.toOpenManifold
  obtain ⟨L, k, a, b⟩ := exists_compact_between h o sub
  have i := closure_minimal interior_subset k.isClosed
  exact ⟨⟨_, isOpen_interior⟩, a, k.of_isClosed_subset isClosed_closure i, i.trans b⟩

lemma generic_avoidByIsotopy (c : AnnularChart U M) (s : RegularFrame M w) (u : Set U.X)
    (g : E → U.X → U.X) (f : Circle → U.X)
    (sf : ∀ z, SmoothAt smoothCircle U.toOpenManifold f z) (fu : ∀ z, f z ∈ u) :
    ∀ᶠ p in haarAE (E × ℝ), PerturbationAt U.toOpenManifold U.toOpenManifold u 0 g p.1 →
      ∀ z, w (c.f (g p.1 (f z), spin p.2)) = 0 := by
  let P := vec (E × ℝ)
  let a : P.X → E := Prod.fst
  let b : P.X → ℝ := Prod.snd
  let H (x : P.X × Circle) := (g (a x.1) (f x.2), spin (b x.1))
  filter_upwards [generic_clear (E := E × ℝ) rfl s (c.f ∘ H)] with p hp
  intro r z
  have ha : SmoothAt P (vec E) a p :=
    smoothAt_id.post _ contDiff_fst _
  have hb : SmoothAt P R b p :=
    smoothAt_id.post _ contDiff_snd _
  have l := r.smoothAt _ (fu z)
  have t : LocalDiffeoAt R smoothCircle spin (b p) := spin_here _
  have hH : SmoothAt (P.prod smoothCircle) (U.toOpenManifold.prod smoothCircle) H (p, z) := by
    have l₀ := (smoothAt_fst (A := P) (B := smoothCircle) (z := (p, z))).comp_smoothMap ha
    have l₁ := (smoothAt_snd (A := P) (B := smoothCircle) (z := (p, z))).comp_smoothMap (sf z)
    have l₂ := (smoothAt_fst (A := P) (B := smoothCircle) (z := (p, z))).comp_smoothMap hb
    exact ((l₀.pair l₁).comp_smoothMap l).pair (l₂.comp_smoothMap t.smoothAt)
  have hn := annularChart_here c (H (p, z))
  refine hp z (hn.smoothAt.comp hH) ?_
  erw [hn.smoothAt.d_comp hH]
  apply hn.bij.2.comp
  rintro ⟨v, v'⟩
  obtain ⟨q, hq, _⟩ := r.move _ (fu z) ∅ (by simp) (by simp) v
  obtain ⟨q', hq'⟩ := t.bij.2 v'
  refine ⟨((q, q'), 0), (hH.d_slice_left _).symm.trans ?_⟩
  erw [(l.slice_left.comp ha).d_pair (t.smoothAt.comp hb),
    l.slice_left.d_comp ha, t.smoothAt.d_comp hb]
  erw [d_self _ _ Prod.fst, d_self _ _ Prod.snd, fderiv_fst, fderiv_snd]
  exact Prod.ext hq hq'

variable {I : Type} [Finite I]

omit [FiniteDimensional ℝ E] in
lemma radial {P : E → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ x in 𝓝 0, ∀ t ∈ seg, P (t • x) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun x hx t ht => h ?_⟩
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) ht.2)
    ((dist_zero_right x).symm.trans_lt hx)

lemma avoidByIsotopy (c : AnnularChart U M) (s : RegularFrame M w)
    (f : I → Circle → U.X) (sf : ∀ j z, SmoothAt smoothCircle U.toOpenManifold (f j) z) :
    ∃ (t : ℝ) (H : unitInterval × U.X → U.X),
      Continuous H ∧ (∀ x, H (1, x) = x) ∧
      (∀ x, SmoothAt U.toOpenManifold U.toOpenManifold (fun y => H (0, y)) x) ∧
      ∀ j z, w (c.f (H (0, f j z), spin t)) = 0 := by
  have hk : IsCompact (⋃ j, range (f j)) :=
    isCompact_iUnion fun j => isCompact_range
      (continuous_iff_continuousAt.mpr fun z => (sf j z).continuous)
  obtain ⟨u, sub, ku, _⟩ := compact_neighborhood U hk isOpen_univ (subset_univ _)
  obtain ⟨m, g, hg⟩ := exists_perturbation U.toOpenManifold U.toOpenManifold u.isOpen ku
    (f := id) (fun _ _ => smoothAt_id) 0
  have h := haarAE_frequently
    (eventually_all.mpr fun j => generic_avoidByIsotopy c s u g (f j) (sf j)
      (fun z => sub (mem_iUnion.mpr ⟨j, _, rfl⟩))) 0
  have tf : Tendsto Prod.fst (𝓝 (0 : Skein.Euclidean m × ℝ)) (𝓝 0) :=
    continuous_fst.tendsto _
  obtain ⟨⟨p, t⟩, hp, r, hs⟩ :=
    (h.and_eventually (tf.eventually (hg.perturbation.and (radial hg.smoothAt)))).exists
  let k (a : unitInterval) := (1 - (a : ℝ)) • p
  have ck : Continuous k := by unfold k; fun_prop
  have st (a : unitInterval) (x : U.X) :
      SmoothAt ((vec (Skein.Euclidean m)).prod U.toOpenManifold) U.toOpenManifold (uncurry g) (k a, x) :=
    hs _ (unitInterval.symm a).property x smoothAt_id
  refine ⟨t, fun z => g (k z.1) z.2, ?_, ?_, fun x => (st 0 x).slice, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (st z.1 z.2).continuous.comp (f := fun y : unitInterval × U.X => (k y.1, y.2))
      (((ck.comp continuous_fst).prodMk continuous_snd).continuousAt)
  · intro x
    simp [k, hg.zero]
  intro j z
  dsimp only
  rw [show k 0 = p from by simp [k]]
  exact hp j r z

lemma dense_compl_curves (f : I → Circle → U.X) (sf : ∀ j z, SmoothAt smoothCircle U.toOpenManifold
      (f j) z) :
    Dense (⋃ j, range (f j))ᶜ := by
  have : SecondCountableTopology smoothCircle.X := inferInstanceAs (SecondCountableTopology Circle)
  intro x
  obtain ⟨a, hx⟩ :
      ∃ a : PartialDiffeo U.toOpenManifold (TangleCategory.Euclidean 2), x ∈ a.source :=
    U.atlas.exists_euclidean_chart x
  have ha := localDiffeoAt_partialDiffeo a.symm (a.map_source hx)
  have tend : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    have h : Tendsto a.symm (𝓝 (a x)) (𝓝 (a.symm (a x))) := ha.smoothAt.continuous
    rwa [show a.symm (a x) = x from a.left_inv hx] at h
  rw [mem_closure_iff_frequently]
  apply tend.frequently
  have h := haarAE_frequently (E := Skein.Euclidean 2)
    (eventually_all.mpr fun j => haarAE_regular (TangleCategory.Euclidean 2).atlas.dim smoothCircle (a ∘ f j)) (a x)
  apply (h.and_eventually (a.open_target.eventually_mem (a.map_source hx))).mono
  rintro p ⟨hp, ht⟩ n
  obtain ⟨j, z, hz⟩ := mem_iUnion.mp n
  have sur := hp j z ((congrArg a hz).trans (a.right_inv ht))
    ((localDiffeoAt_partialDiffeo a (hz.symm ▸ a.map_target ht)).smoothAt.comp (sf j z))
  have le := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (derivAt smoothCircle (TangleCategory.Euclidean 2) (a ∘ f j) z).toLinearMap from sur)
  rw [(TangleCategory.Euclidean 2).atlas.dim, smoothCircle.atlas.dim] at le
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) le

lemma short_interval {t : ℝ} {D : Set ℝ} (h : D ∈ 𝓝 t) :
    ∃ i : Interval, i.Short ∧ Icc i.lo i.hi ⊆ D := by
  obtain ⟨l, tl, sub⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem h (gt_mem_nhds (show t < t + 1 by linarith))) (exists_gt t)
  obtain ⟨b, tb, bl⟩ := exists_between tl
  refine ⟨Interval.join t b tb, ?_⟩
  rw [Interval.short_iff, Interval.join_lo, Interval.join_hi]
  exact ⟨(sub ⟨tb.le, bl⟩).2, fun z hz => (sub ⟨hz.1, hz.2.trans_lt bl⟩).1⟩

lemma clear_neighborhood (c : AnnularChart U M) (s : RegularFrame M w)
    {K} (hk : IsCompact K) (t : ℝ)
    (off : ∀ x ∈ K, w (c.f (x, spin t)) = 0) :
    ∃ (u : Opens U.X) (i : Interval), K ⊆ u ∧ c.RelativelyCompactGap w (openInclusion U u) i := by
  have o :=
    (open_blank s).preimage ((annularChart_continuous c).comp
        (continuous_id.prodMap angle_continuous))
  obtain ⟨D, E, oD, oE, kD, tE, sub⟩ := generalized_tube_lemma hk
    (t := {t}) isCompact_singleton o (by rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact off x hx)
  obtain ⟨i, hi, h⟩ := short_interval (oE.mem_nhds (tE rfl))
  obtain ⟨u, hu, ku, ud⟩ := compact_neighborhood U hk oD kD
  have eq : range (openInclusion U u).f = u := Subtype.range_val
  refine ⟨u, i, hu, hi, by rwa [eq], ?_⟩
  rw [eq]
  exact fun x hx z hz => sub (a := (x, z)) ⟨ud hx, h hz⟩

def RepresentedNear (K : Set U.X) {x y : U.X} (r : PathClass y x) (g : PathClass x x) :=
  y ∈ K ∧ ∀ (u : Opens U.X), K ⊆ u → ∀ hy : y ∈ u,
    ∃ f : PathClass (⟨y, hy⟩ : (openPart U u).X) ⟨y, hy⟩,
      (f.map (onMap (openInclusion U u))).trans r = r.trans g

lemma representedNear {K : Set U.X}
    {x : U.X} {g : PathClass x x}
    {f : Circle → U.X} (cf : Continuous f) (hg : RepresentsPath (f ∘ circleLoop) g)
    {H : unitInterval × U.X → U.X} (cH : Continuous H)
    (stop : ∀ y, H (1, y) = y) (mem : ∀ z, H (0, f z) ∈ K)
    {r : PathClass (H (0, x)) x} (hr : RepresentsPath (fun a => H (a, x)) r) :
    RepresentedNear K r g := by
  have hx : f (spin 0) = x := hg.start
  refine ⟨?_, ?_⟩
  · rw [← hx]; exact mem _
  intro u sub hy
  let e (z : Circle) : (openPart U u).X := ⟨H (0, f z), sub (mem z)⟩
  have ce : Continuous e := (cH.comp (continuous_const.prodMk cf)).subtype_mk _
  have eq : e (spin 0) = ⟨_, hy⟩ := Subtype.ext (congrArg (fun z => H (0, z)) hx)
  obtain ⟨p, hp⟩ := RepresentsPath.exists_class (ce.comp circleLoop.continuous) eq
    ((congrArg e circleLoop.target).trans eq)
  refine ⟨p, RepresentsPath.follow (H := fun z => H (z.1, f z.2))
    (cH.comp (continuous_id.prodMap cf))
    (hp.map (onMap (openInclusion U u))) ?_ ?_⟩
  · simp only [stop]
    exact hg
  · simp only [hx]
    exact hr

lemma roam (c : AnnularChart U M) (s : RegularFrame M w)
    (δ : I → BasedLoopClass U.X) :
    ∃ (K : Set U.X) (u : Opens U.X) (i : Interval),
      IsCompact K ∧ Dense Kᶜ ∧ K ⊆ u ∧ c.RelativelyCompactGap w (openInclusion U u) i ∧
      ∃ (y : U.X → U.X) (r : ∀ x, PathClass (y x) x),
        ∀ j, RepresentedNear K (r (δ j).1) (δ j).2 := by
  choose f sf hf using fun j => exists_smooth_loop (M := U) (δ j).2
  obtain ⟨t, H, cH, stop, sH, off⟩ := avoidByIsotopy c s f sf
  let e (j : I) (z : Circle) := H (0, f j z)
  have se (j z) : SmoothAt smoothCircle U.toOpenManifold (e j) z :=
    (sH _).comp (sf j z)
  let K := ⋃ j, range (e j)
  have hk : IsCompact K := isCompact_iUnion fun j => isCompact_range
    (continuous_iff_continuousAt.mpr fun z => (se j z).continuous)
  obtain ⟨u, i, ku, hu⟩ := clear_neighborhood c s hk t (by
    intro x hx
    obtain ⟨j, z, rfl⟩ := mem_iUnion.mp hx
    exact off j z)
  choose r hr using fun x => RepresentsPath.exists_class (f := fun a => H (a, x))
    (cH.comp (continuous_id.prodMk continuous_const)) rfl (stop x)
  exact ⟨K, u, i, hk, dense_compl_curves e se, ku, hu, _, r,
    fun j => representedNear (K := K) (continuous_iff_continuousAt.mpr fun z => (sf j z).continuous)
      (hf j) cH stop (fun z => mem_iUnion.mpr ⟨j, _, rfl⟩) (hr _)⟩

theorem loopFamily (c : AnnularChart U M) (δ : I → BasedLoopClass U.X) (s : RegularFrame M w) :
    ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U)
      (i : Interval), c.RelativelyCompactGap w p i ∧
    ∀ r, ∃ e, Conjugate (onBasedLoop p e) (δ r) := by
  obtain ⟨K, u, i, _, _, sub, hu, y, r, visit⟩ := roam c s δ
  refine ⟨_, _, _, hu, fun j => ?_⟩
  obtain ⟨f, h⟩ := (visit j).2 u sub (sub (visit j).1)
  exact ⟨⟨_, f⟩, _, h⟩

theorem based (c : AnnularChart U M) (s : RegularFrame M w)
    (carve : ∀ {K : Set U.X} {u i}, IsCompact K → Dense Kᶜ → K ⊆ (u : Opens U.X) →
      c.RelativelyCompactGap w (openInclusion U u) i →
      ∃ v : Opens U.X, K ⊆ v ∧ (c.pre (openInclusion U v)).CollaredGap w i)
    {x : U.X} (g : I → PathClass x x) :
    ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U)
      (i : Interval), (c.pre p).CollaredGap w i ∧
    ∃ (y : V.X) (r : PathClass (p.f y) x) (f : I → PathClass y y),
      ∀ j, ((f j).map (onMap p)).trans r = r.trans (g j) := by
  let δ (j : Option I) : BasedLoopClass U.X := ⟨x, j.elim (.refl x) g⟩
  obtain ⟨K, u, i, k, thin, sub, hu, y, r, visit⟩ := roam c s δ
  obtain ⟨v, kv, hv⟩ := carve k thin sub hu
  have hy : y x ∈ v := kv (visit none).1
  refine ⟨_, _, _, hv, ⟨_, hy⟩, r x, ?_⟩
  choose f h using fun j => (visit (some j)).2 v kv hy
  exact ⟨f, h⟩

variable {Z : Type} {T : LocalReading M w Z} {c : AnnularChart U M}

/-- Reading on a fixed representative. -/
def HasLocalValue (T : LocalReading M w Z) (c : AnnularChart U M) (f : Circle → U.X) (z : Z) :=
  ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U)
    (h : (c.pre p).Gap w)
    (g : Circle → V.X) (cg : Continuous g), p.f ∘ g = f ∧
    T.read (c.pre p) h (circleLoopBasedLoopClass g cg) = z

def HasEmptySlice (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold) (f : Circle → U.X) :=
  ∃ t : ℝ, ∀ z, w (c.f (f z, spin t)) = 0

variable {f : Circle → U.X} {z : Z}

lemma HasLocalValue.hasEmptySlice (h : HasLocalValue T c f z) : HasEmptySlice c w f := by
  obtain ⟨V, p, ⟨i, hi, b⟩, g, _, rfl, _⟩ := h
  refine ⟨i.f (0 : Band), fun x => ?_⟩
  have h := b _ ⟨(g x, 0), rfl⟩
  change w (((c.pre p).slot i).f _) = _ at h
  rw [AnnularChart.slot_f _ hi] at h
  exact h

lemma HasLocalValue.continuous (h : HasLocalValue T c f z) : Continuous f := by
  obtain ⟨V, p, _, g, cg, rfl, _⟩ := h
  exact p.embedding.continuous.comp cg

lemma hasLocalValue_shrink (T : LocalReading M w Z) (p : Manifold.Collars.OrientedEmbedding V U)
    (h : (c.pre p).Gap w)
    {g : Circle → V.X} (cg : Continuous g)
    {W : Manifold.Collars.OrientedManifold 2} (q : Manifold.Collars.OrientedEmbedding W U)
      (sub : range q.f ⊆ range p.f)
    {e : Circle → W.X} (ce : Continuous e) (eq : q.f ∘ e = p.f ∘ g) :
    ∃ hq, T.read (c.pre q) hq (circleLoopBasedLoopClass e ce) = T.read (c.pre p) h
      (circleLoopBasedLoopClass g cg) := by
  obtain ⟨r, rfl⟩ : ∃ r : Manifold.Collars.OrientedEmbedding W V, q = r.comp p :=
    ⟨Manifold.Collars.InteriorCuts.pull q p (fun x => sub ⟨x, rfl⟩),
      Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => (Manifold.Collars.InteriorCuts.pull_val q p _ x).symm)⟩
  obtain rfl : g = onMap r ∘ e := funext fun x => p.inj (congrFun eq.symm x)
  rw [circleLoop_post e ce]
  exact ⟨h.pre r, T.pre (c.pre p) h r _⟩

lemma HasLocalValue.uniq {z' : Z} (hz : HasLocalValue T c f z) (hz' : HasLocalValue T c f z') :
    z = z' := by
  have cf := hz.continuous
  obtain ⟨_, p, h, g, cg, eg, rfl⟩ := hz
  obtain ⟨_, q, k, j, cj, ej, rfl⟩ := hz'
  let u : Opens U.X := ⟨_, p.embedding.isOpen_range.inter q.embedding.isOpen_range⟩
  have ce :
      Continuous (fun x => (⟨f x, ⟨_, congrFun eg x⟩, _, congrFun ej x⟩ : (openPart U u).X)) :=
    cf.subtype_mk _
  obtain ⟨_, ep⟩ := hasLocalValue_shrink T p h cg (openInclusion U u)
    (by rintro _ ⟨x, rfl⟩; exact x.2.1) ce eg.symm
  obtain ⟨_, eq⟩ := hasLocalValue_shrink T q k cj (openInclusion U u)
    (by rintro _ ⟨x, rfl⟩; exact x.2.2) ce ej.symm
  exact ep.symm.trans eq

lemma HasEmptySlice.neighborhood (s : RegularFrame M w) (h : HasEmptySlice c w f)
    (cf : Continuous f) :
    ∃ (u : Opens U.X) (i : Interval), (∀ z, f z ∈ u) ∧ c.RelativelyCompactGap w
      (openInclusion U u) i := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, i, sub, h⟩ := clear_neighborhood c s (isCompact_range cf) t
    (by rintro _ ⟨x, rfl⟩; exact ht x)
  exact ⟨u, i, fun z => sub ⟨_, rfl⟩, h⟩

lemma hasLocalValue_walk (T : LocalReading M w Z) {u : Opens U.X}
    (h : (c.pre (openInclusion U u)).Gap w)
    {H : unitInterval × Circle → U.X} (cH : Continuous H)
    (in_u : ∀ z, H z ∈ u) :
    HasLocalValue T c (fun x => H (0, x)) = HasLocalValue T c (fun x => H (1, x)) := by
  let e : unitInterval × Circle → (openPart U u).X := fun z => ⟨H z, in_u z⟩
  have ce : Continuous e := cH.subtype_mk _
  let f (t : unitInterval) : C(Circle, (openPart U u).X) :=
    ⟨fun x => e (t, x), ce.comp (continuous_const.prodMk continuous_id)⟩
  let d (t : unitInterval) := circleLoopBasedLoopClass (f t) (f t).continuous
  have conj : Conjugate (d 0) (d 1) :=
    circleLoop_conjugate_iff.mpr ⟨⟨⟨e, ce⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have eq (t) (z) : HasLocalValue T c (fun x => H (t, x)) z ↔ z = T.read _ h (d t) := by
    have p : HasLocalValue T c (fun x => H (t, x)) (T.read _ h (d t)) :=
      ⟨_, _, h, _, (f t).continuous, rfl, rfl⟩
    exact ⟨fun q => q.uniq p, fun he => he.symm ▸ p⟩
  funext z
  rw [eq, eq, T.conj _ h conj]

lemma hasLocalValue_homotopy (T : LocalReading M w Z) (s : RegularFrame M w)
    {H : ℝ × Circle → U.X} (cH : Continuous H)
    (free : ∀ t ∈ seg, HasEmptySlice c w (fun x => H (t, x))) :
    HasLocalValue T c (fun x => H (0, x)) = HasLocalValue T c (fun x => H (1, x)) := by
  let p (t : ℝ) := HasLocalValue T c (fun x => H (t, x))
  have con : IsPreconnected seg := isPreconnected_Icc
  refine con.induction₂ (fun t t' => p t = p t') ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  obtain ⟨u, i, hu, h⟩ :=
    (free t ht).neighborhood s (cH.comp (continuous_const.prodMk continuous_id))
  obtain ⟨a, b, oa, _, ta, hb, sub⟩ := generalized_tube_lemma
    (s := {t}) isCompact_singleton isCompact_univ (u.isOpen.preimage cH)
    (by rintro ⟨_, x⟩ ⟨rfl, _⟩; exact hu x)
  obtain ⟨ε, hε, sε⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (ta rfl))
  apply mem_nhdsWithin_of_mem_nhds
  refine mem_of_superset (Metric.ball_mem_nhds t hε) (fun t' ht' => ?_)
  have bt := Metric.mem_ball_self (x := t) hε
  obtain ⟨q, hq⟩ := ((convex_ball t ε).isPathConnected ⟨_, bt⟩).joinedIn t bt t' ht'
  have eq : p (q 0) = p (q 1) := hasLocalValue_walk T h.gap
    (H := fun z => H (q z.1, z.2)) (cH.comp (q.continuous.prodMap continuous_id))
    (fun z => sub (a := (_, z.2)) ⟨sε (hq _), hb trivial⟩)
  rw [q.source, q.target] at eq
  exact eq

def SmoothChartFamily (r : E → AnnularChart U M) :=
  ∀ x, SmoothAt ((vec E).prod (U.toOpenManifold.prod smoothCircle)) M.inside.toOpenManifold
    (fun z => (r z.1).f z.2) x

lemma place_here (p : Manifold.Collars.OrientedEmbedding V U) (x) :
    LocalDiffeoAt V.toOpenManifold U.toOpenManifold p.f x :=
  p.preservesOrientation.regular x

lemma smoothChartFamily_spins (p : Manifold.Collars.OrientedEmbedding V U)
    {r : E → AnnularChart U M} (sr : SmoothChartFamily r) (a : E) :
    AnnularChart.SmoothFamily (fun t => (r (t • a)).pre p) := by
  intro t _ x
  let hf := smoothAt_fst (A := R) (B := V.toOpenManifold.prod smoothCircle) (z := (t, x))
  have l := hf.post (fun t : ℝ => t • a) (contDiff_id.smul contDiff_const) rfl
  have h :
      LocalDiffeoAt (V.toOpenManifold.prod smoothCircle) (U.toOpenManifold.prod smoothCircle)
        (Prod.map p.f id) x :=
    (place_here p x.1).prod localDiffeoAt_id
  exact (sr _).comp (l.pair (h.smoothAt.comp smoothAt_snd))

lemma HasLocalValue.near (s : RegularFrame M w) {r : E → AnnularChart U M}
    (sr : SmoothChartFamily r)
    (h : HasLocalValue T (r 0) f z) :
    ∀ᶠ a in 𝓝 0, HasLocalValue T (r a) f z := by
  obtain ⟨u, i, hu, d⟩ := h.hasEmptySlice.neighborhood s h.continuous
  let p := openInclusion U u
  have n := d.near (c := r) (w := fun _ => w)
    (continuous_iff_continuousAt.mpr fun x => (sr x).continuous)
    ((open_blank s).preimage continuous_snd)
  let g : Circle → (openPart U u).X := fun x => ⟨f x, hu x⟩
  have cg : Continuous g := h.continuous.subtype_mk _
  filter_upwards [radial n] with a ha
  let b (t : ℝ) := t • a
  have eq := T.move (fun t => (r (b t)).pre p)
    (ha 0 (left_mem_Icc.mpr zero_le_one)).gap (ha 1 (right_mem_Icc.mpr zero_le_one)).gap
    (circleLoopBasedLoopClass g cg) i (smoothChartFamily_spins p sr a) d.short (fun t ht => (ha t ht).blank)
  have hz : HasLocalValue T (r (b 0)) f z := by rwa [show b 0 = 0 by exact zero_smul _ _]
  rw [← show b 1 = a by exact one_smul _ _]
  refine ⟨_, p, (ha _ (right_mem_Icc.mpr zero_le_one)).gap, g, cg, rfl, ?_⟩
  exact eq.symm.trans (hz.uniq ⟨_, p, _, g, cg, rfl, rfl⟩).symm

lemma hasLocalValue_of_hasValue {δ} (h : T.HasValue c δ z) :
    ∃ f : Circle → U.X, (∀ x, SmoothAt smoothCircle U.toOpenManifold f x) ∧
      ∃ h : HasLocalValue T c f z, Conjugate (circleLoopBasedLoopClass f h.continuous) δ := by
  obtain ⟨V, p, ⟨x, g⟩, gap, conj, rfl⟩ := h
  obtain ⟨e, se, he⟩ := exists_smooth_loop (M := V) g
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun x => (se x).continuous
  rw [← he.as_circleLoop ce] at conj ⊢
  refine ⟨onMap p ∘ e, fun x => (place_here p _).smoothAt.comp (se x),
    ⟨_, p, gap, e, ce, rfl, rfl⟩, ?_⟩
  rw [circleLoop_post e ce]
  exact conj

def AdmitsPerturbation (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold)
    (H : ℝ × Circle → U.X) :=
  ∃ (m : ℕ) (r : Skein.Euclidean m → AnnularChart U M), SmoothChartFamily r ∧ r 0 = c ∧
    ∃ᶠ a in 𝓝 0, ∀ t ∈ seg, HasEmptySlice (r a) w (fun x => H (t, x))

theorem unique (s : RegularFrame M w)
    (sail : ∀ H, (∀ x, SmoothAt (R.prod smoothCircle) U.toOpenManifold H x) →
        AdmitsPerturbation c w H)
    {δ z'} (hz : T.HasValue c δ z) (hz' : T.HasValue c δ z') : z = z' := by
  obtain ⟨f, sf, pf, ef⟩ := hasLocalValue_of_hasValue hz
  obtain ⟨g, sg, pg, eg⟩ := hasLocalValue_of_hasValue hz'
  obtain ⟨H, sH, h0, h1⟩ := exists_smooth_homotopy (M := U) sf sg (ef.trans eg.symm)
  obtain ⟨m, r, sr, rfl, h⟩ := sail H sH
  obtain ⟨a, free, pf', pg'⟩ := (h.and_eventually ((pf.near s sr).and (pg.near s sr))).exists
  have eq := hasLocalValue_homotopy T s (H := H)
    (continuous_iff_continuousAt.mpr fun x => (sH x).continuous) free
  simp only [h0, h1] at eq
  exact pf'.uniq (eq.symm ▸ pg')

end Sweep.GapPerturbation

end

end OAI.Geometry.ExoticSphere
