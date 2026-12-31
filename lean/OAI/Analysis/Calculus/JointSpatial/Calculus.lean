module

public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.Analysis.Calculus.JetBounds.Definition

/-!
# Calculus with jointly continuous spatial derivatives

Basic API for `SpatialContDiffOn k f S`.

Here `f : T → E → F`, with `T` the parameter (often time).
On each slice of `S` we require spatial `ContDiffAt`, and we require joint
continuity on `S` of all required spatial derivatives. No assumptions on `S`.

* Basic API, including induction via `cxOn_succ_iff` on slice-open domains
* Operations and relations to joint smoothness (`cxOn_of_contDiffOn`)
* Strong parameter-dependent chain rule (`Calculus.JointSpatial.SpatialContDiffOn.chain`, `Calculus.JointSpatial.SpatialContDiffOn.hasFDeriv_comp_iff`),
  upgrading to joint smoothness in space and parameter (`Calculus.JointSpatial.SpatialContDiffOn.contDiffOn_uncurry`)
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public section

namespace JointSpatial

open Filter Set
open scoped Topology ContDiff

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Type*} [TopologicalSpace T]

/-- Spatial C^k with joint continuity of all spatial derivatives on S.
For k=ω, requires spatial analyticity. -/
structure SpatialContDiffOn (k : ℕ∞ω) (f : T → E → F) (S : Set (T × E)) : Prop where
  smooth : ∀ {t x}, (t, x) ∈ S → ContDiffAt ℝ k (f t) x
  cont : ∀ (i : ℕ), i ≤ k → ContinuousOn (fun p => iteratedFDeriv ℝ i (f p.1) p.2) S

end

open scoped FastNormed

variable {T E F G : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set (T × E)} {f : T → E → F} {k l : ℕ∞ω}

/-! ## Basic API -/

lemma SpatialContDiffOn.mono (hf : SpatialContDiffOn k f S) {S' : Set (T × E)} (h : S' ⊆ S) :
    SpatialContDiffOn k f S' :=
  ⟨fun hx => hf.smooth (h hx), fun _ hi => (hf.cont _ hi).mono h⟩

lemma SpatialContDiffOn.of_le (hf : SpatialContDiffOn k f S) (h : l ≤ k) : SpatialContDiffOn l f S :=
  ⟨fun hx => (hf.smooth hx).of_le h, fun _ hi => hf.cont _ (hi.trans h)⟩

lemma cxOn_of_nhds {D : Set (T × E)}
    (h : ∀ p ∈ D, ∃ U ∈ 𝓝[D] p, SpatialContDiffOn k f U) :
    SpatialContDiffOn k f D := by
  constructor
  · intro t x hx
    obtain ⟨_, hn, hf⟩ := h _ hx
    exact hf.smooth (mem_of_mem_nhdsWithin hx hn)
  · intro i hi p hp
    obtain ⟨_, hn, hf⟩ := h _ hp
    exact (hf.cont i hi p (mem_of_mem_nhdsWithin hp hn)).mono_of_mem_nhdsWithin hn

private lemma cont_zero_iff :
    ContinuousOn (fun p => iteratedFDeriv ℝ 0 (f p.1) p.2) S ↔
      ContinuousOn (fun p => f p.1 p.2) S := by
  let L := continuousMultilinearCurryFin0 ℝ E F
  simp only [iteratedFDeriv_zero_eq_comp]
  exact L.symm.toHomeomorph.comp_continuousOn_iff _ _

private lemma cont_succ_iff {i : ℕ} :
    ContinuousOn (fun p => iteratedFDeriv ℝ (i + 1) (f p.1) p.2) S ↔
      ContinuousOn (fun p => iteratedFDeriv ℝ i (fderiv ℝ (f p.1)) p.2) S := by
  let L := continuousMultilinearCurryRightEquiv' ℝ i E F
  simp only [iteratedFDeriv_succ_eq_comp_right]
  exact L.symm.toHomeomorph.comp_continuousOn_iff _ _

lemma SpatialContDiffOn.continuousOn (hf : SpatialContDiffOn k f S) :
    ContinuousOn (fun p => f p.1 p.2) S :=
  cont_zero_iff.mp (hf.cont 0 (by simp))

lemma SpatialContDiffOn.fiber {I : Set T} {U : Set E}
    (hf : SpatialContDiffOn k f (I ×ˢ U)) {x : E} (hx : x ∈ U) :
    ContinuousOn (fun t => f t x) I :=
  hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hx⟩)

lemma SpatialContDiffOn.congr (hf : SpatialContDiffOn k f S) {g : T → E → F}
    (h : ∀ ⦃t x⦄, (t, x) ∈ S → g t =ᶠ[𝓝 x] f t) :
    SpatialContDiffOn k g S :=
  ⟨fun hx => (hf.smooth hx).congr_of_eventuallyEq (h hx), fun i hi =>
    (hf.cont i hi).congr fun _ hx => ((h hx).iteratedFDeriv ℝ i).eq_of_nhds⟩

lemma SpatialContDiffOn.fderiv (hf : SpatialContDiffOn k f S) (h : l + 1 ≤ k) :
    SpatialContDiffOn l (fun t => fderiv ℝ (f t)) S := by
  refine ⟨fun hx => (hf.smooth hx).fderiv_right h, fun i hi => ?_⟩
  have hi' : (↑(i + 1 : ℕ) : ℕ∞ω) ≤ k := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left hi 1).trans h
  exact cont_succ_iff.mp (hf.cont _ hi')

lemma SpatialContDiffOn.diff (hf : SpatialContDiffOn k f S)
    (h : 1 ≤ k) {t : T} {x : E} (hx : (t, x) ∈ S) :
    DifferentiableAt ℝ (f t) x :=
  (hf.smooth hx).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one h))

lemma SpatialContDiffOn.continuousOn_fderiv (hf : SpatialContDiffOn k f S) (h : 1 ≤ k) :
    ContinuousOn (fun p => _root_.fderiv ℝ (f p.1) p.2) S :=
  (hf.fderiv (l := 0) (by simpa)).continuousOn

lemma SpatialContDiffOn.contDiff {I : Set T}
    (hf : SpatialContDiffOn k f (I ×ˢ univ)) {t : T} (ht : t ∈ I) :
    ContDiff ℝ k (f t) :=
  contDiff_iff_contDiffAt.mpr fun x => hf.smooth ⟨ht, mem_univ x⟩

lemma cxOn_zero_iff (hs : ∀ t, IsOpen {x | (t, x) ∈ S}) :
    SpatialContDiffOn 0 f S ↔ ContinuousOn (fun p => f p.1 p.2) S := by
  refine ⟨SpatialContDiffOn.continuousOn, fun h => ⟨?_, ?_⟩⟩
  · intro t x hx
    have hc : ContinuousOn (f t) {x | (t, x) ∈ S} :=
      h.comp (continuousOn_const.prodMk continuousOn_id) fun _ hm => hm
    exact (contDiffOn_zero.mpr hc).contDiffAt ((hs t).mem_nhds hx)
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact cont_zero_iff.mpr h

/-- Recursion via spatial derivative. The continuity assumption is essential
(e.g., constant functions of space might otherwise vary arbitrarily with the parameter). -/
lemma cxOn_succ_iff (hs : ∀ t, IsOpen {x | (t, x) ∈ S}) (hk : k ≠ ⊤) :
    SpatialContDiffOn (k + 1) f S ↔
    ContinuousOn (fun p => f p.1 p.2) S ∧
    (∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (f t) x) ∧
    SpatialContDiffOn k (fun t => fderiv ℝ (f t)) S := by
  refine ⟨fun h => ⟨h.continuousOn, fun _ _ => h.diff (by simp), h.fderiv le_rfl⟩, ?_⟩
  rintro ⟨hc, hd, hf⟩
  constructor
  · intro t x hx
    have : ContDiffOn ℝ (k + 1) (f t) {x | (t, x) ∈ S} :=
      (contDiffOn_succ_iff_fderiv_of_isOpen (hs t)).mpr
        ⟨fun y hy => (hd t y hy).differentiableWithinAt, fun h => (hk h).elim,
         fun _ hy => (hf.smooth hy).contDiffWithinAt⟩
    exact this.contDiffAt ((hs t).mem_nhds hx)
  · rintro (_ | i) hi
    · exact ((cxOn_zero_iff hs).mpr hc).cont 0 (by simp)
    · refine cont_succ_iff.mpr (hf.cont i ?_)
      obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hk
      rw [Nat.cast_succ] at hi
      exact WithTop.coe_le_coe.mpr
        ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (WithTop.coe_le_coe.mp hi))

lemma cxOn_infty_iff : SpatialContDiffOn ∞ f S ↔ ∀ n : ℕ, SpatialContDiffOn n f S := by
  constructor
  · exact fun h n => h.of_le (nat_le_infty _)
  · intro h
    exact ⟨fun hx => contDiffAt_infty.mpr fun n => (h n).smooth hx,
      fun i _ => (h i).cont i le_rfl⟩

/-! ## Compositional calculus -/

lemma SpatialContDiffOn.param (hf : SpatialContDiffOn k f S)
    {T' : Type*} [TopologicalSpace T'] {S' : Set (T' × E)} (q : T' → T)
    (hq : ContinuousOn (fun p => q p.1) S')
    (hm : MapsTo (fun p => (q p.1, p.2)) S' S) :
    SpatialContDiffOn k (fun t => f (q t)) S' :=
  ⟨fun hx => hf.smooth (hm hx),
    fun i hi => (hf.cont i hi).comp (hq.prodMk continuousOn_snd) hm⟩

lemma cxOn_param {c : T → F} (h : ContinuousOn (fun p => c p.1) S) :
    SpatialContDiffOn k (fun t _ => c t) S := by
  refine ⟨fun _ => contDiffAt_const, ?_⟩
  rintro (_ | i) _
  · exact (cont_zero_iff (f := fun t _ => c t)).mpr h
  · simp only [iteratedFDeriv_succ_const]
    exact continuousOn_const

lemma cxOn_const (c : F) : SpatialContDiffOn k (fun _ _ => c) S :=
  cxOn_param continuousOn_const

lemma cxOn_space {f : E → F} (h : ∀ t x, (t, x) ∈ S → ContDiffAt ℝ k f x) :
    SpatialContDiffOn k (fun _ => f) S :=
  ⟨h _ _, fun _ hi _ hp =>
    ((h _ _ hp).continuousAt_iteratedFDeriv hi).comp_continuousWithinAt
      continuousAt_snd.continuousWithinAt⟩

lemma cxOn_id : SpatialContDiffOn k (fun _ x => x) S :=
  cxOn_space fun _ _ _ => contDiffAt_id

lemma SpatialContDiffOn.prodMk (hf : SpatialContDiffOn k f S)
    {g : T → E → G} (hg : SpatialContDiffOn k g S) :
    SpatialContDiffOn k (fun t x => (f t x, g t x)) S := by
  refine ⟨fun hx => (hf.smooth hx).prodMk (hg.smooth hx), fun i hi => ?_⟩
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G
  refine (L.continuous.comp_continuousOn ((hf.cont i hi).prodMk (hg.cont i hi))).congr
    (fun p hp => ?_)
  exact iteratedFDeriv_prodMk (hf.smooth hp) (hg.smooth hp) hi

lemma SpatialContDiffOn.comp {g : T → F → G} {U : Set (T × F)}
    (hg : SpatialContDiffOn k g U) (hf : SpatialContDiffOn k f S)
    (h : MapsTo (fun p => (p.1, f p.1 p.2)) S U) :
    SpatialContDiffOn k (fun t x => g t (f t x)) S := by
  refine ⟨fun hx => (hg.smooth (h hx)).comp _ (hf.smooth hx), fun i hi => ?_⟩
  let a (p : T × E) := ftaylorSeries ℝ (g p.1) (f p.1 p.2)
  let b (p : T × E) := ftaylorSeries ℝ (f p.1) p.2
  suffices ContinuousOn (fun p => (a p).taylorComp (b p) i) S from
    this.congr fun _ hp => iteratedFDeriv_comp (hg.smooth (h hp)) (hf.smooth hp) hi
  -- As in Mathlib's Faa di Bruno continuity argument, compose continuous coefficients
  -- with the multilinear operator attached to each ordered partition.
  apply continuousOn_finsetSum
  intro c _
  have ha : ContinuousOn (fun p => a p c.length) S :=
    (hg.cont _ ((Nat.cast_le.mpr c.length_le).trans hi)).comp
      (continuousOn_fst.prodMk hf.continuousOn) h
  have hb : ContinuousOn (fun p j => b p (c.partSize j)) S :=
    continuousOn_pi.mpr fun j =>
      hf.cont _ ((Nat.cast_le.mpr (c.partSize_le j)).trans hi)
  let L := c.compAlongOrderedFinpartitionL ℝ E F G
  have hL := L.continuous_uncurry_of_multilinear.comp_continuousOn (ha.prodMk hb)
  exact hL

lemma SpatialContDiffOn.postcompAt (hf : SpatialContDiffOn k f S) (g : F → G)
    (hg : ∀ t x, (t, x) ∈ S → ContDiffAt ℝ k g (f t x)) :
    SpatialContDiffOn k (fun t x => g (f t x)) S := by
  have : SpatialContDiffOn k (fun _ => g) (Set.univ (α := T) ×ˢ {y | ContDiffAt ℝ k g y}) :=
    cxOn_space fun _ _ h => h.2
  exact this.comp hf (fun _ hp => ⟨mem_univ _, hg _ _ hp⟩)

lemma SpatialContDiffOn.postcomp (hf : SpatialContDiffOn k f S) (g : F → G) (hg : ContDiff ℝ k g) :
    SpatialContDiffOn k (fun t x => g (f t x)) S :=
  hf.postcompAt g (fun _ _ _ => hg.contDiffAt)

lemma SpatialContDiffOn.clm_apply {g : T → E → F →L[ℝ] G}
    (hg : SpatialContDiffOn k g S) (hf : SpatialContDiffOn k f S) :
    SpatialContDiffOn k (fun t x => g t x (f t x)) S :=
  (hg.prodMk hf).postcomp (fun p => p.1 p.2) (by fun_prop)

lemma SpatialContDiffOn.neg (hf : SpatialContDiffOn k f S) :
    SpatialContDiffOn k (fun t x => -f t x) S :=
  hf.postcomp _ (by fun_prop)

lemma SpatialContDiffOn.smul {g : T → E → ℝ}
    (hg : SpatialContDiffOn k g S) (hf : SpatialContDiffOn k f S) :
    SpatialContDiffOn k (fun t x => g t x • f t x) S :=
  (hg.prodMk hf).postcomp (fun p => p.1 • p.2) (by fun_prop)

lemma SpatialContDiffOn.add (hf : SpatialContDiffOn k f S)
    {g : T → E → F} (hg : SpatialContDiffOn k g S) :
    SpatialContDiffOn k (fun t x => f t x + g t x) S :=
  (hf.prodMk hg).postcomp (fun p => p.1 + p.2) (by fun_prop)

lemma SpatialContDiffOn.sub (hf : SpatialContDiffOn k f S)
    {g : T → E → F} (hg : SpatialContDiffOn k g S) :
    SpatialContDiffOn k (fun t x => f t x - g t x) S :=
  (hf.prodMk hg).postcomp (fun p => p.1 - p.2) (by fun_prop)

lemma SpatialContDiffOn.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : T → E → A}
    (hf : SpatialContDiffOn k f S) (hg : SpatialContDiffOn k g S) :
    SpatialContDiffOn k (fun t x => f t x * g t x) S :=
  (hf.prodMk hg).postcomp (fun p => p.1 * p.2) (by fun_prop)

/-- From joint smoothness at each point. -/
lemma cxOn_of_contDiffAt {S : Set (G × E)} {f : G → E → F}
    (h : ∀ p ∈ S, ContDiffAt ℝ k (fun p => f p.1 p.2) p) :
    SpatialContDiffOn k f S := by
  have hid : SpatialContDiffOn k (fun t x => (t, x)) S :=
    (cxOn_param continuousOn_fst).prodMk cxOn_id
  exact hid.postcompAt _ (fun _ _ hp => h _ hp)

/-- From joint smoothness. -/
lemma cxOn_of_contDiff {S : Set (G × E)} {f : G → E → F}
    (h : ContDiff ℝ k (fun p : G × E => f p.1 p.2)) :
    SpatialContDiffOn k f S :=
  cxOn_of_contDiffAt (fun _ _ => h.contDiffAt)

/-! ## Spatial derivatives

We propagate both `SpatialContDiffOn` and joint `ContDiffOn` to iterated spatial derivatives,
in each case starting from preservation under one spatial derivative
and using the defining recursion for `iteratedFDeriv` via uncurrying. -/

lemma SpatialContDiffOn.iteratedFDeriv (hf : SpatialContDiffOn k f S) (i : ℕ) (h : l + i ≤ k) :
    SpatialContDiffOn l (fun t => iteratedFDeriv ℝ i (f t)) S := by
  induction i generalizing l with
  | zero =>
    exact (hf.of_le (show l ≤ k by simpa using h)).postcomp
      (continuousMultilinearCurryFin0 ℝ E F).symm (by fun_prop)
  | succ i ih =>
    have h' : l + 1 + i ≤ k := by rw [add_assoc, add_comm 1]; simpa using h
    exact ((ih h').fderiv le_rfl).postcomp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm (by fun_prop)

lemma contDiffOn_partial {f : G → E → F} {I : Set G} {U : Set E}
    (h : ContDiffOn ℝ k (Function.uncurry f) (I ×ˢ U))
    (hU : IsOpen U) (hl : l + 1 ≤ k) :
    ContDiffOn ℝ l (fun p => fderiv ℝ (f p.1) p.2) (I ×ˢ U) := by
  have h' : ContDiffOn ℝ k (Function.uncurry (fun p : G × E => f p.1)) ((I ×ˢ U) ×ˢ U) :=
    h.comp ((contDiff_fst.fst.prodMk contDiff_snd).contDiffOn)
      (fun _ hp => ⟨hp.1.1, hp.2⟩)
  have hh : ContDiffOn ℝ l (fun p => fderivWithin ℝ (f p.1) U p.2) (I ×ˢ U) :=
    fun p hp => (h' _ ⟨hp, hp.2⟩).fderivWithin
      contDiff_snd.contDiffWithinAt hU.uniqueDiffOn hl hp (fun _ hq => hq.2)
  exact hh.congr (fun _ hp => (fderivWithin_of_isOpen hU hp.2).symm)

lemma contDiffOn_iteratedPartial {f : G → E → F} {I : Set G} {U : Set E}
    (h : ContDiffOn ℝ k (Function.uncurry f) (I ×ˢ U))
    (hU : IsOpen U) (i : ℕ) (hl : l + i ≤ k) :
    ContDiffOn ℝ l (fun p => iteratedFDeriv ℝ i (f p.1) p.2) (I ×ˢ U) := by
  induction i generalizing l with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn
      (h.of_le (show l ≤ k by simpa using hl))
  | succ i ih =>
    have h' : l + 1 + i ≤ k := by rw [add_assoc, add_comm 1]; simpa using hl
    have hp := contDiffOn_partial (f := fun t => iteratedFDeriv ℝ i (f t))
      (I := I) (l := l) (ih h') hU le_rfl
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm
    have hout := L.contDiff.comp_contDiffOn hp
    exact hout

/-- From joint smoothness on a cylinder. No assumptions on the parameter domain. -/
lemma cxOn_of_contDiffOn {f : G → E → F} {I : Set G} {U : Set E}
    (h : ContDiffOn ℝ k (Function.uncurry f) (I ×ˢ U)) (hU : IsOpen U) :
    SpatialContDiffOn k f (I ×ˢ U) := by
  constructor
  · intro t x hx
    have : ContDiffOn ℝ k (f t) U :=
      h.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hy => ⟨hx.1, hy⟩)
    exact this.contDiffAt (hU.mem_nhds hx.2)
  · exact fun i hi => (contDiffOn_iteratedPartial (l := 0) h hU i (by simpa)).continuousOn

end JointSpatial

/-!
## Chain rule with continuous spatial derivatives

A chain rule for the map `t ↦ f t (g t)` when `f` has jointly continuous
spatial derivatives and an appropriate partial time derivative at one point.
No joint differentiability in time is required.
-/

namespace JointSpatial

open Set Filter Metric Asymptotics
open scoped Topology ContDiff FastNormed

variable {T A E F : Type*} [TopologicalSpace T]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : Set T} {S : Set E} {f : T → E → F}
  {J : Set A} {p : A → T} {g : A → E} {g' : A →L[ℝ] E} {a : A}

/-- Locally uniform strict differentiability in space. -/
theorem SpatialContDiffOn.strict (hf : SpatialContDiffOn 1 f (I ×ˢ S)) {t : T} (ht : t ∈ I)
    {x₀ : E} (hx₀ : S ∈ 𝓝 x₀)
    {B : Type*} {l : Filter B} {q : B → T} {x y : B → E}
    (hq : Tendsto q l (𝓝[I] t)) (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 x₀)) :
    (fun b => f (q b) (x b) - f (q b) (y b) - _root_.fderiv ℝ (f t) x₀ (x b - y b))
      =o[l] (fun b => x b - y b) := by
  rw [isLittleO_iff]
  intro ε hε
  have h := (hf.continuousOn_fderiv le_rfl (t, x₀) ⟨ht, mem_of_mem_nhds hx₀⟩).tendsto
    (closedBall_mem_nhds _ hε)
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr hx₀] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hx₀)
  filter_upwards [hq self_mem_nhdsWithin, hq hU, hx (ball_mem_nhds _ hr),
    hy (ball_mem_nhds _ hr)] with b hi hu hx hy
  refine (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hz => hf.diff le_rfl ⟨hi, (hb hz).2⟩) ?_ hy hx
  intro z hz
  rw [← dist_eq_norm]
  exact @hUV (q b, z) ⟨hu, (hb hz).1⟩

/-- Isolate the difference due to variation in space alone; strict differentiability
handles the fact that this is computed at a moving parameter. -/
lemma SpatialContDiffOn.hasFDeriv_delta (hf : SpatialContDiffOn 1 f (I ×ˢ S))
    (ha : p a ∈ I) (hx : S ∈ 𝓝 (g a))
    (hp : Tendsto p (𝓝[J] a) (𝓝[I] p a)) (hg : HasFDerivWithinAt g g' J a) :
    HasFDerivWithinAt (fun b => f (p b) (g b) - f (p b) (g a))
      ((_root_.fderiv ℝ (f (p a)) (g a)).comp g') J a := by
  let L := _root_.fderiv ℝ (f (p a)) (g a)
  have hd := L.hasFDerivAt.comp_hasFDerivWithinAt a hg
  apply HasFDerivWithinAt.of_isLittleO
  have h := (hf.strict ha hx hp hg.continuousWithinAt tendsto_const_nhds).trans_isBigO
    hg.isBigO_sub
  simpa [L, Function.comp_def] using h.add hd.isLittleO

theorem SpatialContDiffOn.hasFDeriv_comp_iff (hf : SpatialContDiffOn 1 f (I ×ˢ S))
    (ha : p a ∈ I) (hx : S ∈ 𝓝 (g a))
    (hp : Tendsto p (𝓝[J] a) (𝓝[I] p a)) (hg : HasFDerivWithinAt g g' J a)
    (f' : A →L[ℝ] F) :
    HasFDerivWithinAt (fun b => f (p b) (g b))
      (f' + (_root_.fderiv ℝ (f (p a)) (g a)).comp g') J a ↔
    HasFDerivWithinAt (fun b => f (p b) (g a)) f' J a := by
  have hd := hf.hasFDeriv_delta ha hx hp hg
  constructor <;> intro h
  · simpa using h.fun_sub hd
  · simpa using h.fun_add hd

theorem SpatialContDiffOn.hasDeriv_comp_iff {J : Set ℝ} {p : ℝ → T} {a : ℝ} {g : ℝ → E} {g' : E}
    (hf : SpatialContDiffOn 1 f (I ×ˢ S)) (ha : p a ∈ I) (hx : S ∈ 𝓝 (g a))
    (hp : Tendsto p (𝓝[J] a) (𝓝[I] p a)) (hg : HasDerivWithinAt g g' J a) (f' : F) :
    HasDerivWithinAt (fun b => f (p b) (g b))
      (f' + _root_.fderiv ℝ (f (p a)) (g a) g') J a ↔
    HasDerivWithinAt (fun b => f (p b) (g a)) f' J a := by
  simpa [hasFDerivWithinAt_iff_hasDerivWithinAt] using
    hf.hasFDeriv_comp_iff ha hx hp hg.hasFDerivWithinAt
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) f')

section Time

variable {I J : Set ℝ} {f : ℝ → E → F} {t : ℝ} {g : ℝ → E} {g' : E}

/-- Equivalence form of the chain rule: also read off a partial time derivative
from differentiability along one path. -/
theorem SpatialContDiffOn.chain_iff (hf : SpatialContDiffOn 1 f (I ×ˢ S))
    (ht : t ∈ I) (hx : S ∈ 𝓝 (g t))
    (hJ : I ∈ 𝓝[J] t) (hg : HasDerivWithinAt g g' J t) (f' : F) :
    HasDerivWithinAt (fun s => f s (g s)) (f' + _root_.fderiv ℝ (f t) (g t) g') J t ↔
    HasDerivWithinAt (fun s => f s (g t)) f' J t :=
  hf.hasDeriv_comp_iff (p := id) ht hx (tendsto_id'.mpr (nhdsWithin_le_of_mem hJ)) hg f'

theorem SpatialContDiffOn.chain (hf : SpatialContDiffOn 1 f (I ×ˢ S)) (ht : t ∈ I) (hx : S ∈ 𝓝 (g t))
    (hJ : I ∈ 𝓝[J] t) (hg : HasDerivWithinAt g g' J t)
    {f' : F} (hf' : HasDerivWithinAt (fun s => f s (g t)) f' J t) :
    HasDerivWithinAt (fun s => f s (g s)) (f' + _root_.fderiv ℝ (f t) (g t) g') J t :=
  (hf.chain_iff ht hx hJ hg f').mpr hf'

end Time

/-! ## Joint differentiability via separate derivatives -/

lemma contDiffOn_succ_of_hasFDeriv {f : A → F} {f' : A → A →L[ℝ] F} {n : ℕ}
    (hf : ∀ a ∈ J, HasFDerivWithinAt f (f' a) J a) (hf' : ContDiffOn ℝ n f' J) :
    ContDiffOn ℝ (n + 1) f J := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
  exact fun x hx => ⟨J, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
    by simp, f', hf, hf'⟩

theorem SpatialContDiffOn.hasFDeriv_uncurry {f : A → E → F}
    (hf : SpatialContDiffOn 1 f (J ×ˢ S)) (ha : a ∈ J) {x : E} (hx : S ∈ 𝓝 x)
    {f' : A →L[ℝ] F} (hf' : HasFDerivWithinAt (fun t => f t x) f' J a) :
    HasFDerivWithinAt (Function.uncurry f)
      (f'.coprod (_root_.fderiv ℝ (f a) x)) (J ×ˢ S) (a, x) := by
  have hm : MapsTo Prod.fst (J ×ˢ S) J := fun _ hp => hp.1
  have hh := hf'.comp (f := Prod.fst) (a, x) hasFDerivWithinAt_fst hm
  exact (hf.hasFDeriv_comp_iff (p := Prod.fst) (g := Prod.snd) (a := (a, x)) ha hx
    (continuousWithinAt_fst.tendsto_nhdsWithin hm)
    hasFDerivWithinAt_snd _).mpr hh

theorem SpatialContDiffOn.contDiffOn_uncurry {f : A → E → F} (hf : SpatialContDiffOn 1 f (J ×ˢ S))
    (hS : IsOpen S) {n : ℕ} {f' : A → E → A →L[ℝ] F}
    (hd : ∀ ⦃t x⦄, (t, x) ∈ J ×ˢ S →
      HasFDerivWithinAt (fun t => f t x) (f' t x) J t)
    (ht : ContDiffOn ℝ n (Function.uncurry f') (J ×ˢ S))
    (hx : ContDiffOn ℝ n (fun p => _root_.fderiv ℝ (f p.1) p.2) (J ×ˢ S)) :
    ContDiffOn ℝ (n + 1) (Function.uncurry f) (J ×ˢ S) :=
  have sum :=
    (ht.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ A E))).add
      (hx.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ A E)))
  contDiffOn_succ_of_hasFDeriv
    (fun _ hp => hf.hasFDeriv_uncurry hp.1 (hS.mem_nhds hp.2) (hd hp)) sum

end JointSpatial

end

end OAI.Analysis.Calculus
