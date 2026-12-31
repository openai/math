module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Enlargement and inversion on patches

API for working with `EquivApprox` as well as for proving it.
In particular `Patches.eventually_cthickening` for extending patches slightly,
`PatchEmb.exists_inverse` and `cConvOn_patch_inverse` (inverse convergence when
maps have global left inverses).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter Function Metric
open scoped ContDiff

variable {E F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Inverses near compact sets -/

/-- Regular as in the inverse function theorem (use at positive k). -/
def RegularAt (k : ℕ∞ω) (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ k f x ∧ (fderiv ℝ f x).IsInvertible

section
variable [CompleteSpace E] {k : ℕ∞ω} {f : E → F} {x : E} {K : Set E}

omit [CompleteSpace E] in
private theorem RegularAt.exists_equiv (h : RegularAt k f x) (hk : k ≠ 0) :
    ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : Lin E F) x := by
  obtain ⟨e, he⟩ := h.2
  exact ⟨e, by rw [he]; exact (h.1.differentiableAt hk).hasFDerivAt⟩

theorem RegularAt.map_nhds (h : RegularAt k f x) (hk : k ≠ 0) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he⟩ := h.exists_equiv hk
  exact (h.1.hasStrictFDerivAt' he hk).map_nhds_eq_of_equiv

theorem RegularAt.injOn (h : RegularAt k f x) (hk : k ≠ 0) :
    ∃ s ∈ 𝓝 x, InjOn f s := by
  obtain ⟨e, he⟩ := h.exists_equiv hk
  let g := h.1.toOpenPartialHomeomorph f he hk
  exact ⟨_, g.open_source.mem_nhds (h.1.mem_toOpenPartialHomeomorph_source he hk), g.injOn⟩

theorem RegularAt.contDiffAt_leftInv (h : RegularAt k f x) (hk : k ≠ 0) {g : F → E}
    (hg : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    ContDiffAt ℝ k g (f x) := by
  obtain ⟨e, he⟩ := h.exists_equiv hk
  exact (h.1.to_localInverse he hk).congr_of_eventuallyEq
    ((h.1.hasStrictFDerivAt' he hk).localInverse_unique hg)

theorem eventually_image (hk : k ≠ 0) (h : ∀ x ∈ K, RegularAt k f x) {P : F → Prop} :
    (∀ᶠ y in 𝓝ˢ (f '' K), P y) ↔ ∀ᶠ x in 𝓝ˢ K, P (f x) := by
  rw [eventually_nhdsSet_iff_forall, eventually_nhdsSet_iff_forall, forall_mem_image]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [← (h x hx).map_nhds hk, eventually_map]

theorem exists_injOn (hK : IsCompact K) (hi : InjOn f K)
    (hk : k ≠ 0) (hf : ∀ x ∈ K, RegularAt k f x) :
    ∃ U ∈ 𝓝ˢ K, InjOn f U :=
  hi.exists_mem_nhdsSet hK (fun _ hx => (hf _ hx).1.continuousAt) (fun _ hx => (hf _ hx).injOn hk)

theorem exists_inverse (hK : IsCompact K) (hi : InjOn f K)
    (hk : k ≠ 0) (hf : ∀ᶠ x in 𝓝ˢ K, RegularAt k f x) :
    ∃ g : F → E, (∀ᶠ x in 𝓝ˢ K, g (f x) = x) ∧
      (∀ᶠ y in 𝓝ˢ (f '' K), f (g y) = y) ∧ ∀ᶠ y in 𝓝ˢ (f '' K), ContDiffAt ℝ k g y := by
  have h x (hx : x ∈ K) : RegularAt k f x :=
    (hf.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  obtain ⟨U, hU, hi⟩ := exists_injOn hK hi hk h
  have hl : ∀ᶠ x in 𝓝ˢ K, invFunOn f U (f x) = x :=
    (eventually_mem_set.mpr hU).mono fun _ hx => hi.leftInvOn_invFunOn hx
  exact ⟨_, hl, (eventually_image hk h).mpr (hl.mono fun _ he => congrArg f he),
    (eventually_image hk h).mpr ((hf.and hl.eventually_nhdsSet).mono
      fun _ ⟨hr, he⟩ => hr.contDiffAt_leftInv hk he)⟩

end

/-! ### Basics -/

variable {Ω : Bil E}

section
variable {K : Set E} {f : E → E}

theorem tendsto_from_nhdsSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {g : X → Y}
    (hm : MapsTo g s t) (hc : ∀ x ∈ s, ContinuousAt g x) : Tendsto g (𝓝ˢ s) (𝓝ˢ t) :=
  fun _ h => mem_nhdsSet_iff_forall.mpr fun _ hx => hc _ hx (nhds_le_nhdsSet (hm hx) h)

theorem patchEmb_id (Ω : Bil E) (hc : IsCompact K) (hv : Convex ℝ K) :
    PatchEmb Ω K id where
  compact := hc
  convex := hv
  smooth := Eventually.of_forall fun _ => contDiffAt_id
  injOn := injOn_id K
  preserves := Eventually.of_forall fun _ => by rw [fderiv_id]; exact preserves_id _

namespace PatchEmb

variable (h : PatchEmb Ω K f) {x : E}
include h

theorem contDiffAt (hx : x ∈ K) : ContDiffAt ℝ ∞ f x :=
  (h.smooth.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

theorem continuousAt (hx : x ∈ K) : ContinuousAt f x :=
  (h.contDiffAt hx).continuousAt

theorem continuousOn : ContinuousOn f K :=
  fun _ hx => (h.continuousAt hx).continuousWithinAt

theorem compact_image : IsCompact (f '' K) :=
  h.compact.image_of_continuousOn h.continuousOn

theorem preserves_at (hx : x ∈ K) : Preserves Ω Ω (fderiv ℝ f x) :=
  (h.preserves.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

theorem mono {L : Set E} (hL : L ⊆ K) (hc : IsCompact L) (hv : Convex ℝ L) :
    PatchEmb Ω L f where
  compact := hc
  convex := hv
  smooth := h.smooth.filter_mono (nhdsSet_mono hL)
  injOn := h.injOn.mono hL
  preserves := h.preserves.filter_mono (nhdsSet_mono hL)

theorem tendsto : Tendsto f (𝓝ˢ K) (𝓝ˢ (f '' K)) :=
  tendsto_from_nhdsSet (mapsTo_image _ _) (fun _ hx => h.continuousAt hx)

theorem post {g : E → E}
    (hg : ∀ᶠ y in 𝓝ˢ (f '' K), ContDiffAt ℝ ∞ g y)
    (hi : InjOn g (f '' K))
    (hp : ∀ᶠ y in 𝓝ˢ (f '' K), Preserves Ω Ω (fderiv ℝ g y)) :
    PatchEmb Ω K (g ∘ f) where
  compact := h.compact
  convex := h.convex
  smooth := ((h.tendsto.eventually hg).and h.smooth).mono fun x ⟨hg, hf⟩ => hg.comp x hf
  injOn := hi.comp h.injOn (mapsTo_image _ _)
  preserves := by
    filter_upwards [h.smooth, h.preserves, h.tendsto.eventually hg, h.tendsto.eventually hp]
      with x hf hfp hg hgp
    rw [fderiv_comp x (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
    exact hgp.comp hfp

variable [FiniteDimensional ℝ E]

theorem regularAt (hs : IsSymp Ω) (hx : x ∈ K) : RegularAt ∞ f x :=
  ⟨h.contDiffAt hx, (h.preserves_at hx).isInvertible hs⟩

theorem regular (hs : IsSymp Ω) : ∀ᶠ x in 𝓝ˢ K, RegularAt ∞ f x :=
  (h.smooth.and h.preserves).mono fun _ ⟨hf, hp⟩ => ⟨hf, hp.isInvertible hs⟩

/-- Local inverse on a neighborhood of a patch image. -/
theorem exists_inverse (hs : IsSymp Ω) :
    ∃ g : E → E, (∀ᶠ x in 𝓝ˢ K, g (f x) = x) ∧
      (∀ᶠ y in 𝓝ˢ (f '' K), f (g y) = y) ∧ (∀ᶠ y in 𝓝ˢ (f '' K), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ y in 𝓝ˢ (f '' K), Preserves Ω Ω (fderiv ℝ g y)) := by
  obtain ⟨g, hl, hr, hg⟩ := Symp.exists_inverse h.compact h.injOn (by simp) (h.regular hs)
  refine ⟨_, hl, hr, hg,
    (eventually_image (by simp) (fun _ hx => h.regularAt hs hx)).mpr ?_⟩
  filter_upwards [hl.eventually_nhdsSet, h.smooth, h.tendsto.eventually hg, h.preserves]
    with x he hf hg hp
  have e := (show g ∘ f =ᶠ[𝓝 x] id from he).fderiv_eq (𝕜 := ℝ)
  apply hp.of_comp_right (hp.isInvertible hs).surjective
  rw [← fderiv_comp x (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)), e, fderiv_id]
  exact preserves_id _

end PatchEmb
end

section
variable {K L : ι → Set E} {f : ι → E → E}

theorem Patches.mono (h : Patches Ω K f) (hL : ∀ i, L i ⊆ K i)
    (hc : ∀ i, IsCompact (L i)) (hv : ∀ i, Convex ℝ (L i)) :
    Patches Ω L f where
  patch i := (h.patch i).mono (hL i) (hc i) (hv i)
  disjoint _ _ hij := (h.disjoint hij).mono (image_mono (hL _)) (image_mono (hL _))

end

/-! ### Enlargements -/

section
variable {X : Type*} [PseudoMetricSpace X] {K U : Set X}

theorem eventually_cthickening_subset (hc : IsCompact K) (h : U ∈ 𝓝ˢ K) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), cthickening δ K ⊆ U := by
  obtain ⟨r, hr, hr'⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp h
  exact (eventually_lt_nhds hr).mono fun _ hδ => (cthickening_mono hδ.le _).trans hr'

theorem eventually_nhdsSet_cthickening (hc : IsCompact K) {P : X → Prop}
    (h : ∀ᶠ x in 𝓝ˢ K, P x) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝ˢ (cthickening δ K), P x :=
  (eventually_cthickening_subset hc h.eventually_nhdsSet).mono fun _ h =>
    eventually_nhdsSet_iff_forall.mpr (fun _ hx => h hx)

end

section
variable {K L : Set E} {f g : E → E}

theorem PatchEmb.eventually_cthickening [FiniteDimensional ℝ E] (h : PatchEmb Ω K f)
    (hs : IsSymp Ω) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), PatchEmb Ω (cthickening δ K) f := by
  obtain ⟨U, hU, hi⟩ :=
    exists_injOn h.compact h.injOn (by simp) (fun _ hx => h.regularAt hs hx)
  filter_upwards [eventually_nhdsSet_cthickening h.compact h.smooth,
    eventually_nhdsSet_cthickening h.compact h.preserves,
    eventually_cthickening_subset h.compact hU] with δ hf hp hu
  exact ⟨h.compact.cthickening, h.convex.cthickening δ, hf, hi.mono hu, hp⟩

theorem PatchEmb.eventually_disjoint (hf : PatchEmb Ω K f) (hg : PatchEmb Ω L g)
    (hd : Disjoint (f '' K) (g '' L)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Disjoint (f '' cthickening δ K) (g '' cthickening δ L) := by
  obtain ⟨ε, hε, h⟩ :=
    hd.exists_cthickenings hf.compact_image hg.compact_image.isClosed
  filter_upwards [
    eventually_cthickening_subset hf.compact (tendsto_def.mp hf.tendsto _ (cthickening_mem_nhdsSet _ hε)),
    eventually_cthickening_subset hg.compact (tendsto_def.mp hg.tendsto _ (cthickening_mem_nhdsSet _ hε))]
    with δ h1 h2
  exact h.mono (image_subset_iff.mpr h1) (image_subset_iff.mpr h2)

end

section
variable {K : ι → Set E} {f : ι → E → E} {σ : Lin E E} {ρ : ι → ι}

theorem Patches.eventually_cthickening [Finite ι] [FiniteDimensional ℝ E]
    (h : Patches Ω K f) (hs : IsSymp Ω) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Patches Ω (fun i => cthickening δ (K i)) f := by
  filter_upwards [
    eventually_all.mpr (fun i => (h.patch i).eventually_cthickening hs),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      eventually_all.mpr (fun hij => (h.patch i).eventually_disjoint (h.patch j)
        (h.disjoint hij))))] with δ hp hd
  exact ⟨hp, fun i j hij => hd i j hij⟩

/-- Equivariant thickening, also for non-isometric involutions. -/
def symThickening (σ : Lin E E) (ρ : ι → ι) (δ : ℝ) (K : ι → Set E) (i : ι) : Set E :=
  cthickening δ (K i) ∩ σ ⁻¹' cthickening δ (K (ρ i))

theorem symThickening_mem_nhdsSet (hm : ∀ i, MapsTo σ (K i) (K (ρ i)))
    {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    symThickening σ ρ δ K i ∈ 𝓝ˢ (K i) :=
  inter_mem (cthickening_mem_nhdsSet _ hδ)
    (tendsto_def.mp (σ.continuous.tendsto_nhdsSet (hm i)) _ (cthickening_mem_nhdsSet _ hδ))

theorem PatchesSym.eventually_symThickening [Finite ι] (h : PatchesSym σ ρ K f)
    (hi : Involutive σ) (hρ : Involutive ρ) (hc : ∀ i, IsCompact (K i)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), PatchesSym σ ρ (symThickening σ ρ δ K) f :=
  (eventually_all.mpr (fun i => eventually_nhdsSet_cthickening (hc i)
    (h.equivariant i))).mono fun δ he => {
      mapsTo i x hx := by
        refine ⟨hx.2, ?_⟩
        rw [mem_preimage, hi, hρ]
        exact hx.1
      equivariant i := (he i).filter_mono (nhdsSet_mono inter_subset_left) }

theorem Patches.eventually_symThickening [Finite ι] [FiniteDimensional ℝ E]
    (h : Patches Ω K f) (hs : IsSymp Ω) (σ : Lin E E) (ρ : ι → ι) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Patches Ω (symThickening σ ρ δ K) f := by
  refine (h.eventually_cthickening hs).mono fun δ hp => hp.mono (fun _ => inter_subset_left) ?_ ?_
  · exact fun i => (hp.patch i).compact.inter_right
      ((hp.patch (ρ i)).compact.isClosed.preimage σ.continuous)
  · intro i
    have hc := (hp.patch (ρ i)).convex.linear_preimage σ.toLinearMap
    exact (hp.patch i).convex.inter hc

end

/-! ### Inverse convergence -/

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {k : ℕ∞ω} {l : Filter ι} {x : E} {f g : ι → E → F} {p : E → F}

/-- Two sequences converging to the same local diffeomorphism are locally related
by a change of variables close to identity. -/
theorem exists_cConv_change (hf : CConv k l x f p) (hg : CConv k l x g p)
    (hk : 1 ≤ k) (hd : (fderiv ℝ p x).IsInvertible) :
    ∃ q, CConv k l x q id ∧ ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (q z.1 z.2) = g z.1 z.2 := by
  have h : CConv k l (x, x) (fun i z => f i z.2 - g i z.1) (fun z => p z.2 - p z.1) :=
    (cConv_id.snd.post hf).sub (cConv_id.fst.post hg)
  have hd' : (fderiv ℝ (fun y => p y - p x) x).IsInvertible := by
    simpa only [fderiv_sub_const] using hd
  have hs := h.implicit_graph (q := id) hk continuousAt_id
    (Eventually.of_forall fun _ => sub_self _) hd'
  exact ⟨_, hs.conv, hs.solves.mono fun _ => sub_eq_zero.mp⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Replace moving coordinates in a convergence hypothesis. No separate convergence
of the outer maps is needed. -/
theorem cConv_change {W : ι → F → G} {r : E → G}
    (hf : CConv k l x f p) (hg : CConv k l x g p)
    (hk : 1 ≤ k) (hd : (fderiv ℝ p x).IsInvertible)
    (hw : CConv k l x (fun i => W i ∘ f i) r) :
    CConv k l x (fun i => W i ∘ g i) r := by
  obtain ⟨q, hq, he⟩ := exists_cConv_change hf hg hk hd
  exact (hq.post hw).congr (he.mono fun _ he => congrArg _ he.symm) EventuallyEq.rfl

end

section
variable {K : Set E} {f g : E → E} {l : Filter ι} {V W : ι → E → E}

theorem PatchEmb.cConvOn (hf : PatchEmb Ω K f) :
    CConvOn ∞ l K (fun _ => f) f :=
  fun _ hx => cConv_fixed (hf.smooth.filter_mono (nhds_le_nhdsSet hx))

variable [FiniteDimensional ℝ E]

/-- Inverse approximation for patches, when the approximating maps
have global left inverses. -/
theorem cConvOn_patch_inverse (hs : IsSymp Ω)
    (hf : PatchEmb Ω K f) (hg : PatchEmb Ω K g)
    (hw : CConvOn ∞ l K (fun i => W i ∘ f) g)
    (hi : ∀ i, LeftInverse (V i) (W i)) :
    CConvOn ∞ l K (fun i => V i ∘ g) f := by
  intro x hx
  refine cConv_change (hw x hx) (hg.cConvOn x hx) (by decide) (hg.regularAt hs hx).2
    ((hf.cConvOn x hx).congr (Eventually.of_forall fun _ => hi _ _) EventuallyEq.rfl)

end

end OAI.MathematicalPhysics.NewtonianGravity.Symp
