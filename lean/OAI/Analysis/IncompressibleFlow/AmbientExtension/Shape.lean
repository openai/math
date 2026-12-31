module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.Calculus.Gevrey.Calculus
public import OAI.Analysis.Calculus.Gevrey.Definition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.Calculus.InverseFunction.CompactPerturbation
import OAI.Analysis.VectorCalculus.Adjugate
import Mathlib.Analysis.Normed.Module.Connected
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey

/-!
# Ambient deformation of germs

First extend isotopies, without preserving volume (`bridges_path`).
Then `Shrinks`: domains where one can test deformability and connectedness
of the complement on a smaller set — even just a point for a convex compactum.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.InverseFunction
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Function Filter
open scoped Topology

namespace AmbientExtension.Ambient

open scoped FastVector

/-- An orientation-preserving Gevrey embedding near `K` (when `K` is compact)
with values in the workspace `U`. -/
structure Regular (K U : Set R3) (f : R3 → R3) : Prop where
  gev : GevreyOn f K
  det : ∀ x ∈ K, 0 < (fderiv ℝ f x).det
  inj : InjOn f K
  maps : MapsTo f K U

/-- Isotopy of embeddings near `K` within the workspace `U`. -/
inductive Deform (K U : Set R3) : (R3 → R3) → (R3 → R3) → Prop
  | near {f g} (h : f =ᶠ[𝓝ˢ K] g) : Deform K U f g
  | path (H : ℝ → R3 → R3) (h : GevreyOn (Function.uncurry H) (Icc 0 1 ×ˢ K))
      (hr : ∀ t ∈ Icc 0 1, Regular K U (H t)) : Deform K U (H 0) (H 1)
  | symm {f g} : Deform K U f g → Deform K U g f
  | trans {f g h} : Deform K U f g → Deform K U g h → Deform K U f h

/-- A realization of the embedding by a volume motion compactly supported in `U`. -/
def Realizable (K U : Set R3) (f : R3 → R3) : Prop :=
  ∃ M : Motion, M.IsMove ∧ M.IsGevrey ∧
    (∃ S, IsCompact S ∧ S ⊆ U ∧ M.SupportedIn S) ∧ M 1 =ᶠ[𝓝ˢ K] f

/-! ## Gevrey embeddings and diffeomorphisms -/

theorem _root_.OAI.Analysis.IncompressibleFlow.AmbientExtension.GevreyAt.det
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → R3 →L[ℝ] R3} {x} (hf : GevreyAt f x) : GevreyAt (fun y => (f y).det) x :=
  hf.post (contDiffAt_gevreyAt contDiff_det.contDiffAt)

section

variable {f g : R3 → R3} {K U : Set R3}

/-- Spatial Jacobian determinant. -/
def detD (f : R3 → R3) (x : R3) : ℝ :=
  (fderiv ℝ f x).det

@[simp] theorem detD_id (x : R3) : detD id x = 1 := by
  rw [detD, fderiv_id]
  exact LinearMap.det_id

theorem detD_congr {x} (h : f =ᶠ[𝓝 x] g) : detD f x = detD g x := by
  rw [detD, detD, h.fderiv_eq]

theorem detD_comp {x} (hg : GevreyAt g (f x)) (hf : GevreyAt f x) :
    detD (g ∘ f) x = detD g (f x) * detD f x := by
  rw [detD, fderiv_comp _ hg.differentiableAt hf.differentiableAt]
  exact LinearMap.det_comp (fderiv ℝ g (f x)).toLinearMap (fderiv ℝ f x).toLinearMap

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem gevreyAt_detD {F : P → R3 → R3} {q : P × R3}
    (h : GevreyAt (uncurry F) q) :
    GevreyAt (fun z : P × R3 => detD (F z.1) z.2) q := by
  refine GevreyAt.det (GevreyAt.fderiv (f := fun z : P × R3 => F z.1) ?_ gevreyAt_snd)
  exact ((gevreyAt_fst (p := (q, q.2))).fst.prodMk gevreyAt_snd).post h

structure IsDiff (f : R3 → R3) : Prop where
  gev : LocallyGevrey f
  pos : ∀ x, 0 < detD f x
  bij : Bijective f

namespace IsDiff

theorem refl : IsDiff id :=
  ⟨fun _ => gevreyAt_id, fun _ => by simp, bijective_id⟩

theorem comp (hg : IsDiff g) (hf : IsDiff f) : IsDiff (g ∘ f) where
  gev := hg.gev.comp hf.gev
  pos x := by
    rw [detD_comp (hg.gev _) (hf.gev _)]
    exact mul_pos (hg.pos _) (hf.pos _)
  bij := hg.bij.comp hf.bij

theorem inv_det (hf : IsDiff f) (x : R3) : (fderiv ℝ f x).IsInvertible :=
  invertible_det (hf.pos x).ne'

theorem left (hf : IsDiff f) : LeftInverse (invFun f) f :=
  leftInverse_invFun hf.bij.injective

theorem right (hf : IsDiff f) : RightInverse (invFun f) f :=
  rightInverse_invFun hf.bij.surjective

theorem inv (hf : IsDiff f) : IsDiff (invFun f) := by
  have hg : LocallyGevrey (invFun f) := by
    rintro y
    obtain ⟨x, rfl⟩ := hf.bij.surjective y
    exact (hf.gev x).inverse (hf.inv_det x) (.of_forall hf.left)
  refine ⟨hg, fun y => ?_, hf.right.injective, hf.left.surjective⟩
  have he := detD_comp (hf.gev _) (hg y)
  rw [show f ∘ invFun f = id from funext hf.right, detD_id] at he
  exact pos_of_mul_pos_right (he ▸ one_pos) (hf.pos _).le

/-- A compactly supported perturbation only needs a local determinant check. -/
theorem of_support (hg : LocallyGevrey f) (hp : ∀ x, 0 < detD f x)
    (hK : IsCompact K) (hs : EqOn f id Kᶜ) : IsDiff f := by
  refine ⟨hg, hp, bijective_compact_local hg.contDiff (by simp) ?_ hK (fun _ hx => hs hx)⟩
  exact fun x => invertible_det (hp x).ne'

end IsDiff

/-- Globally defined family of compactly supported ambient diffeomorphisms. -/
structure Family (U : Set R3) (D : P → R3 → R3) : Prop where
  joint : LocallyGevrey (uncurry D)
  diff : ∀ p, IsDiff (D p)
  supp : ∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ p, EqOn (D p) id Sᶜ

namespace Family

variable {D E : P → R3 → R3}

theorem mk' (hg : LocallyGevrey (uncurry D)) (hd : ∀ p x, 0 < detD (D p) x)
    (hK : IsCompact K) (hKU : K ⊆ U) (hs : ∀ p, EqOn (D p) id Kᶜ) :
    Family U D := by
  refine ⟨hg, fun p => IsDiff.of_support ?_ (hd p) hK (hs p), K, hK, hKU, hs⟩
  exact fun x => ((gevreyAt_const (c := p)).prodMk gevreyAt_id).post (hg (p, x))

theorem refl : Family U (fun _ : P => id) :=
  ⟨fun _ => gevreyAt_snd, fun _ => .refl, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

theorem pull (h : Family U D) {φ : Q → P} (hg : LocallyGevrey φ) :
    Family U (D ∘ φ) := by
  obtain ⟨S, hS, hSU, hs⟩ := h.supp
  exact ⟨fun (q, x) =>
      (((gevreyAt_fst (p := (q, x))).post (hg q)).prodMk gevreyAt_snd).post (h.joint _),
    fun q => h.diff (φ q), S, hS, hSU, fun q => hs (φ q)⟩

theorem comp (h : Family U E) (g : Family U D) :
    Family U (fun p => E p ∘ D p) where
  joint q := (gevreyAt_fst.prodMk (g.joint q)).post (h.joint _)
  diff p := (h.diff p).comp (g.diff p)
  supp := by
    obtain ⟨S, hS, hSU, hS'⟩ := g.supp
    obtain ⟨T, hT, hTU, hT'⟩ := h.supp
    refine ⟨_, hS.union hT, union_subset hSU hTU, fun p x hx => ?_⟩
    rw [Function.comp_apply, hS' p (show x ∉ S from fun h => hx (.inl h))]
    exact hT' p (show x ∉ T from fun h => hx (.inr h))

theorem inv [CompleteSpace P] (h : Family U D) :
    Family U (fun p => invFun (D p)) where
  joint := h.joint.inverseParam (fun p => (h.diff p).bij.surjective)
    (fun p => (h.diff p).inv_det) (fun p => (h.diff p).left)
  diff p := (h.diff p).inv
  supp := by
    obtain ⟨S, hS, hSU, hs⟩ := h.supp
    refine ⟨S, hS, hSU, fun p x hx => ?_⟩
    exact (h.diff p).bij.injective (((h.diff p).right x).trans (hs p hx).symm)

end Family

namespace Regular

theorem mono {K' U' : Set R3} (h : Regular K U f) (hK : K' ⊆ K) (hU : U ⊆ U') :
    Regular K' U' f :=
  ⟨h.gev.mono hK, fun _ hx => h.det _ (hK hx), h.inj.mono hK, h.maps.mono hK hU⟩

theorem comp {V} (hg : Regular U V g) (hf : Regular K U f) :
    Regular K V (g ∘ f) where
  gev := hg.gev.comp hf.gev hf.maps
  det x hx := by
    change 0 < detD _ _
    rw [detD_comp (hg.gev _ (hf.maps hx)) (hf.gev x hx)]
    exact mul_pos (hg.det _ (hf.maps hx)) (hf.det x hx)
  inj := hg.inj.comp hf.inj hf.maps
  maps := hg.maps.comp hf.maps

theorem inv_det (h : Regular K U f) {x} (hx : x ∈ K) :
    (fderiv ℝ f x).IsInvertible :=
  invertible_det (h.det x hx).ne'

theorem collar (h : Regular K U f) (hK : IsCompact K) (hU : IsOpen U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ Regular V U f := by
  obtain ⟨s, hs, hKs, hi⟩ := h.gev.exists_injOn hK (fun _ hx => h.inv_det hx) h.inj
  let t := {x | GevreyAt f x ∧ 0 < detD f x ∧ f x ∈ U}
  have ht : K ⊆ interior t := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have hg := h.gev x hx
    filter_upwards [hg.eventually,
      (GevreyAt.det hg.fderiv_right).continuousAt.eventually (lt_mem_nhds (h.det x hx)),
      hg.continuousAt.eventually (hU.mem_nhds (h.maps hx))]
      with y hy hy' hy'' using ⟨hy, hy', hy''⟩
  have hsub : s ∩ interior t ⊆ t := inter_subset_right.trans interior_subset
  exact ⟨_, hs.inter isOpen_interior, subset_inter hKs ht,
    fun _ hx => (hsub hx).1, fun _ hx => (hsub hx).2.1, hi.mono inter_subset_left,
    fun _ hx => (hsub hx).2.2⟩

theorem image_mem (h : Regular K U f) {x} (hx : x ∈ K)
    {s} (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  rw [← (h.gev x hx).map_nhds (h.inv_det hx)]
  exact image_mem_map hs

theorem isOpen_image (h : Regular K U f) (hK : IsOpen K) :
    IsOpen (f '' K) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact h.image_mem hx (hK.mem_nhds hx)

theorem inv_gev (h : Regular K U f) (hK : IsOpen K) :
    GevreyOn (invFunOn f K) (f '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (h.gev _ hx).inverse (h.inv_det hx)
    ((hK.eventually_mem hx).mono fun _ hy => h.inj.leftInvOn_invFunOn hy)

end Regular

section Topology

variable {X : Type} [TopologicalSpace X]

theorem const_pred {s : Set X} (hs : IsPreconnected s) {P : X → Prop}
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → (P x ↔ P y))
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hp : P x) : P y := by
  have := isPreconnected_iff_preconnectedSpace.mp hs
  have hc : IsLocallyConstant (fun x : s => P x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact (continuous_subtype_val.continuousAt.eventually (h x x.property)).mono
      fun y h => propext (h y.property).symm
  exact (hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩).mp hp

theorem const_rel {s : Set X} (hs : IsPreconnected s) {R : X → X → Prop}
    (e : Equivalence R) (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → R x y)
    {x y} (hx : x ∈ s) (hy : y ∈ s) : R x y :=
  const_pred hs (fun z hz => (h z hz).mono fun _ hr hw =>
    ⟨(e.trans · (hr hw)), (e.trans · (e.symm (hr hw)))⟩) hx hy (e.refl x)

end Topology

end

/-!
## Ordinary (non-volume) extension of an isotopy

We avoid a flow: near a given embedding a variable-time change with cutoff is
a small perturbation of identity on a compact set, hence has positive Jacobian
and extends the isotopy locally in time. The same argument works for families.
If all transitions preserve a prescribed equivalence relation (such as equality
of one coordinate), we can preserve that constraint globally.
-/

section

variable {K U : Set R3}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Tame the parameter in an arbitrary neighborhood without changing near the base. -/
private theorem clamp (p : P) {A : Set P} (hA : A ∈ 𝓝 p) :
    ∃ φ : P → P, LocallyGevrey φ ∧ φ =ᶠ[𝓝 p] id ∧
      (∀ q, φ q ∈ A) ∧ (∀ q, ∃ t ∈ Icc (0 : ℝ) 1, φ q = p + t • (q - p)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨f, hg, -, hs, hb, he⟩ := exists_gev_cutoff isCompact_singleton Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self (x := p) hr))
  refine ⟨fun q => p + f q • (q - p), fun q => ?_, ?_, fun q => hsub ?_, fun q => ⟨_, hb q, rfl⟩⟩
  · exact gevreyAt_const.add ((hg q).smul (gevreyAt_id.sub gevreyAt_const))
  · rw [nhdsSet_singleton] at he
    filter_upwards [he] with q hq
    simp [hq]
  · by_cases h : f q = 0
    · simpa [h] using Metric.mem_ball_self (x := p) hr
    have hq : ‖q - p‖ < r := by
      rw [← dist_eq_norm]
      exact hs (subset_closure h)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hb q).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb q).2).trans_lt hq

private theorem local_family {D : P → R3 → R3} {p : P} {S : Set R3}
    (hg : ∀ x, GevreyAt (uncurry D) (p, x))
    (hS : IsCompact S) (hSU : S ⊆ U) (hs : ∀ q, EqOn (D q) id Sᶜ)
    (he : D p = id) :
    ∃ φ, Family U (D ∘ φ) ∧ φ =ᶠ[𝓝 p] id ∧
      ∀ q, ∃ t ∈ Icc (0 : ℝ) 1, φ q = p + t • (q - p) := by
  let R q x := GevreyAt (uncurry D) (q, x) ∧ 0 < detD (D q) x
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ S, R q x := by
    refine hS.eventually_forall_of_forall_eventually fun x _ => ?_
    have hd := (gevreyAt_detD (hg x)).continuousAt
    have hd₀ : 0 < detD (D p) x := by rw [he, detD_id]; exact one_pos
    exact (hg x).eventually.and (hd.eventually (lt_mem_nhds hd₀))
  obtain ⟨φ, hφ, hid, hm, hseg⟩ := clamp p h
  have hr (q x) : R (φ q) x := by
    by_cases hx : x ∈ S
    · exact hm q x hx
    have hn := hS.isClosed.isOpen_compl.mem_nhds hx
    refine ⟨gevreyAt_snd.congr ?_, ?_⟩
    · filter_upwards [continuousAt_snd.preimage_mem_nhds hn] with z hz using hs z.1 hz
    · rw [detD_congr ((hs _).eventuallyEq_of_mem hn), detD_id]
      exact one_pos
  refine ⟨φ, Family.mk' ?_ (fun q x => (hr q x).2) hS hSU (fun q => hs _), hid, hseg⟩
  rintro ⟨q, x⟩
  exact ((((gevreyAt_fst (p := (q, x))).post (hφ q)).prodMk gevreyAt_snd).post (hr q x).1)

theorem extend_near {p : P} {H : P → R3 → R3}
    (hK : IsCompact K) (hU : IsOpen U)
    (hg : ∀ x ∈ K, GevreyAt (uncurry H) (p, x))
    (hr : Regular K U (H p))
    {W : Set R3} (hW : W ∈ 𝓝ˢ K) :
    ∃ D : P → R3 → R3, Family U D ∧ D p = id ∧
      (∃ T ∈ 𝓝ˢ K, ∀ᶠ q in 𝓝 p, EqOn (D q ∘ H p) (H q) T) ∧
      ∀ q y, D q y = y ∨
        ∃ x ∈ W, y = H p x ∧ ∃ t ∈ Icc (0 : ℝ) 1, D q y = H (p + t • (q - p)) x := by
  obtain ⟨V, hV, hKV, hVreg, hVW, hgV⟩ :
      ∃ V, IsOpen V ∧ K ⊆ V ∧ Regular V U (H p) ∧ V ⊆ W ∧
        ∀ x ∈ V, GevreyAt (uncurry H) (p, x) := by
    obtain ⟨S, hS, hKS, hreg⟩ := hr.collar hK hU
    let A := {x | GevreyAt (uncurry H) (p, x)}
    have hA : IsOpen A :=
      (isOpen_gevreyAt (f := uncurry H)).preimage ((continuous_const (y := p)).prodMk continuous_id)
    have hsub : K ⊆ interior W := fun x hx =>
      mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hW x hx)
    exact ⟨_, (hS.inter isOpen_interior).inter hA,
      subset_inter (subset_inter hKS hsub) (fun _ hx => hg _ hx),
      hreg.mono (fun _ hx => hx.1.1) .rfl,
      fun _ hx => interior_subset hx.1.2, fun _ hx => hx.2⟩
  obtain ⟨χ, hχ, hc, hs, hb, he⟩ := exists_gev_cutoff
    (hK.image_of_continuousOn hr.gev.continuousOn)
    (hVreg.isOpen_image hV) (image_mono hKV)
  let i := invFunOn (H p) V
  let a q y := p + χ y • (q - p)
  let D q y := y + (H (a q y) (i y) - H p (i y))
  have ha (y) : a p y = p := by simp [a]
  have hid : D p = id := funext fun y => by simp [D, ha]
  have hsD (q) : EqOn (D q) id (tsupport χ)ᶜ := by
    intro y hy
    simp [D, a, image_eq_zero_of_notMem_tsupport hy]
  have hgD (y) : GevreyAt (uncurry D) (p, y) := by
    by_cases hy : y ∈ tsupport χ
    · have hi := hVreg.inv_gev hV y (hs hy)
      have hx : i y ∈ V := by
        obtain ⟨x, hx, rfl⟩ := hs hy
        rwa [show i (H p x) = x from hVreg.inj.leftInvOn_invFunOn hx]
      have ga : GevreyAt (uncurry a) (p, y) :=
        gevreyAt_const.add ((gevreyAt_snd.post (hχ y)).smul (gevreyAt_fst.sub gevreyAt_const))
      have gi : GevreyAt (fun z : P × R3 => i z.2) (p, y) := (gevreyAt_snd (p := (p, y))).post hi
      exact gevreyAt_snd.add (((hgV _ hx).comp_of_eq (ga.prodMk gi)
        (Prod.ext (ha y) rfl)).sub (gi.post (hVreg.gev _ hx)))
    refine gevreyAt_snd.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)] with z hz using hsD z.1 hz
  have hD (q x) (hx : x ∈ V) :
      D q (H p x) = H (a q (H p x)) x := by
    simp [D, show i (H p x) = x from hVreg.inj.leftInvOn_invFunOn hx]
  obtain ⟨φ, hfam, hφ, hseg⟩ :=
    local_family hgD hc (hs.trans hVreg.maps.image_subset) hsD hid
  refine ⟨_, hfam, by simpa [hφ.self_of_nhds] using hid, ?_, ?_⟩
  · refine ⟨V ∩ {x | χ (H p x) = 1}, inter_mem (hV.mem_nhdsSet.mpr hKV) ?_, ?_⟩
    · exact mem_nhdsSet_iff_forall.mpr fun x hx => (hr.gev x hx).continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.mp he _ (mem_image_of_mem _ hx))
    filter_upwards [hφ] with q hq
    rintro x ⟨hx, hx' : χ (H p x) = 1⟩
    simp [hq, hD _ _ hx, a, hx']
  · intro q y
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨x, hx, rfl⟩ := hs hy
      obtain ⟨t, ht, he⟩ := hseg q
      refine .inr ⟨x, hVW hx, rfl, χ (H p x) * t, ⟨mul_nonneg (hb _).1 ht.1,
        ProductBound.le_one (hb _).2 ht.1 ht.2⟩, ?_⟩
      simp [hD _ _ hx, a, he, mul_smul]
    exact .inl (hsD _ hy)

/-- Join two germs by an ambient isotopy whose endpoint preserves each class of `R`. -/
def Bridges (K U : Set R3) (R : R3 → R3 → Prop) (f g : R3 → R3) : Prop :=
  ∃ D : ℝ → R3 → R3, Family U D ∧ D 0 = id ∧
    D 1 ∘ f =ᶠ[𝓝ˢ K] g ∧ ∀ x, R x (D 1 x)

variable {R : R3 → R3 → Prop}

theorem bridges_equiv (K U) (e : Equivalence R) :
    Equivalence (Bridges K U R) where
  refl f := ⟨_, Family.refl, rfl, EventuallyEq.refl .., e.refl⟩
  symm := by
    rintro f g ⟨D, h, h₀, h₁, hR⟩
    refine ⟨_, h.inv, ?_, ?_, ?_⟩
    · funext x
      simpa [h₀] using (h.diff 0).left x
    · filter_upwards [h₁] with x hx
      exact (congrArg (invFun (D 1)) hx.symm).trans ((h.diff 1).left (f x))
    · intro x
      exact e.symm (by simpa [(h.diff 1).right _] using hR (invFun (D 1) x))
  trans := by
    rintro f g k ⟨D, h, h₀, h₁, hR⟩ ⟨E, i, i₀, i₁, iR⟩
    exact ⟨_, i.comp h, by simp [h₀, i₀], (h₁.fun_comp (E 1)).trans i₁,
      fun x => e.trans (hR x) (iR _)⟩

theorem bridges_path (hK : IsCompact K) (hU : IsOpen U) (e : Equivalence R)
    {H : ℝ → R3 → R3}
    (hg : GevreyOn (uncurry H) (Icc 0 1 ×ˢ K))
    (hr : ∀ t ∈ Icc 0 1, Regular K U (H t))
    (hR : ∀ᶠ x in 𝓝ˢ K, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, R (H s x) (H t x)) :
    Bridges K U R (H 0) (H 1) := by
  refine const_rel isPreconnected_Icc ((bridges_equiv K U e).comap H) ?_
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro s hs
  obtain ⟨D, h, h₀, ⟨T, hT, hT'⟩, hseg⟩ :=
    extend_near hK hU (fun _ hx => hg _ ⟨hs, hx⟩) (hr s hs) hR
  filter_upwards [hT'] with t het ht
  let l : ℝ → ℝ := AffineMap.lineMap s t
  refine ⟨_, h.pull (φ := fun u : ℝ => l u) ?_, ?_, ?_, ?_⟩
  · simp only [l, AffineMap.lineMap_apply_module]
    intro u
    fun_prop
  · simpa [l]
  · simpa [l] using het.eventuallyEq_of_mem hT
  · intro x
    simp only [Function.comp_apply, l, AffineMap.lineMap_apply_one]
    rcases hseg t x with hx | ⟨y, hy, rfl, u, hu, he⟩
    · rw [hx]; exact e.refl _
    rw [he]
    apply hy s hs
    rw [show s + u • (t - s) = (1 - u) • s + u • t by simp only [smul_eq_mul]; ring]
    exact convex_Icc _ _ hs ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)

theorem Deform.bridges (hK : IsCompact K) (hU : IsOpen U) {f g}
    (h : Deform K U f g) :
    Bridges K U (fun _ _ => True) f g := by
  have e : Equivalence (fun _ _ : R3 => True) :=
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  induction h with
  | near he => exact ⟨_, Family.refl, rfl, he, fun _ => trivial⟩
  | path H hg hr => exact bridges_path hK hU e hg hr (.of_forall fun _ _ _ _ _ => trivial)
  | symm _ ih => exact (bridges_equiv K U e).symm ih
  | trans _ _ ih ik => exact (bridges_equiv K U e).trans ih ik

/-- Ordinary ambient extensions in a parameter neighborhood. -/
theorem ordinary_family {H : P → R3 → R3} {p : P}
    (hK : IsCompact K) (hU : IsOpen U)
    (hg : ∀ x ∈ K, GevreyAt (uncurry H) (p, x))
    (hr : Regular K U (H p)) (hi : Deform K U id (H p)) :
    ∃ D : P × ℝ → R3 → R3, Family U D ∧ (∀ q, D (q, 0) = id) ∧
      ∃ T ∈ 𝓝ˢ K, ∀ᶠ q in 𝓝 p, EqOn (D (q, 1)) (H q) T := by
  obtain ⟨E, he, he₀, he₁, -⟩ := hi.bridges hK hU
  obtain ⟨L, hl, hl₀, ⟨T, hT, hT'⟩, -⟩ := extend_near hK hU hg hr univ_mem
  have hp : LocallyGevrey (fun z : P × ℝ => p + z.2 • (z.1 - p)) :=
    fun _ => gevreyAt_const.add (gevreyAt_snd.smul (gevreyAt_fst.sub gevreyAt_const))
  refine ⟨_, (hl.pull hp).comp (he.pull (fun _ => gevreyAt_snd)), fun q => ?_,
    _, inter_mem hT he₁, ?_⟩
  · simp [he₀, hl₀]
  filter_upwards [hT'] with q hq
  rintro x ⟨hx, hx' : E 1 x = H p x⟩
  simp only [Function.comp_apply, one_smul, add_sub_cancel, hx']
  exact hq hx

end

/-!
## Shrinkable domains

Any compact set that can be shrunk toward a point within itself has
connected complement and no isotopy obstruction for orientation-preserving
embeddings (`Shrinks.point` for the precise criterion).
This includes nonempty compact convex sets.
-/

section Matrix

/- To connect two positively oriented frames, change a single row: the condition
is linear. Inductively make row i of both frames equal. The two halfspaces
might be opposite; to avoid this, first perturb one other unprocessed row. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "GLp" => Set.ofPred (fun M : Matrix ι ι ℝ => 0 < Matrix.det M)

private theorem row_join {A : Matrix ι ι ℝ} (ha : 0 < A.det)
    {i w} (hw : 0 < (A.updateRow i w).det) :
    JoinedIn GLp A (A.updateRow i w) := by
  apply JoinedIn.of_segment_subset
  rintro _ ⟨a, b, ha', hb', hab, rfl⟩
  have he : a • A + b • A.updateRow i w = A.updateRow i (a • A i + b • w) := by
    ext j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.updateRow_apply]
    split
    · subst j; rfl
    · rw [← add_smul, hab, one_smul]
  rw [he]
  change 0 < (A.updateRow i (a • A i + b • w)).det
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  simpa using (convex_Ioi (0 : ℝ) ha hw ha' hb' hab)

private theorem row_perturb {A B : Matrix ι ι ℝ} (ha : 0 < A.det) (hb : 0 < B.det) (i j : ι) :
    ∃ w, 0 < (A.updateRow j w).det ∧ (B.updateRow i w).det ≠ 0 := by
  by_cases h : (B.updateRow i (A j)).det = 0
  · have hc : Continuous (fun t : ℝ => (A.updateRow j (A j + t • B i)).det) :=
      (continuous_const.matrix_updateRow _ (continuous_const.add
        (continuous_id'.smul continuous_const))).matrix_det
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (A.updateRow j (A j + t • B i)).det :=
      hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa))
    obtain ⟨t, ht, ht'⟩ := (he.and self_mem_nhdsWithin).exists
    refine ⟨_, ht, ?_⟩
    simpa [Matrix.det_updateRow_add, h, Matrix.det_updateRow_smul] using
      (mul_pos (show 0 < t from ht') hb).ne'
  · exact ⟨A j, by simpa, h⟩

private theorem rows_join (s : Finset ι)
    {A B : Matrix ι ι ℝ} (ha : 0 < A.det) (hb : 0 < B.det)
    (he : ∀ k ∉ s, A k = B k) :
    JoinedIn GLp A B := by
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    have : A = B := Matrix.ext fun k l => congrFun (he k (by simp)) l
    subst B
    exact .refl ha
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have he' : A.updateRow i (B i) = B := by
        ext k l
        rw [Matrix.updateRow_apply]
        split
        · subst k; rfl
        · rename_i h; rw [he k (by simp [h])]
      exact he' ▸ row_join ha (he'.symm ▸ hb)
    · have hij : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      obtain ⟨v, hv, hv'⟩ := row_perturb ha hb i j
      let A' := A.updateRow j v
      let d := (B.updateRow i (A' i)).det
      let w := A' i + ((1 - d) / (B.updateRow i v).det) • v
      have ha' : 0 < (A'.updateRow i w).det := by
        simpa [w, ← show A' j = v from Matrix.updateRow_self,
          Matrix.det_updateRow_add_smul_self _ hij] using (show 0 < A'.det from hv)
      have hb' : 0 < (B.updateRow i w).det := by
        rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, div_mul_cancel₀ _ hv']
        change 0 < d + (1 - d)
        simp
      refine (row_join ha hv).trans ((row_join hv ha').trans
        ((ih ha' hb' ?_).trans (row_join hb hb').symm))
      intro k hk
      by_cases h : k = i
      · simp [h]
      · dsimp only [A']
        rw [Matrix.updateRow_ne h, Matrix.updateRow_ne h, Matrix.updateRow_ne,
          he k (by simp [h, hk])]
        exact ne_of_mem_of_not_mem hj hk |>.symm

theorem pathConnected_det_pos :
    IsPathConnected {A : Matrix ι ι ℝ | 0 < A.det} := by
  rw [isPathConnected_iff]
  exact ⟨⟨1, by simp⟩, fun _ ha _ hb => rows_join Finset.univ ha hb (by simp)⟩

end Matrix

theorem pathConnected_clm_det_pos (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsPathConnected {A : E →L[ℝ] E | 0 < A.det} := by
  let b := Module.finBasis ℝ E
  let f := (LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix b b)).toContinuousLinearEquiv
  have he (A) : (f A).det = A.det := LinearMap.det_toMatrix b A.toLinearMap
  rw [show {A : E →L[ℝ] E | 0 < A.det} = f.symm '' {M | 0 < M.det} by
    ext A
    simp only [mem_ofPred_eq, mem_image, ← ContinuousLinearEquiv.eq_symm_apply,
      ContinuousLinearEquiv.symm_symm, exists_eq_right, he]]
  exact pathConnected_det_pos.image f.symm.continuous

variable {K U : Set R3} {f g : R3 → R3}

theorem Deform.mono (h : Deform K U f g) {K' U'} (hK : K' ⊆ K) (hU : U ⊆ U') :
    Deform K' U' f g := by
  induction h with
  | near he => exact .near (he.filter_mono (nhdsSet_mono hK))
  | path H hg hr =>
    exact .path H (hg.mono (prod_mono_right hK)) (fun t ht => (hr t ht).mono hK hU)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Deform.pre (h : Deform K U f g) {S φ} (hφ : Regular S K φ) :
    Deform S U (f ∘ φ) (g ∘ φ) := by
  induction h with
  | near he =>
    apply Deform.near
    exact eventually_nhdsSet_iff_forall.mpr fun x hx =>
      (hφ.gev x hx).continuousAt.eventually
        (he.filter_mono (nhds_le_nhdsSet (hφ.maps hx)))
  | path H hg hr =>
    refine .path (fun t => H t ∘ φ) ?_ (fun t ht => (hr t ht).comp hφ)
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (gevreyAt_fst.prodMk ((gevreyAt_snd (p := (t, x))).post (hφ.gev x hx))).post
      (hg _ ⟨ht, hφ.maps hx⟩)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Deform.post (h : Deform K U f g) {V φ} (hφ : Regular U V φ) :
    Deform K V (φ ∘ f) (φ ∘ g) := by
  induction h with
  | near he => exact .near (he.fun_comp φ)
  | path H hg hr =>
    refine .path (fun t => φ ∘ H t) ?_ (fun t ht => hφ.comp (hr t ht))
    exact hφ.gev.comp hg fun _ hx => (hr _ hx.1).maps hx.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Deform.collar (h : Deform K U id f)
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ Deform V U id f := by
  obtain ⟨D, hd, h₀, h₁, -⟩ := h.bridges hK hU
  obtain ⟨S, -, hSU, hs⟩ := hd.supp
  obtain ⟨V, hV, hKV, he⟩ := mem_nhdsSet_iff_exists.mp h₁
  refine ⟨_, hU.inter hV, subset_inter hsub hKV, ?_⟩
  rw [← h₀]
  refine (Deform.path D hd.joint.gOn (fun t _ => ⟨(hd.diff t).gev.gOn,
    fun x _ => (hd.diff t).pos x, (hd.diff t).bij.injective.injOn, ?_⟩)).trans (.near ?_)
  · intro x hx
    by_contra hh
    have he := (hd.diff t).bij.injective (hs t (mt (@hSU _) hh))
    exact hh (he.symm ▸ hx.1)
  · exact mem_of_superset (hV.mem_nhdsSet.mpr inter_subset_right) he

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {H : P → R3 → R3}

theorem deform_of_convex (hc : Convex ℝ A)
    (hg : GevreyOn (uncurry H) (A ×ˢ K))
    (hr : ∀ p ∈ A, Regular K U (H p))
    {p q} (hp : p ∈ A) (hq : q ∈ A) : Deform K U (H p) (H q) := by
  let l (t : ℝ) := (1 - t) • p + t • q
  have hl (t) (ht : t ∈ Icc 0 1) : l t ∈ A :=
    hc hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
  rw [← show l 0 = p by simp [l], ← show l 1 = q by simp [l]]
  refine .path (H ∘ l) ?_ (fun _ ht => hr _ (hl _ ht))
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hh : GevreyAt (fun z => l z.1) (t, x) :=
    ((gevreyAt_const.sub gevreyAt_fst).smul gevreyAt_const).add (gevreyAt_fst.smul gevreyAt_const)
  exact (hh.prodMk gevreyAt_snd).post (hg _ ⟨hl _ ht, hx⟩)

/-- A preconnected open family gives a deformation. -/
theorem deform_of_family
    (ha : IsOpen A) (hc : IsPreconnected A)
    (hg : GevreyOn (uncurry H) (A ×ˢ K))
    (hr : ∀ p ∈ A, Regular K U (H p))
    {p q} (hp : p ∈ A) (hq : q ∈ A) : Deform K U (H p) (H q) := by
  refine const_rel hc (R := fun p q => Deform K U (H p) (H q))
    ⟨fun _ => .near .rfl, Deform.symm, Deform.trans⟩ ?_ hp hq
  intro p hp
  obtain ⟨r, hpos, hs⟩ := Metric.isOpen_iff.mp ha p hp
  filter_upwards [Metric.ball_mem_nhds p hpos] with q hq
  intro _
  exact deform_of_convex (convex_ball p r) (hg.mono (prod_mono_left hs))
    (fun _ hx => hr _ (hs hx)) (Metric.mem_ball_self hpos) hq

end Families

theorem deform_singleton (hU : IsOpen U) (hc : IsPreconnected U)
    {x} (hx : x ∈ U) (hf : Regular {x} U f) :
    Deform {x} U id f := by
  let L := fderiv ℝ f x
  let P := R3 × (R3 →L[ℝ] R3)
  let H (p : P) y := p.1 + p.2 (y - x)
  have hd (p) : HasFDerivAt (H p) p.2 x := by
    exact ((p.2.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const x)).const_add _
  have hg : LocallyGevrey (uncurry H) := fun _ =>
    gevreyAt_fst.fst.add (gevreyAt_fst.snd.clm_apply (gevreyAt_snd.sub gevreyAt_const))
  let p := (f x, L)
  have haff : Deform {x} U id (H p) := by
    rw [show id = H (x, .id ℝ R3) by funext; simp [H]]
    refine deform_of_family (hU.prod ?_) (hc.prod
      (pathConnected_clm_det_pos R3).isConnected.isPreconnected) hg.gOn ?_
      ⟨hx, by simp [ContinuousLinearMap.det]⟩ ⟨hf.maps rfl, hf.det x rfl⟩
    · exact isOpen_lt continuous_const ContinuousLinearMap.continuous_det
    · intro q hq
      refine ⟨fun y _ => (gevreyAt_const.prodMk gevreyAt_id).post
        (hg (q, y)), ?_, injOn_singleton _ _, ?_⟩
      · rintro _ rfl; rw [(hd q).fderiv]; exact hq.2
      · rintro _ rfl; simpa [H] using hq.1
  apply haff.trans
  let J (t : ℝ) y := H p y + t • (f y - H p y)
  have hj (t) : GevreyAt (uncurry J) (t, x) := by
    have hg' := (gevreyAt_const.prodMk (gevreyAt_snd (p := (t, x)))).post (hg (p, x))
    exact hg'.add (gevreyAt_fst.smul ((gevreyAt_snd.post (hf.gev x rfl)).sub hg'))
  rw [← show J 0 = H p by funext; simp [J], ← show J 1 = f by funext; simp [J]]
  refine .path J ?_ (fun t _ => ⟨?_, ?_, injOn_singleton _ _, ?_⟩)
  · rintro ⟨t, _⟩ ⟨_, rfl⟩; exact hj t
  · rintro _ rfl; exact (gevreyAt_const.prodMk gevreyAt_id).post (hj t)
  · rintro y (he : y = x)
    subst y
    have h : HasFDerivAt (J t) (L + t • (L - L)) x :=
      (hd p).add (((hf.gev x rfl).hasFDerivAt.sub (hd p)).const_smul t)
    rw [h.fderiv, show L + t • (L - L) = L by
      apply ContinuousLinearMap.ext; intro v
      rw [add_apply, smul_apply, sub_apply, sub_self, smul_zero, add_zero]]
    exact hf.det x rfl
  · rintro y (he : y = x)
    subst y
    simpa [J, H, p] using (hf.maps (show x ∈ ({x} : Set R3) from rfl))

section excision

variable {X : Type} [TopologicalSpace X] {S A B : Set X}

private theorem excision_aux {P : Set X → Prop}
    (hu : ∀ ⦃a b⦄, P a → P b → P (a ∪ b))
    (hi : ∀ ⦃a b⦄, P a → P b → P (a ∩ b))
    (hp : ∀ {s}, IsPreconnected s ↔
      ∀ u v, P u → P v → s ⊆ u ∪ v → (s ∩ u).Nonempty → (s ∩ v).Nonempty →
        (s ∩ (u ∩ v)).Nonempty)
    (ha : P A) (hb : P B)
    (hs : IsPreconnected S) (hsub : S ⊆ A ∪ B) (hc : IsPreconnected (S ∩ A ∩ B)) :
    IsPreconnected (S ∩ A) := by
  rw [hp]
  intro u v hu' hv' huv hsu hsv
  have cov : S ⊆ (A ∩ u) ∪ (A ∩ v) ∪ B := by
    intro x hx
    rcases hsub hx with h | h
    · exact .inl ((huv ⟨hx, h⟩).imp (And.intro h) (And.intro h))
    · exact .inr h
  rw [inter_assoc] at hsu hsv
  obtain ⟨x, hx, ⟨hxa, hxu⟩, (h | hxb)⟩ := hp.mp hs _ _ (hi ha hu') (hu (hi ha hv') hb)
    (union_assoc _ _ _ ▸ cov) hsu (hsv.mono (inter_subset_inter_right _ subset_union_left))
  · exact ⟨x, ⟨hx, hxa⟩, hxu, h.2⟩
  rw [union_comm (A ∩ u), union_assoc] at cov
  obtain ⟨y, hy, ⟨hya, hyv⟩, (h | hyb)⟩ := hp.mp hs _ _ (hi ha hv') (hu (hi ha hu') hb)
    cov hsv (hsu.mono (inter_subset_inter_right _ subset_union_left))
  · exact ⟨y, ⟨hy, hya⟩, h.2, hyv⟩
  obtain ⟨z, ⟨hz, _⟩, hz'⟩ := hp.mp hc u v hu' hv' (inter_subset_left.trans huv)
    ⟨x, ⟨⟨hx, hxa⟩, hxb⟩, hxu⟩ ⟨y, ⟨⟨hy, hya⟩, hyb⟩, hyv⟩
  exact ⟨z, hz, hz'⟩

theorem excision_open (ha : IsOpen A) (hb : IsOpen B)
    (hs : IsPreconnected S) (hsub : S ⊆ A ∪ B) (hc : IsPreconnected (S ∩ A ∩ B)) :
    IsPreconnected (S ∩ A) :=
  excision_aux (fun ⦃_ _⦄ => IsOpen.union) (fun ⦃_ _⦄ => IsOpen.inter) Iff.rfl ha hb hs hsub hc

set_option backward.isDefEq.respectTransparency false in
theorem delete_closed (ha : IsClosed A) (hs : IsPreconnected S)
    (hb : IsOpen B) (hab : A ⊆ B) (hbs : B ⊆ S) (hc : IsPreconnected (B \ A)) :
    IsPreconnected (S \ A) := by
  refine excision_open ha.isOpen_compl hb hs ?_ ?_
  · intro x _
    exact or_iff_not_imp_left.mpr fun h => hab (not_not.mp h)
  · rwa [inter_comm S, inter_assoc, inter_eq_self_of_subset_right hbs, inter_comm]

theorem excision_closed (ha : IsClosed A) (hb : IsClosed B)
    (hs : IsPreconnected S) (hsub : S ⊆ A ∪ B) (hc : IsPreconnected (S ∩ A ∩ B)) :
    IsPreconnected (S ∩ A) :=
  excision_aux (fun ⦃_ _⦄ => IsClosed.union) (fun ⦃_ _⦄ => IsClosed.inter) isPreconnected_closed_iff
    ha hb hs hsub hc

theorem delete_ball (hc : IsPreconnected U) {p r} (hb : Metric.closedBall p r ⊆ U) :
    IsPreconnected (U \ Metric.ball p r) := by
  refine excision_closed Metric.isOpen_ball.isClosed_compl Metric.isClosed_closedBall hc
    (fun _ _ => or_iff_not_imp_left.mpr fun h => Metric.ball_subset_closedBall (not_not.mp h)) ?_
  erw [inter_comm U, inter_assoc, inter_eq_self_of_subset_right hb, inter_comm]
  change IsPreconnected (Metric.closedBall p r \ Metric.ball p r)
  rw [Metric.closedBall_sdiff_ball]
  exact isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [R3, V]) p r

end excision

/-- Can shrink `K` into arbitrarily small neighborhoods of `S` through maps into `K`. -/
def Shrinks (K S : Set R3) : Prop :=
  ∀ V, IsOpen V → S ⊆ V → ∃ φ, Regular K V φ ∧ Deform K K id φ

variable {S : Set R3}

/-- To extend a deformation from S to K, first shrink K toward S,
then apply the given deformation there and then reverse the shrink in f coordinates. -/
theorem Shrinks.deform (hs : Shrinks K S)
    (hS : IsCompact S) (hSK : S ⊆ K)
    (hU : IsOpen U) (hsub : K ⊆ U)
    (hf : Regular K U f) (hd : Deform S U id f) :
    Deform K U id f := by
  obtain ⟨V, hV, hSV, he⟩ := hd.collar hS hU (hSK.trans hsub)
  obtain ⟨φ, hφ, hφ'⟩ := hs V hV hSV
  exact ((hφ'.mono .rfl hsub).trans (he.pre hφ)).trans (hφ'.post hf).symm

/-- To connect two exterior points, shrink K toward S via an ambient homeomorphism
fixing those two points (use the punctured workspace), connect there avoiding S,
and undo the homeomorphism. -/
theorem Shrinks.complement (hs : Shrinks K S)
    (hK : IsCompact K) (hSK : S ⊆ K)
    (hU : IsOpen U) (hsub : K ⊆ U)
    (hc : ∀ W, IsOpen W → S ⊆ W → ∃ V, IsOpen V ∧ S ⊆ V ∧ V ⊆ W ∧ IsPreconnected (U \ V)) :
    IsPreconnected (U \ K) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let W := U \ {x, y}
  have hW : IsOpen W := hU.sdiff (by simp)
  have hKW : K ⊆ W := fun z hz =>
    ⟨hsub hz, by simp [ne_of_mem_of_not_mem hz hx.2, ne_of_mem_of_not_mem hz hy.2]⟩
  obtain ⟨V, hV, hSV, hVW, hconn⟩ := hc W hW (hSK.trans hKW)
  obtain ⟨φ, hφ, hd⟩ := hs V hV hSV
  obtain ⟨D, hd, -, he, -⟩ := (hd.mono .rfl hKW).bridges hK hW
  obtain ⟨T, -, hTW, ht⟩ := hd.supp
  let d := hd.diff 1
  have hw {z} (hz : z ∈ U) (hz' : z ∉ W) : z ∈ invFun (D 1) '' (U \ V) := by
    have he : D 1 z = z := ht 1 (mt (@hTW _) hz')
    exact ⟨D 1 z, he.symm ▸ (show z ∈ U \ V from ⟨hz, mt (@hVW _) hz'⟩), d.left z⟩
  refine ⟨_, ?_, hw hx.1 (by simp [W]), hw hy.1 (by simp [W]),
    hconn.image _ d.inv.gev.continuous.continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩
  constructor
  · by_contra hh
    have h := ht 1 (fun h => hh (hTW h).1)
    rw [d.right, id] at h
    exact hh (h ▸ hz.1)
  · intro h
    have h' : D 1 (invFun (D 1) z) = _ := he.self_of_nhdsSet h
    rw [d.right] at h'
    exact hz.2 (h'.symm ▸ hφ.maps h)

theorem Shrinks.point {p} (hs : Shrinks K {p}) (hp : p ∈ K)
    (hK : IsCompact K) (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U) :
    IsPreconnected (U \ K) ∧ ∀ f, Regular K U f → Deform K U id f := by
  have hSK := singleton_subset_iff.mpr hp
  refine ⟨hs.complement hK hSK hU hsub ?_, fun _ hf =>
    hs.deform isCompact_singleton hSK hU hsub hf
      (deform_singleton hU hc (hsub hp) (hf.mono hSK .rfl))⟩
  intro W hW hpW
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hU.inter hW).mem_nhds ⟨hsub hp, hpW rfl⟩)
  exact ⟨_, Metric.isOpen_ball, singleton_subset_iff.mpr (Metric.mem_ball_self hr),
    Metric.ball_subset_closedBall.trans (hr'.trans inter_subset_right),
    delete_ball hc (hr'.trans inter_subset_left)⟩

/-- Build a shrink by a homotopy extending continuously to t=0 with image in S there. -/
theorem shrinks_path (hK : IsCompact K) (H : ℝ → R3 → R3)
    (h₀ : ∀ x ∈ K, ContinuousAt (uncurry H) (0, x))
    (hs : MapsTo (H 0) K S)
    (hg : GevreyOn (uncurry H) (Ioc 0 1 ×ˢ K))
    (hr : ∀ t ∈ Ioc 0 1, Regular K K (H t))
    (h₁ : Deform K K id (H 1)) : Shrinks K S := by
  intro V hV hSV
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, H t x ∈ V :=
    mem_nhdsWithin_of_mem_nhds (hK.eventually_forall_of_forall_eventually fun x hx =>
      (h₀ x hx).eventually (hV.eventually_mem (hSV (hs hx))))
  obtain ⟨t, ht, ht'⟩ := (he.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨H t, { hr t ht' with maps := ht }, h₁.trans ?_⟩
  exact deform_of_convex (convex_Ioc ..) hg hr ⟨one_pos, le_rfl⟩ ht'

theorem shrinks_convex (hK : IsCompact K) (hc : Convex ℝ K) {p} (hp : p ∈ K) :
    Shrinks K {p} := by
  let H (t : ℝ) (x : R3) := (1 - t) • p + t • x
  have hg : LocallyGevrey (uncurry H) := fun _ =>
    ((gevreyAt_const.sub gevreyAt_fst).smul gevreyAt_const).add (gevreyAt_fst.smul gevreyAt_snd)
  refine shrinks_path hK H (fun _ _ => (hg _).continuousAt)
    (fun x _ => by simp [H]) hg.gOn ?_ (.near (.of_forall fun x => by simp [H]))
  intro t ht
  refine ⟨fun x _ => (gevreyAt_const.prodMk gevreyAt_id).post (hg (t, x)), ?_, ?_,
    fun _ hx => hc hp hx (sub_nonneg.mpr ht.2) ht.1.le (by simp)⟩
  · intro x _
    have hd : HasFDerivAt (H t) (t • .id ℝ R3) x :=
      ((hasFDerivAt_id x).const_smul t).const_add _
    rw [hd.fderiv]
    change 0 < LinearMap.det (t • (LinearMap.id : R3 →ₗ[ℝ] R3))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos ht.1 _
  · intro x _ y _ h
    exact smul_right_injective _ ht.1.ne' (add_left_cancel h)

end AmbientExtension.Ambient

end

end OAI.Analysis.IncompressibleFlow
