import OAI.Geometry.Skein.FramedTube.FiberContraction

/-!
If the interpolated derivatives at the origin are nonsingular, the planar maps along the
interpolation are injective local diffeomorphisms on a common neighborhood.
-/

namespace OAI.Geometry.Manifold.PlanarInterpolation

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Topology
open Skein Skein.SeparatingCut ExoticSphere.ParallelCore Skein.Retiming
open Skein.Sector Skein.Sector.Region Skein.AnnularTrace
open ExoticSphere.WesternCollar
open Skein.Isotopy (ParallelTori.mix ParallelTori.frameOfDetNeZero ParallelTori.coe_frameOfDetNeZero)
open Skein.ProductCharts (prod)
noncomputable section

open Skein.FramedTube.FiberContraction
open Skein.Isotopy.ParallelTori (mix frameOfDetNeZero coe_frameOfDetNeZero)
local notation "α" => Euclidean 2
local notation "J" => Icc (0:ℝ) 1

variable (f g : α → α) {i : Set α} (w : i ∈ 𝓝 (0 : α)) (a : IsOpen i)
  (h : ContDiffOn ℝ ∞ f i) (u : ContDiffOn ℝ ∞ g i)
  (r : ∀ t ∈ Icc (0 : ℝ) 1, (mix t (fderiv ℝ f 0) (fderiv ℝ g 0)).det ≠ 0)

def interpolate (t : ℝ) (x : α) := mix t (f x) (g x)

private def centeredMap (x : ℝ×α) := (x.1, mix x.1 (f x.2-f 0) (g x.2-g 0))

include a h u
lemma contDiffAt_interpolate (t : ℝ) (x : α) (v : x ∈ i) :
    ContDiffAt ℝ ∞ (uncurry (interpolate f g)) (t, x) := by
  have F := h.contDiffAt (a.mem_nhds v)
  have G := u.contDiffAt (a.mem_nhds v)
  exact ((contDiffAt_const.sub contDiffAt_fst).smul (F.comp _ contDiffAt_snd)).add
    (contDiffAt_fst.smul (G.comp _ contDiffAt_snd))

private lemma contDiffAt_centeredMap (x : α) (t : ℝ) (v : x ∈ i) :
    ContDiffAt ℝ ∞ (centeredMap f g) (t, x) := by
  have F := h.contDiffAt (a.mem_nhds v)
  have G := u.contDiffAt (a.mem_nhds v)
  exact contDiffAt_fst.prodMk (((contDiffAt_const.sub contDiffAt_fst).smul
        ((F.comp _ contDiffAt_snd).sub contDiffAt_const)).add
    (contDiffAt_fst.smul ((G.comp _ contDiffAt_snd).sub contDiffAt_const)))

lemma fderiv_interpolate (t : ℝ) (x : α) (v : x ∈ i) :
    fderiv ℝ (interpolate f g t) x = mix t (fderiv ℝ f x) (fderiv ℝ g x) :=
  ((((h.contDiffAt (a.mem_nhds v)).differentiableAt (by simp)).hasFDerivAt.const_smul (1-t)).add
    (((u.contDiffAt (a.mem_nhds v)).differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv

include w r
private lemma isLocalDiffeomorphAt_centeredMap (t : ℝ) (p : t ∈ J) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ×α) 𝓘(ℝ, ℝ×α) ∞ (centeredMap f g) (t, 0) := by
  refine isLocalDiffeomorphAt_of_invertible_fderiv ?_ ?_
  · exact mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds w)
      (fun x v => contDiffAt_centeredMap f g a h u _ _ v)
  let z := (t, (0 : α)); let M := mix t (fderiv ℝ f 0) (fderiv ℝ g 0)
  let X : (ℝ × α) ≃L[ℝ] (ℝ × α) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ParallelTori.frameOfDetNeZero M (r t p))
  have l : ∀ x : ℝ × α, X x = (x.1, M x.2) :=
    fun x => Prod.ext rfl (DFunLike.congr_fun (ParallelTori.coe_frameOfDetNeZero ..) _)
  let F := fun x : α => f x - f 0; let G := fun x : α => g x - g 0
  let e := (ContinuousLinearMap.fst ℝ ℝ α); let i := (ContinuousLinearMap.snd ℝ ℝ α)
  have h : HasFDerivAt (F ∘ Prod.snd) ((fderiv ℝ f 0).comp i) z :=
    (((h.contDiffAt w).differentiableAt (by simp)).hasFDerivAt.sub_const _).comp z hasFDerivAt_snd
  have v : HasFDerivAt (G ∘ Prod.snd) ((fderiv ℝ g 0).comp i) z :=
    (((u.contDiffAt w).differentiableAt (by simp)).hasFDerivAt.sub_const _).comp z hasFDerivAt_snd
  refine ⟨X, ?_⟩
  let L : HasFDerivAt (Prod.fst : ℝ×α→ℝ) e z := hasFDerivAt_fst
  have y := (L.prodMk ((((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).sub L).smul h).add (L.smul v)))
  refine Eq.trans ?_ y.fderiv.symm
  apply ContinuousLinearMap.ext
  intro a
  change X a = _; rw [l]
  change (_, M a.2) = (a.1, _)
  unfold M mix; congr 1
  -- Both centered maps vanish at the origin.
  simp [e, F, G, i, z]

-- Restrict local injectivity of the total map to each nearby time slice.
private lemma eventually_injective (t : ℝ) (p : t ∈ J) :
    ∀ᶠ x : (α×α)×ℝ in 𝓝 ((0, 0), t), interpolate f g x.2 x.1.1 = interpolate f g x.2 x.1.2 → x.1.1 =
      x.1.2 := by
  obtain ⟨c, v, d⟩ := isLocalDiffeomorphAt_centeredMap f g w a h u r t p
  filter_upwards [(show Continuous (fun x : (α×α)×ℝ => (x.2,
          x.1.1)) by fun_prop).continuousAt.eventually (c.open_source.mem_nhds v),
    (show Continuous (fun x:(α×α)×ℝ=> (x.2,x.1.2)) by fun_prop).continuousAt.eventually (c.open_source.mem_nhds v)] with x l y
  intro p
  refine congrArg Prod.snd (c.injOn_source l y ((d l).symm.trans (Eq.trans ?_ (d y))))
  let a (t : ℝ) (x : α) : (centeredMap f g (t,x)).2 = interpolate f g t x - interpolate f g t 0 := by simp [centeredMap,interpolate,mix,smul_sub]; abel
  exact Prod.ext rfl (Eq.trans (a _ _) ((congrArg (·-interpolate f g x.2 0) p).trans (a _ _).symm))

private lemma eventually_localDiffeomorph (t : ℝ) (p : t ∈ J) :
    ∀ᶠ x : α×ℝ in 𝓝 (0, t), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (interpolate f g x.2) x.1 := by
  let d (x : α × ℝ) := mix x.2 (fderiv ℝ f x.1) (fderiv ℝ g x.1)
  have c : ContinuousAt d (0, t) :=
    ((continuousAt_const.sub continuousAt_snd).smul ((h.contDiffAt w).continuousAt_fderiv (by simp)|>.comp (x := (0, t)) continuousAt_fst)).add
      (continuousAt_snd.smul ((u.contDiffAt w).continuousAt_fderiv (by simp)|>.comp (x := (0, t)) continuousAt_fst))
  have a' : (d (0, t)).IsInvertible :=
    ⟨ParallelTori.frameOfDetNeZero _ (r _ p), ParallelTori.coe_frameOfDetNeZero _ _⟩
  filter_upwards [continuous_fst.continuousAt.eventually w, c.eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds a')] with z e l
  apply isLocalDiffeomorphAt_of_invertible_fderiv; swap
  · rw [fderiv_interpolate f g a h u _ _ e]; exact l
  filter_upwards [a.mem_nhds e] with x v using (contDiffAt_interpolate f g a h u _ _ v).comp (f := fun y : α => (z.2, y)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- A single neighborhood works for every parameter in the unit interval. -/
theorem exists_common_domain {U : Set α} (c : Convex ℝ U) (o : IsOpen U) (e : f 0 ∈ U)
    (m : g 0 ∈ U) :
    ∃ V∈𝓝 (0 : α), IsOpen V ∧ V ⊆ i ∧ ∀ t ∈ J, MapsTo (interpolate f g t) V U ∧
      InjOn (interpolate f g t) V ∧
      ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (interpolate f g t) x := by
  classical
  have H :
      ∀ᶠ p : α×α in 𝓝 ((0 : α), 0), ∀ t ∈ J, interpolate f g t p.1 = interpolate f g t p.2 → p.1 =
        p.2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t i => eventually_injective f g w a h u r t i)
  obtain ⟨A, v, B, l, s⟩ := mem_nhds_prod_iff.mp H
  have E : ∀ᶠ x in 𝓝 (0 : α), ∀ t ∈ J, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (interpolate f g t) x :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t i => eventually_localDiffeomorph f g w a h u r t i)
  have F := (h.contDiffAt w).continuousAt.preimage_mem_nhds (o.mem_nhds e)
  have G := (u.contDiffAt w).continuousAt.preimage_mem_nhds (o.mem_nhds m)
  obtain ⟨V, p, d, k⟩ :=
    mem_nhds_iff.mp (inter_mem w (inter_mem (inter_mem (inter_mem v l) (inter_mem F G)) E))
  refine ⟨V, d.mem_nhds k, d, p.trans inter_subset_left, fun t i => ⟨?_, ?_, ?_⟩⟩
  · intro x w; let a := (p w).2.1.2; exact c a.1 a.2 (sub_nonneg.mpr i.2) i.1 (sub_add_cancel ..)
  · intro x w y g; exact s (show (x, y) ∈ A ×ˢ B from ⟨(p w).2.1.1.1, (p g).2.1.1.2⟩) t i
  intro x w; exact (p w).2.2 t i

end

end OAI.Geometry.Manifold.PlanarInterpolation
