module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Jacobi pairs and the screen norm

Implementation of `Screen.API` (definitions/explanation in `Emitter.Screen.Defs`).
Manuscript Ih2–3.

Existence/uniqueness, naturality, longitudinal solutions, propagation of normality.
For existence we work on intervals subordinate to charts, using local isometry
naturality both ways. We glue using `Evolution.Gluing`.

The norm is defined via a supremum of final sizes (from the initial normal unit
ball). We identify this set of sizes as the image of a compact ball, using
orthonormal screen coordinates at the initial point. By the same argument we
get continuity with respect to the final point on the curve (and scale). For
this continuity it suffices to track pairings of the four columns with one
another, since the size squared is a sum involving those pairings and scale.
This bypasses the issue of discontinuous preferred frames.

Finally, in the flat tidal case we compute exact sizes with no need to choose
a parallel frame. This gives the elementary upper and lower bounds needed to
see that flat tides force vanishing Jacobi exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Matrix Topology

open scoped RealArith
namespace Lor

variable {M N : Mfd 4} {g : Lor M} {g' : Lor N} {γ δ : ℝ → Tangent M}
  {I J : Set ℝ} {w z : ℝ → V 4 × V 4} {a b : ℝ}

/-- Pair pushforward by a matrix (e.g. differential of an isometry). -/
def pushPair (A : Mat 4 4) (x : V 4 × V 4) : V 4 × V 4 :=
  (A *ᵥ x.1, A *ᵥ x.2)

lemma pushPair_bijective {A : Mat 4 4} (h : A.det ≠ 0) :
    Function.Bijective (pushPair A) := by
  constructor
  · have hi := mulVec_injective_iff_det_ne.mpr h
    exact fun _ _ he => Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  · rintro ⟨y, z⟩
    obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr h y
    obtain ⟨v, rfl⟩ := mulVec_surjective_iff_det_ne.mpr h z
    exact ⟨(u, v), rfl⟩

lemma ScreenPath.metric (h : g.ScreenPath γ I) (ha : a ∈ I) :
    M.IsMetricAt 2 g.mat (γ a).base := by
  obtain ⟨U, hg, hm⟩ := h.regular
  exact hg.isMetricAt (hm a ha)

lemma ScreenPath.metric₁ (h : g.ScreenPath γ I) (ha : a ∈ I) :
    M.IsMetricAt 1 g.mat (γ a).base :=
  (h.metric ha).of_le (by decide)

variable [ConnectAPI]

lemma IsJacPair.congr (h : g.IsJacPair γ I w) (hδ : EqOn δ γ I) (hz : EqOn z w I) :
    g.IsJacPair δ I z := by
  intro t ht
  have hb : EqOn (fun r => (δ r).base) (fun r => (γ r).base) I :=
    fun _ hr => congrArg _ (hδ hr)
  rw [hδ ht, hz ht]
  exact ⟨(h t ht).1.congr hb (fun _ hr => congrArg Prod.fst (hz hr)) ht,
    (h t ht).2.congr hb (fun _ hr => congrArg Prod.snd (hz hr)) ht⟩

section map

variable {U : Set M} {U' : Set N} {f : M → N}
    (hf : g.LocalIso g' 2 U U' f) (hg' : g'.Regular 2 U')
    (hm : ∀ t ∈ I, (γ t).base ∈ U)

include hf hg' hm

lemma ScreenPath.map (h : g.ScreenPath γ I) :
    g'.ScreenPath (fun t => tangentMap M N f (γ t)) I where
  ord := h.ord
  geo := by
    intro t ht
    have hx := hm t ht
    have hm' := hg'.isMetricAt (hf.mapsTo hx)
    have hp := (h.geo t ht).map ((hf.cdAt hx).of_le (by decide)) (hf.det _ hx)
      (hm'.of_le (by decide)) (hf.eventuallyEq_mat hx).symm
    rw [Matrix.mulVec_zero] at hp
    exact hp
  regular := ⟨U', hg', fun t ht => hf.mapsTo (hm t ht)⟩
  null t ht := (hf.bil (hm t ht) ..).trans (h.null t ht)
  ne t ht := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hf.det _ (hm t ht))) (h.ne t ht)

lemma IsJacPair.map [CurvatureAPI] (h : g.IsJacPair γ I w) :
    g'.IsJacPair (fun t => tangentMap M N f (γ t)) I
      (fun t => pushPair (jac M N f (γ t).base) (w t)) := by
  intro t ht
  have hx := hm t ht
  have hm' := hg'.isMetricAt (hf.mapsTo hx)
  have cd : CdAt M N 3 f (γ t).base := hf.cdAt hx
  have hd := hf.det _ hx
  have he := (hf.eventuallyEq_mat hx).symm
  refine ⟨(h t ht).1.map (cd.of_le (by decide)) hd (hm'.of_le (by decide)) he, ?_⟩
  have hp := (h t ht).2.map (cd.of_le (by decide)) hd (hm'.of_le (by decide)) he
  rw [M.riemannOp_congr he, hm'.riemannOp_pullback cd hd] at hp
  exact hp

end map

/-! ## Solving the IVP -/

structure JacIVP (g : Lor M) (γ : ℝ → Tangent M) (I : Set ℝ) : Prop where
  solve {a : ℝ} (ha : a ∈ I) (w₀ : V 4 × V 4) : ∃ w, g.IsJacPair γ I w ∧ w a = w₀
  unique {w z : ℝ → V 4 × V 4} (hw : g.IsJacPair γ I w) (hz : g.IsJacPair γ I z)
    {a : ℝ} (ha : a ∈ I) (he : w a = z a) : EqOn w z I

section flat

variable {g : Lor (flat 4)} {γ : ℝ → Tangent (flat 4)}

/-- Matrix in the coordinate Jacobi ODE. -/
def jacMat (g : Lor (flat 4)) (p : Tangent (flat 4)) :
    V 4 × V 4 →L[ℝ] V 4 × V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (x.2 - Coord.christApply g.mat p.base p.vec x.1,
         Coord.riemannOp g.mat p.base p.vec p.vec x.1 -
           Coord.christApply g.mat p.base p.vec x.2)
      map_add' := fun x y => by
        apply Prod.ext
        · dsimp
          rw [Coord.christApply_add_right, add_sub_add_comm]
        · dsimp
          rw [Coord.christApply_add_right, Coord.riemannOp_linear3.map_add, add_sub_add_comm]
      map_smul' := fun c x => by
        apply Prod.ext
        · dsimp
          rw [Coord.christApply_smul_right, smul_sub]
        · dsimp
          rw [Coord.christApply_smul_right, Coord.riemannOp_linear3.map_smul, smul_sub] }

lemma GeoOn.isJacPair_iff_jacMat (h : g.GeoOn γ I) :
    g.IsJacPair γ I w ↔ ∀ t ∈ I, HasDerivWithinAt w (g.jacMat (γ t) (w t)) I t := by
  unfold IsJacPair
  refine forall₂_congr fun t ht => ?_
  rw [Mfd.hasCov_flat_iff, Mfd.hasCov_flat_iff, Mfd.riemannOp_flat]
  constructor
  · exact fun hz => hz.1.2.prodMk hz.2.2
  · intro hw
    have hb := (Mfd.hasCov_flat_iff.mp (h t ht)).1
    exact ⟨⟨hb, (ContinuousLinearMap.fst ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivWithinAt _ hw⟩,
      hb, (ContinuousLinearMap.snd ℝ (V 4) (V 4)).hasFDerivAt.comp_hasDerivWithinAt _ hw⟩

lemma ScreenPath.continuousOn_jacMat (h : g.ScreenPath γ I) :
    ContinuousOn (fun t => g.jacMat (γ t)) I := by
  let p : ℝ → V 4 := fun t => (γ t).base
  let v := fun t => (γ t).vec
  have hp : ContDiffOn ℝ 0 p I := contDiffOn_zero.mpr fun t ht =>
    (Mfd.hasCov_flat_iff.mp (h.geo t ht)).1.continuousWithinAt
  have hv : ContDiffOn ℝ 0 v I := contDiffOn_zero.mpr fun t ht =>
    (Mfd.hasCov_flat_iff.mp (h.geo t ht)).2.continuousWithinAt
  refine continuousOn_clm_apply.mpr fun x t ht => ?_
  have hg : Coord.IsMetricAt 2 g.mat (p t) :=
    Mfd.isMetricAt_flat_iff.mp (h.metric ht)
  have hc (y : V 4) :=
    hg.christApply_contDiffWithinAt (by decide) (hp t ht) (hv t ht)
      (contDiffWithinAt_const (c := y))
  have hr := hg.riemannOp_contDiffWithinAt (by decide) (hp t ht) (hv t ht) (hv t ht)
    (contDiffWithinAt_const (c := x.1))
  exact (((contDiffWithinAt_const (c := x.2)).sub (hc x.1)).prodMk
    (hr.sub (hc x.2))).continuousWithinAt

lemma ScreenPath.jacIVP_flat (h : g.ScreenPath γ I) : g.JacIVP γ I where
  solve ha x := by
    obtain ⟨w, hi, hw⟩ := exists_homogeneous_ode h.ord.isPreconnected h.continuousOn_jacMat ha x
    exact ⟨w, h.geo.isJacPair_iff_jacMat.mpr hw, hi⟩
  unique hw hz _ ha he :=
    unique_homogeneous_ode h.ord.isPreconnected h.continuousOn_jacMat
      (h.geo.isJacPair_iff_jacMat.mp hw) (h.geo.isJacPair_iff_jacMat.mp hz) ha he

end flat

lemma ScreenPath.jacIVP_of_chart [CurvatureAPI]
    {e : OpenPartialHomeomorph M (V 4)}
    (h : g.ScreenPath γ I) (he : IsChart M (2 + 1) e)
    (hg : g.Regular 2 e.source) (hm : ∀ t ∈ I, (γ t).base ∈ e.source) :
    g.JacIVP γ I := by
  let c := fun t => tangentMap M (flat 4) e (γ t)
  have hf := (g.isoEmb_chart he).toLocalIso
  have hk := (g.isoEmb_chart_symm he).toLocalIso
  have hg' := hg.inChart he Subset.rfl
  have hc : ∀ t ∈ I, (c t).base ∈ e.target := fun t ht => e.map_source (hm t ht)
  have H := (h.map hf hg' hm).jacIVP_flat
  constructor
  · intro a ha w₀
    obtain ⟨z₀, hz₀⟩ := (pushPair_bijective (hk.det _ (hc a ha))).surjective w₀
    obtain ⟨z, hz, hi⟩ := H.solve ha z₀
    have hz' := hz.map hk hg hc
    refine ⟨(fun t => pushPair (jac (flat 4) M e.symm (c t).base) (z t)),
      hz'.congr ?_ (fun _ _ => rfl), by simpa only [hi] using hz₀⟩
    intro t ht
    symm
    apply Tangent.ext (e.left_inv (hm t ht))
    change jac (flat 4) M e.symm (e (γ t).base) *ᵥ
      (jac M (flat 4) e (γ t).base *ᵥ (γ t).vec) = _
    rw [Matrix.mulVec_mulVec, (he.of_le (by decide)).jac_left_inv (hm t ht), Matrix.one_mulVec]
  · intro w z hw hz a ha hwz t ht
    apply (pushPair_bijective (hf.det _ (hm t ht))).injective
    exact H.unique (hw.map hf hg' hm) (hz.map hf hg' hm) ha
      (congrArg _ hwz) ht

lemma ScreenPath.eventually_jacIVP [CurvatureAPI]
    (h : g.ScreenPath γ I) (ha : a ∈ I) :
    ∀ᶠ b in 𝓝[I] a, g.JacIVP γ (Set.uIcc a b) := by
  obtain ⟨U, hg, hm⟩ := h.regular
  obtain ⟨e, hae, hs, _, he, _⟩ := hg.exists_flatChart (hm a ha)
  obtain ⟨S, hS, hSe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((h.geo.hasVelWithinAt ha).1 (e.open_source.mem_nhds hae))
  obtain ⟨l, r, hlr, hsS⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hlr),
    self_mem_nhdsWithin] with b hbl hb
  refine (h.uIcc ha hb).jacIVP_of_chart he (hg.mono e.open_source hs) ?_
  exact fun t ht => hSe ⟨hsS (ordConnected_Ioo.uIcc_subset hlr hbl ht),
    h.ord.uIcc_subset ha hb ht⟩

lemma IsJacPair.unique [CurvatureAPI] (hw : g.IsJacPair γ I w)
    (hz : g.IsJacPair γ I z) (h : g.ScreenPath γ I)
    (ha : a ∈ I) (he : w a = z a) :
    EqOn w z I := by
  intro b hb
  refine h.ord.isPreconnected.induction₂' (fun s t => w s = z s → w t = z t) ?_
    (fun _ _ _ _ _ _ f k hx => k (f hx)) ha hb he
  intro s hs
  filter_upwards [h.eventually_jacIVP hs, self_mem_nhdsWithin] with t hiv ht
  have h₁ := hw.mono (h.ord.uIcc_subset hs ht)
  have h₂ := hz.mono (h.ord.uIcc_subset hs ht)
  exact ⟨fun hx => hiv.unique h₁ h₂ left_mem_uIcc hx right_mem_uIcc,
    fun hx => hiv.unique h₁ h₂ right_mem_uIcc hx left_mem_uIcc⟩

omit [ConnectAPI] in
private lemma hasCov_union {c : ℝ → M} {v : ℝ → V 4} {u k : V 4}
    (hI : IsClosed I) (hJ : IsClosed J)
    (hc : HasVelWithinAt M c u (I ∪ J) a)
    (hv : a ∈ I → M.HasCovWithinAt g.mat c v u k I a)
    (hw : a ∈ J → M.HasCovWithinAt g.mat c v u k J a) :
    M.HasCovWithinAt g.mat c v u k (I ∪ J) a := by
  refine ⟨hc, HasDerivWithinAt.union ?_ ?_⟩
  · by_cases ha : a ∈ I
    · exact (hv ha).hasDeriv
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hI.closure_eq])
  · by_cases ha : a ∈ J
    · exact (hw ha).hasDeriv
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hJ.closure_eq])

def jacEvolution (g : Lor M) (γ : ℝ → Tangent M) (I : Set ℝ) :
    Evolution (V 4 × V 4) where
  Sol w J := J ⊆ I ∧ g.IsJacPair γ J w
  domain := I ×ˢ univ
lemma ScreenPath.jacGluing [CurvatureAPI] (h : g.ScreenPath γ I) :
    (g.jacEvolution γ I).Gluing where
  mono hw hs := ⟨hs.trans hw.1, hw.2.mono hs⟩
  congr hw he := ⟨hw.1, hw.2.congr (fun _ _ => rfl) he⟩
  union h₁ h₂ hw hz := by
    have hs := union_subset hw.1 hz.1
    refine ⟨hs, fun t ht => ?_⟩
    have hv := (h.geo.mono hs).hasVelWithinAt ht
    exact ⟨hasCov_union h₁ h₂ hv (fun hx => (hw.2 t hx).1) (fun hx => (hz.2 t hx).1),
      hasCov_union h₁ h₂ hv (fun hx => (hw.2 t hx).2) (fun hx => (hz.2 t hx).2)⟩
  locality hl := by
    constructor
    · intro t ht
      obtain ⟨_, hJ, hw⟩ := hl t ht
      exact hw.1 (mem_of_mem_nhdsWithin ht hJ)
    · intro t ht
      obtain ⟨_, hJ, hw⟩ := hl t ht
      obtain ⟨hf, hs⟩ := hw.2 t (mem_of_mem_nhdsWithin ht hJ)
      exact ⟨hf.mono_of_mem_nhdsWithin hJ, hs.mono_of_mem_nhdsWithin hJ⟩
  unique hJ hw hz ha he :=
    hw.2.unique hz.2 (h.mono hJ.ordConnected hw.1) ha he

lemma ScreenPath.solve [CurvatureAPI] (h : g.ScreenPath γ I)
    (ha : a ∈ I) (w₀ : V 4 × V 4) :
    ∃ w, g.IsJacPair γ I w ∧ w a = w₀ := by
  have lives {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hi : g.JacIVP γ (Set.uIcc s t)) (x) :
      (g.jacEvolution γ I).Lives s x t := by
    obtain ⟨w, hw, h₀⟩ := hi.solve left_mem_uIcc x
    exact ⟨w, ⟨h.ord.uIcc_subset hs ht, hw⟩, h₀⟩
  obtain ⟨w, hw, he⟩ := h.jacGluing.solvable h.ord.isPreconnected (by
    intro s hs
    filter_upwards [h.eventually_jacIVP hs, self_mem_nhdsWithin] with t hi ht
    exact ⟨lives hs ht hi, lives ht hs (by rwa [uIcc_comm])⟩) ha w₀
  exact ⟨w, hw.2, he⟩

/-! ## Linearity and propagation of normality -/

lemma IsJacPair.add (hw : g.IsJacPair γ I w) (hz : g.IsJacPair γ I z) :
    g.IsJacPair γ I (fun t => w t + z t) := by
  intro t ht
  refine ⟨(hw t ht).1.add (hz t ht).1, ?_⟩
  dsimp
  rw [Mfd.riemannOp_linear3.map_add]
  exact (hw t ht).2.add (hz t ht).2

lemma IsJacPair.smul (hw : g.IsJacPair γ I w) (r : ℝ) :
    g.IsJacPair γ I (fun t => r • w t) := by
  intro t ht
  refine ⟨(hw t ht).1.const_smul _, ?_⟩
  dsimp
  rw [Mfd.riemannOp_linear3.map_smul]
  exact (hw t ht).2.const_smul _

lemma GeoOn.isJacPair_zero (h : g.GeoOn γ I) :
    g.IsJacPair γ I (fun _ => 0) := by
  intro t ht
  have hz := Mfd.hasCov_zero g.mat (h.hasVelWithinAt ht)
  refine ⟨hz, ?_⟩
  dsimp
  rw [Mfd.riemannOp_linear3.map_zero]
  exact hz

lemma GeoOn.isJacPair_sum {ι : Type*} (h : g.GeoOn γ I) (s : Finset ι)
    (v : ℝ → ι → V 4 × V 4) (hv : ∀ i, g.IsJacPair γ I (fun t => v t i)) :
    g.IsJacPair γ I (fun t => ∑ i ∈ s, v t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.isJacPair_zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hv i).add ih

omit [ConnectAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Screen.constancy (ho : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) (ha : a ∈ I) (hb : b ∈ I) : f b = f a := by
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    ho.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0) (C := 0)
      hf (fun _ _ => by simp) ha hb

lemma IsJacPair.normal [CurvatureAPI] (hw : g.IsJacPair γ I w)
    (h : g.ScreenPath γ I) (ha : a ∈ I)
    (hn : Screen.Normal (g.mat (γ a).base) (γ a).vec (w a)) (hb : b ∈ I) :
    Screen.Normal (g.mat (γ b).base) (γ b).vec (w b) := by
  let J := fun t => bil (g.mat (γ t).base) (γ t).vec (w t).1
  let K := fun t => bil (g.mat (γ t).base) (γ t).vec (w t).2
  have dK (t) (ht : t ∈ I) : HasDerivWithinAt K 0 I t := by
    have hd := (h.geo t ht).hasDeriv_bil (hw t ht).2 (h.metric₁ ht)
    rw [bil_zero_left, zero_add, Mfd.bil_riemannOp, show M.riemannApply _ _ _ _ _ _ = 0 from
      neg_eq_self.mp ((h.metric ht).riemannApply_skew_left _ _ _ _).symm] at hd
    exact hd
  have hK (t) (ht : t ∈ I) := (Screen.constancy h.ord dK ha ht).trans hn.2
  refine ⟨(Screen.constancy h.ord (f := J) ?_ ha hb).trans hn.1, hK b hb⟩
  intro t ht
  rw [← hK t ht]
  simpa only [bil_zero_left, zero_add] using
    (h.geo t ht).hasDeriv_bil (hw t ht).1 (h.metric₁ ht)

/-! ## Longitudinal solutions -/

lemma ScreenPath.longitudinal [CurvatureAPI] (h : g.ScreenPath γ I) (a r s : ℝ) :
    g.IsJacPair γ I (fun t => ((r + (t - a) * s) • (γ t).vec, s • (γ t).vec)) := by
  intro t ht
  have hd : HasDerivWithinAt (fun x => r + (x - a) * s) s I t := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' t).hasDerivWithinAt (s := I)).sub_const a).mul_const s).const_add r
  have hr : M.riemannOp g.mat (γ t).base (γ t).vec (γ t).vec (γ t).vec = 0 := by
    apply ext_bil_right (h.metric ht).det_ne
    intro u
    rw [Mfd.bil_riemannOp, bil_zero_right]
    exact neg_eq_self.mp ((h.metric ht).riemannApply_skew_right _ _ _ _).symm
  constructor
  · simpa only [smul_zero, add_zero] using (h.geo t ht).smul hd
  · dsimp
    rw [Mfd.riemannOp_linear3.map_smul, hr, smul_zero]
    simpa only [smul_zero] using (h.geo t ht).const_smul s

end Lor
namespace Screen

/-- Same screen representative: differ by multiples of velocity. -/
def Same (v : V 4) (x y : V 4 × V 4) : Prop :=
  ∃ r s : ℝ, x = y + (r • v, s • v)
variable {g : Mat 4 4} {v : V 4} {x y z : V 4 × V 4}

lemma Same.symm (h : Same v x y) : Same v y x := by
  obtain ⟨r, s, rfl⟩ := h
  refine ⟨-r, -s, ?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, neg_smul, add_neg_cancel_right]

lemma Same.trans (h : Same v x y) (k : Same v y z) : Same v x z := by
  obtain ⟨r, s, rfl⟩ := h
  obtain ⟨t, u, rfl⟩ := k
  exact ⟨t + r, u + s, by rw [add_smul, add_smul, add_assoc]; rfl⟩

lemma Same.normal (h : Same v x y) (hv : bil g v v = 0) (hy : Normal g v y) :
    Normal g v x := by
  obtain ⟨r, s, rfl⟩ := h
  simpa only [Normal, Prod.fst_add, Prod.snd_add, bil_add_right, bil_smul_right, hv,
    mul_zero, add_zero] using hy

lemma Same.size_eq (h : Same v x y) (hg : g.IsSymm) (hv : bil g v v = 0)
    (hy : Normal g v y) (s : ℝ) : size g s x = size g s y := by
  obtain ⟨a, b, rfl⟩ := h
  have key {u} (hu : bil g v u = 0) (r : ℝ) :
      bil g (u + r • v) (u + r • v) = bil g u u := by
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hv,
      bil_comm hg u v, hu, mul_zero, add_zero]
  rw [size, size, Prod.fst_add, Prod.snd_add, key hy.1, key hy.2]

lemma Normal.smul (h : Normal g v x) (r : ℝ) : Normal g v (r • x) :=
  ⟨(bil_smul_right ..).trans (by rw [h.1, mul_zero]),
    (bil_smul_right ..).trans (by rw [h.2, mul_zero])⟩

lemma size_smul (g : Mat 4 4) (s r : ℝ) (x : V 4 × V 4) :
    size g s (r • x) = |r| * size g s x := by
  rw [size, size, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, bil_smul_left, bil_smul_right]
  ring

end Screen
namespace Lor

open Screen

variable {M : Mfd 4} {g g' : Lor M} {γ δ : ℝ → Tangent M} {I J : Set ℝ} {a b s : ℝ}
    {w z : ℝ → V 4 × V 4}

lemma IsJacPair.same [ConnectAPI] [CurvatureAPI] (hw : g.IsJacPair γ I w)
    (hz : g.IsJacPair γ I z) (h : g.ScreenPath γ I) (ha : a ∈ I)
    (he : Same (γ a).vec (w a) (z a)) (hb : b ∈ I) : Same (γ b).vec (w b) (z b) := by
  obtain ⟨r, s, he⟩ := he
  refine ⟨r + (b - a) * s, s, hw.unique (hz.add (h.longitudinal a r s)) h ha ?_ hb⟩
  simpa only [sub_self, zero_mul, add_zero] using he

/-! ## Jacobi norm via the set of endpoint sizes -/

/-- Final sizes from the initial normal unit ball using fields on a given interval. -/
def jacSizes (g : Lor M) (γ : ℝ → Tangent M) (I : Set ℝ) (a b s : ℝ) : Set ℝ :=
  {r | ∃ w, g.IsJacPair γ I w ∧
    Screen.Normal (g.mat (γ a).base) (γ a).vec (w a) ∧
    size (g.mat (γ a).base) 1 (w a) ≤ 1 ∧ size (g.mat (γ b).base) s (w b) = r}

variable [ConnectAPI]

lemma ScreenPath.jacNorm_eq_sSup [CurvatureAPI] (h : g.ScreenPath γ I)
    (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
    g.jacNorm γ a b s = sSup (g.jacSizes γ I a b s) := by
  change sSup (g.jacSizes γ (Set.uIcc a b) a b s) = _
  apply congrArg sSup
  have hs := h.ord.uIcc_subset ha hb
  apply Subset.antisymm
  · rintro _ ⟨w, hw, hn, hi, rfl⟩
    obtain ⟨z, hz, hza⟩ := h.solve ha (w a)
    have hzb := (hz.mono hs).unique hw (h.uIcc ha hb) left_mem_uIcc hza right_mem_uIcc
    exact ⟨z, hz, hza.symm ▸ hn, hza.symm ▸ hi, by rw [hzb]⟩
  · rintro _ ⟨w, hw, hn, hi, rfl⟩
    exact ⟨w, hw.mono hs, hn, hi, rfl⟩

private lemma jacSizes_congr_subset (he : EqOn γ δ I) (ha : a ∈ I) (hb : b ∈ I) :
    g.jacSizes γ I a b s ⊆ g.jacSizes δ I a b s := by
  rintro _ ⟨w, hw, hn, hi, rfl⟩
  refine ⟨w, hw.congr he.symm (fun _ _ => rfl), ?_⟩
  rw [← he ha, ← he hb]
  exact ⟨hn, hi, rfl⟩

lemma jacNorm_congr' (g : Lor M) (he : EqOn γ δ (uIcc a b)) :
    g.jacNorm γ a b s = g.jacNorm δ a b s :=
  congrArg sSup ((jacSizes_congr_subset he left_mem_uIcc right_mem_uIcc).antisymm
    (jacSizes_congr_subset he.symm left_mem_uIcc right_mem_uIcc))

private lemma jacSizes_shift_subset (g : Lor M) (γ : ℝ → Tangent M) (a b s c : ℝ) :
    g.jacSizes γ (uIcc (c + a) (c + b)) (c + a) (c + b) s ⊆
    g.jacSizes (fun t => γ (c + t)) (uIcc a b) a b s := by
  rintro _ ⟨w, hw, hn, hi, rfl⟩
  refine ⟨(fun t => w (c + t)), ?_, hn, hi, rfl⟩
  have hm : MapsTo (fun t => c + t) (uIcc a b) (uIcc (c + a) (c + b)) := by
    rw [← image_const_add_uIcc]
    exact mapsTo_image ..
  intro t ht
  have hd := ((hasDerivAt_id' t).const_add c).hasDerivWithinAt (s := uIcc a b)
  constructor
  · simpa only [one_smul, Function.comp_def] using (hw _ (hm ht)).1.comp hd hm
  · simpa only [one_smul, Function.comp_def] using (hw _ (hm ht)).2.comp hd hm

lemma jacNorm_shift' (g : Lor M) (γ : ℝ → Tangent M) (a b s c : ℝ) :
    g.jacNorm (fun t => γ (c + t)) a b s = g.jacNorm γ (c + a) (c + b) s := by
  symm
  refine congrArg sSup ((jacSizes_shift_subset g γ a b s c).antisymm ?_)
  simpa only [neg_add_cancel_left, add_neg_cancel_left] using
    jacSizes_shift_subset g (fun t => γ (c + t)) (c + a) (c + b) s (-c)

lemma IsJacPair.homothety (h : g.IsJacPair γ I w) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ t ∈ I, g'.mat =ᶠ[𝓝 (γ t).base] c • g.mat) :
    g'.IsJacPair γ I w := by
  intro t ht
  have heq := he t ht
  have cov {v u x} (hv : M.HasCovWithinAt g.mat (fun r => (γ r).base) v u x I t) :
      M.HasCovWithinAt g'.mat (fun r => (γ r).base) v u x I t := by
    refine Mfd.HasCovWithinAt.congr_metric ⟨hv.hasVel, ?_⟩ heq.symm
    rw [Mfd.pchrist, M.inChart_smul, Coord.christApply_smul hc]
    exact hv.hasDeriv
  rw [M.riemannOp_congr heq, M.riemannOp_smul hc]
  exact ⟨cov (h t ht).1, cov (h t ht).2⟩

private lemma jacSizes_homothety_subset (ha : a ∈ I) (hb : b ∈ I) {c : ℝ} (hc : 0 < c)
    (he : ∀ t ∈ I, g'.mat =ᶠ[𝓝 (γ t).base] c • g.mat) :
    g.jacSizes γ I a b s ⊆ g'.jacSizes γ I a b s := by
  rintro _ ⟨w, hw, hn, hi, rfl⟩
  let r := (Real.sqrt c)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos_of_pos hc)
  have hs {t} (ht : t ∈ I) (u) :
      size (g'.mat (γ t).base) u (r • w t) = size (g.mat (γ t).base) u (w t) := by
    rw [size_smul, abs_of_pos hr, (he t ht).self_of_nhds, Pi.smul_apply,
      size, smul_bil, smul_bil, mul_left_comm (u ^ 2) c, ← mul_add, Real.sqrt_mul hc.le]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos hc).ne' _
  refine ⟨_, (hw.homothety hc.ne' he).smul r, Screen.Normal.smul ?_ _,
    (hs ha 1).trans_le hi, hs hb s⟩
  rw [(he a ha).self_of_nhds, Pi.smul_apply]
  constructor
  · rw [smul_bil, hn.1, mul_zero]
  · rw [smul_bil, hn.2, mul_zero]

lemma jacNorm_homothety' {c : ℝ} (hc : 0 < c)
    (he : ∀ t ∈ uIcc a b, g'.mat =ᶠ[𝓝 (γ t).base] c • g.mat) :
    g'.jacNorm γ a b s = g.jacNorm γ a b s := by
  symm
  have hs := jacSizes_homothety_subset (s := s) left_mem_uIcc right_mem_uIcc hc he
  refine congrArg sSup (hs.antisymm (jacSizes_homothety_subset
    left_mem_uIcc right_mem_uIcc (inv_pos.mpr hc) ?_))
  intro t ht
  filter_upwards [he t ht] with x hx
  rw [Pi.smul_apply, hx, Pi.smul_apply, inv_smul_smul₀ hc.ne']

lemma LocalIso.jacNorm_map' [CurvatureAPI] {N : Mfd 4} {k : Lor N} {f : M → N}
    {U : Set M} {U' : Set N}
    (hf : g.LocalIso k 2 U U' f) (hk : k.Regular 2 U')
    (h : g.ScreenPath γ I) (hm : ∀ t ∈ I, (γ t).base ∈ U)
    (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
    k.jacNorm (fun t => tangentMap M N f (γ t)) a b s = g.jacNorm γ a b s := by
  let c := fun t => tangentMap M N f (γ t)
  let P := fun t => pushPair (jac M N f (γ t).base)
  have hc : k.ScreenPath c I := h.map hf hk hm
  have hn (x) : Screen.Normal (k.mat (c a).base) (c a).vec (P a x) ↔
      Screen.Normal (g.mat (γ a).base) (γ a).vec x := by
    simp only [Screen.Normal, c, tangentMap, P, pushPair, hf.bil (hm a ha)]
  have hs {t} (ht : t ∈ I) (u x) :
      size (k.mat (c t).base) u (P t x) = size (g.mat (γ t).base) u x := by
    simp only [size, c, tangentMap, P, pushPair, hf.bil (hm t ht)]
  change k.jacNorm c _ _ _ = _
  rw [hc.jacNorm_eq_sSup ha hb, h.jacNorm_eq_sSup ha hb]
  apply congrArg sSup
  apply Subset.antisymm
  · rintro _ ⟨z, hz, hz₁, hz₂, rfl⟩
    obtain ⟨x, hx⟩ := (pushPair_bijective (hf.det _ (hm a ha))).surjective (z a)
    obtain ⟨w, hw, hi⟩ := h.solve ha x
    have hea : P a (w a) = z a := (congrArg (P a) hi).trans hx
    have heb : P b (w b) = z b := (hw.map hf hk hm).unique hz hc ha hea hb
    refine ⟨w, hw, (hn _).mp (by rwa [hea]), ?_⟩
    rw [← hs ha, ← hs hb, hea, heb]
    exact ⟨hz₂, rfl⟩
  · rintro _ ⟨w, hw, hw₁, hw₂, rfl⟩
    exact ⟨_, hw.map hf hk hm, (hn _).mpr hw₁, (hs ha _ _).trans_le hw₂, hs hb _ _⟩

end Lor

/-! ## Orthonormal screen coordinates -/

namespace Screen

variable {g : Mat 4 4} {e : Fin 2 → V 4} {v : V 4}

lemma exists_ONB' {c : Cone 4} (hc : c.Good) (hv : bil c.g v v = 0) (hv0 : v ≠ 0) :
    ∃ e, ONB c.g v e := by
  have future {k : V 4} (hk : c.causal k) (h0 : k ≠ 0) (hn : bil c.g k k = 0) :
      ∃ e, ONB c.g k e := by
    obtain ⟨B, _, hB, rfl⟩ := hc.exists_minkowski_null_cols (m := 2) hk h0 hn
    have hp : pull c.g B = eta 4 := congrArg Cone.g hB
    refine ⟨(fun i => B.col i.succ.succ), fun i => ?_, fun i j => ?_⟩
    · rw [bil_sub_left, ← pull_apply, ← pull_apply, hp, eta_apply, eta_apply,
        ite_eq_right (Ne.symm i.succ.succ_ne_zero),
        ite_eq_right (show 1 ≠ i.succ.succ by
          rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
          exact Ne.symm i.succ_ne_zero), sub_self]
    · rw [← pull_apply, hp, eta_apply, ite_eq_right i.succ.succ_ne_zero]
      simp only [Fin.succ_inj]
  rcases hc.causal_or_neg hv.le with h | h
  · exact future h hv0 hv
  · obtain ⟨e, he⟩ := future h (neg_ne_zero.mpr hv0)
      (by rw [bil_neg_left, bil_neg_right, hv, neg_zero, neg_zero])
    exact ⟨e, fun i => neg_eq_zero.mp ((bil_neg_left ..).symm.trans (he.1 i)), he.2⟩

/-- Synthesis from coefficients in a screen basis. -/
def synth (e : Fin 2 → V 4) : V 2 →ₗ[ℝ] V 4 where
  toFun x := ∑ i, x i • e i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rfl

lemma ONB.synth_normal (he : ONB g v e) (x : V 2) :
    bil g v (synth e x) = 0 := by
  change bil g v (∑ i, x i • e i) = 0
  simp only [bil_sum_right, bil_smul_right, he.1, mul_zero, Finset.sum_const_zero]

lemma ONB.synth_coeff (he : ONB g v e) (x : V 2) (i : Fin 2) :
    bil g (e i) (synth e x) = x i := by
  change bil g _ (∑ j, x j • e j) = _
  simp only [bil_sum_right, bil_smul_right, he.2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ _)

lemma ONB.bil_synth (he : ONB g v e) (x y : V 2) :
    bil g (synth e x) (synth e y) = x ⬝ᵥ y := by
  change bil g (∑ i, x i • e i) (synth e y) = _
  simp only [bil_sum_left, bil_smul_left, he.synth_coeff, dotProduct]

lemma ONB.decompose (he : ONB g v e) (hg : Lorentz g) (hv : bil g v v = 0) (hv0 : v ≠ 0)
    {w : V 4} (hw : bil g v w = 0) :
    ∃ (x : V 2) (r : ℝ), w = synth e x + r • v := by
  obtain ⟨t, ht⟩ := hg.exists_neg
  have hvt : bil g v t ≠ 0 := by rw [hg.bil_comm]; exact hg.bil_ne ht hv.le hv0
  let f : (V 2 × ℝ × ℝ) →ₗ[ℝ] V 4 :=
    { toFun := fun z => synth e z.1 + z.2.1 • v + z.2.2 • t
      map_add' := fun x y => by
        dsimp
        rw [map_add, add_smul, add_smul, add_add_add_comm (synth e _) (synth e _),
          add_add_add_comm]
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_assoc, ← smul_add]
        rfl }
  have last {x r s} (h : bil g v (f (x, r, s)) = 0) : s = 0 := by
    change bil g v (synth e x + r • v + s • t) = 0 at h
    rw [bil_add_right, bil_add_right, he.synth_normal, zero_add, bil_smul_right,
      hv, mul_zero, zero_add, bil_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_right hvt
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨x, r, s⟩ hx
    have hs : s = 0 := last (x := x) (r := r) (by rw [hx, bil_zero_right])
    subst s
    change synth e x + r • v + (0 : ℝ) • t = 0 at hx
    rw [zero_smul, add_zero] at hx
    have hx0 : x = 0 := by
      funext i
      have hp := congrArg (bil g (e i)) hx
      rw [bil_add_right, he.synth_coeff, bil_smul_right, hg.bil_comm (e i) v, he.1,
        mul_zero, add_zero, bil_zero_right] at hp
      exact hp
    subst x
    rw [map_zero, zero_add] at hx
    rw [(smul_eq_zero.mp hx).resolve_right hv0]
    rfl
  have surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [V])).mp hi
  obtain ⟨⟨x, r, s⟩, rfl⟩ := surj w
  refine ⟨x, r, ?_⟩
  change synth e x + r • v + s • t = _
  rw [last hw, zero_smul, add_zero]

/-- Initial columns from screen basis. -/
def cols (e : Fin 2 → V 4) (d : Bool) (i : Fin 2) : V 4 × V 4 :=
  if d = false then (e i, 0) else (0, e i)

lemma combine_cols (e : Fin 2 → V 4) (x : Bool → V 2) :
    combine (cols e) x = (synth e (x false), synth e (x true)) := by
  rw [combine, Fintype.sum_bool]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, cols, Bool.true_eq_false,
      ↓reduceIte, smul_zero, Finset.sum_const_zero, zero_add]
    rfl
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, cols, Bool.true_eq_false,
      ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
    rfl

lemma ONB.combine_normal (he : ONB g v e) (x : Bool → V 2) :
    Normal g v (combine (cols e) x) := by
  rw [combine_cols]
  exact ⟨he.synth_normal _, he.synth_normal _⟩

lemma ONB.mem_ball_iff (he : ONB g v e) (x : Bool → V 2) :
    x ∈ coeffBall ↔ size g 1 (combine (cols e) x) ≤ 1 := by
  rw [combine_cols, size, Real.sqrt_le_one]
  simp only [coeffBall, mem_ofPred, Fintype.sum_bool, he.bil_synth, one_pow, one_mul]
  rw [add_comm]

lemma ONB.exists_coeff (he : ONB g v e) (hg : Lorentz g)
    (hv : bil g v v = 0) (hv0 : v ≠ 0)
    {w : V 4 × V 4} (hn : Normal g v w) (hi : size g 1 w ≤ 1) :
    ∃ x ∈ coeffBall, Same v w (combine (cols e) x) := by
  obtain ⟨a, r, ha⟩ := he.decompose hg hv hv0 hn.1
  obtain ⟨b, s, hb⟩ := he.decompose hg hv hv0 hn.2
  let x := fun d => cond d b a
  have hs : Same v w (combine (cols e) x) := by
    rw [combine_cols]
    exact ⟨r, s, Prod.ext ha hb⟩
  exact ⟨x, (he.mem_ball_iff x).mpr ((hs.size_eq hg.isSymm hv
    (he.combine_normal x) 1).symm.trans_le hi), hs⟩

lemma coeffBall_nonempty : coeffBall.Nonempty := ⟨0, by simp [coeffBall]⟩

lemma isCompact_coeffBall' : IsCompact coeffBall := by
  refine (isCompact_closedBall (0 : Bool → V 2) 1).of_isClosed_subset ?_ ?_
  · refine isClosed_le (continuous_finsetSum _ fun d _ => ?_) continuous_const
    exact (continuous_apply d).dotProduct (continuous_apply d)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun d =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [sq, one_pow]
    calc
      _ ≤ x d ⬝ᵥ x d := Finset.single_le_sum (f := fun j => x d j * x d j)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ b, x b ⬝ᵥ x b := Finset.single_le_sum (f := fun b => x b ⬝ᵥ x b)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ d)
      _ ≤ 1 := hx

lemma size_nonneg (g : Mat 4 4) (s : ℝ) (x : V 4 × V 4) :
    0 ≤ size g s x := Real.sqrt_nonneg _

lemma Normal.size_sq {x : V 4 × V 4} (h : Normal g v x) (hg : Lorentz g)
    (hv : bil g v v = 0) (hv0 : v ≠ 0) (s : ℝ) :
    size g s x ^ 2 = bil g x.1 x.1 + s ^ 2 * bil g x.2 x.2 :=
  Real.sq_sqrt (add_nonneg (hg.perp_nonneg' hv.le hv0 h.1)
    (mul_nonneg (sq_nonneg _) (hg.perp_nonneg' hv.le hv0 h.2)))

end Screen

/-! ## Jacobi norm in terms of four Jacobi pairs -/

namespace Lor.ScreenPath

open Screen

variable {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
    {e : Fin 2 → V 4} {w : ℝ → Bool → Fin 2 → V 4 × V 4} {a b : ℝ}

lemma good (h : g.ScreenPath γ I) (ha : a ∈ I) : (g.cone (γ a).base).Good := by
  obtain ⟨U, hg, hm⟩ := h.regular
  exact hg.good _ (hm _ ha)

lemma exists_ONB' (h : g.ScreenPath γ I) (ha : a ∈ I) :
    ∃ e, ONB (g.mat (γ a).base) (γ a).vec e :=
  Screen.exists_ONB' (h.good ha) (h.null _ ha) (h.ne _ ha)

variable [ConnectAPI]

lemma jacSizes_eq_image [CurvatureAPI]
    (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I)
    (he : ONB (g.mat (γ a).base) (γ a).vec e)
    (hw : ∀ d i, g.IsJacPair γ I (fun t => w t d i))
    (hi : w a = cols e) (s : ℝ) :
    g.jacSizes γ I a b s =
      (fun x => size (g.mat (γ b).base) s (combine (w b) x)) '' coeffBall := by
  have sol (x) : g.IsJacPair γ I (fun t => combine (w t) x) :=
    h.geo.isJacPair_sum _ _ fun d =>
      h.geo.isJacPair_sum _ _ fun i => (hw d i).smul _
  apply Subset.antisymm
  · rintro _ ⟨z, hz, hn, hz₀, rfl⟩
    obtain ⟨x, hx, hzx⟩ := he.exists_coeff (h.good ha).toLorentz
      (h.null _ ha) (h.ne _ ha) hn hz₀
    rw [← hi] at hzx
    have hb' := hz.same (sol x) h ha hzx hb
    exact ⟨x, hx, hb'.symm.size_eq (h.good hb).isSymm (h.null _ hb)
      (hz.normal h ha hn hb) s⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, sol x, ?_⟩
    dsimp only
    rw [hi]
    exact ⟨he.combine_normal x, (he.mem_ball_iff x).mp hx, rfl⟩

lemma exists_cols [CurvatureAPI] (h : g.ScreenPath γ I) (ha : a ∈ I) :
    ∃ (e : Fin 2 → V 4) (w : ℝ → Bool → Fin 2 → V 4 × V 4),
      ONB (g.mat (γ a).base) (γ a).vec e ∧
      (∀ d i, g.IsJacPair γ I (fun t => w t d i)) ∧ w a = cols e := by
  obtain ⟨e, he⟩ := h.exists_ONB' ha
  choose w hw hi using fun d i => h.solve ha (cols e d i)
  exact ⟨e, fun t d i => w d i t, he, hw, funext fun d => funext (hi d)⟩

section continuity

variable {X : Type*} [TopologicalSpace X] {x : X → Bool → V 2}

omit [ConnectAPI] in
/-- Continuity of the quadratic form of a combination, from pairings. -/
private lemma continuous_bil_combination
    (G : X → Mat 4 4) (z : X → Bool → Fin 2 → V 4)
    (hz : ∀ d i e j, Continuous (fun p => bil (G p) (z p d i) (z p e j)))
    (hx : Continuous x) :
    Continuous (fun p => bil (G p)
      (∑ d, ∑ i, x p d i • z p d i)
      (∑ d, ∑ i, x p d i • z p d i)) := by
  have hc (d i) : Continuous (fun p => x p d i) :=
    (continuous_apply i).comp ((continuous_apply d).comp hx)
  simp only [bil_sum_left, bil_smul_left]
  simp only [bil_sum_right, bil_smul_right]
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun i _ =>
    (hc d i).mul (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun j _ =>
      (hc e j).mul (hz d i e j))

lemma continuous_size_combine {t s : X → ℝ} (h : g.ScreenPath γ I)
    (hw : ∀ d i, g.IsJacPair γ I (fun r => w r d i))
    (ht : Continuous t) (hm : ∀ p, t p ∈ I)
    (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun p =>
      size (g.mat (γ (t p)).base) (s p) (combine (w (t p)) (x p))) := by
  have h₁ (d i e j) :
      ContinuousOn (fun r => bil (g.mat (γ r).base) (w r d i).1 (w r e j).1) I :=
    fun r hr => ((hw d i r hr).1.hasDeriv_bil (hw e j r hr).1
      (h.metric₁ hr)).continuousWithinAt
  have h₂ (d i e j) :
      ContinuousOn (fun r => bil (g.mat (γ r).base) (w r d i).2 (w r e j).2) I :=
    fun r hr => ((hw d i r hr).2.hasDeriv_bil (hw e j r hr).2
      (h.metric₁ hr)).continuousWithinAt
  simp only [size, combine, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  let G := fun p => g.mat (γ (t p)).base
  have C₁ := continuous_bil_combination G (fun p d i => (w (t p) d i).1)
    (fun d i e j => (h₁ d i e j).comp_continuous ht hm) hx
  have C₂ := continuous_bil_combination G (fun p d i => (w (t p) d i).2)
    (fun d i e j => (h₂ d i e j).comp_continuous ht hm) hx
  exact (C₁.add ((hs.pow 2).mul C₂)).sqrt

end continuity

variable [CurvatureAPI]

lemma isGreatest (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
    IsGreatest (g.jacSizes γ I a b s) (g.jacNorm γ a b s) := by
  obtain ⟨e, w, he, hw, hi⟩ := h.exists_cols ha
  rw [h.jacNorm_eq_sSup ha hb, h.jacSizes_eq_image ha hb he hw hi]
  apply IsCompact.isGreatest_sSup _ (coeffBall_nonempty.image _)
  exact isCompact_coeffBall'.image (h.continuous_size_combine hw
    continuous_const (fun _ => hb) continuous_const continuous_id')

lemma continuousOn_jacNorm' (h : g.ScreenPath γ I) (ha : a ∈ I) :
    ContinuousOn (fun p => g.jacNorm γ a p.1 p.2) (I ×ˢ univ) := by
  obtain ⟨e, w, he, hw, hi⟩ := h.exists_cols ha
  let S := I ×ˢ (univ : Set ℝ)
  let f (p : S) := fun x => size (g.mat (γ p.val.1).base) p.val.2
    (combine (w p.val.1) x)
  rw [continuousOn_iff_continuous_domRestrict]
  have hf : Continuous (fun p : S × (Bool → V 2) => f p.1 p.2) :=
    h.continuous_size_combine hw continuous_fst.subtype_val.fst (fun p => p.1.prop.1)
      continuous_fst.subtype_val.snd continuous_snd
  refine (isCompact_coeffBall'.continuous_sSup (f := f) hf).congr ?_
  rintro ⟨⟨b, s⟩, hb⟩
  exact ((h.jacNorm_eq_sSup ha hb.1 s).trans
    (congrArg sSup (h.jacSizes_eq_image ha hb.1 he hw hi s))).symm

lemma size_le (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (s : ℝ)
    {z : ℝ → V 4 × V 4} (hz : g.IsJacPair γ I z)
    (hn : Screen.Normal (g.mat (γ a).base) (γ a).vec (z a)) :
    size (g.mat (γ b).base) s (z b) ≤
      g.jacNorm γ a b s * size (g.mat (γ a).base) 1 (z a) := by
  let r := size (g.mat (γ a).base) 1 (z a)
  refine ge_of_tendsto
    ((tendsto_const_nhds (x := g.jacNorm γ a b s)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi r) tendsto_id)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change r < t at ht
  have hp : 0 < t := lt_of_le_of_lt (size_nonneg ..) ht
  refine (inv_mul_le_iff₀' hp).mp ((h.isGreatest ha hb s).2 ?_)
  refine ⟨_, hz.smul t⁻¹, hn.smul t⁻¹, ?_, ?_⟩
  · rw [size_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
    exact ht.le
  · rw [size_smul, abs_of_pos (inv_pos.mpr hp)]

lemma jacNorm_pos' (h : g.ScreenPath γ I) (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
    0 < g.jacNorm γ a b s := by
  obtain ⟨e, he⟩ := h.exists_ONB' hb
  obtain ⟨z, hz, hzb⟩ := h.solve hb (e 0, 0)
  have hn : Screen.Normal (g.mat (γ b).base) (γ b).vec (z b) := by
    rw [hzb]
    exact ⟨he.1 _, bil_zero_right ..⟩
  have hs := h.size_le ha hb s hz (hz.normal h hb hn ha)
  rw [hzb, size] at hs
  dsimp only at hs
  rw [he.2, ite_eq_left rfl, bil_zero_left, mul_zero, add_zero, Real.sqrt_one] at hs
  exact pos_of_mul_pos_left (one_pos.trans_le hs) (size_nonneg ..)

lemma jacNorm_mul' (h : g.ScreenPath γ I) {c : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (s : ℝ) :
    g.jacNorm γ a c s ≤ g.jacNorm γ a b 1 * g.jacNorm γ b c s := by
  obtain ⟨z, hz, hn, hi, he⟩ := (h.isGreatest ha hc s).1
  rw [← he, mul_comm]
  exact (h.size_le hb hc s hz (hz.normal h ha hn hb)).trans
    (mul_le_mul_of_nonneg_left ((h.isGreatest ha hb 1).2 ⟨z, hz, hn, hi, rfl⟩)
      (h.jacNorm_pos' hb hc s).le)

end Lor.ScreenPath

/-! ## Flat tide

If the screen tidal curvature vanishes everywhere, then on screen the
Jacobi equation has affine-linear solutions in parallel frames. We
implement this by showing the norm-squared of `J+(b−t)K` is constant.
-/

namespace Coord.FlatTide

variable {g : V 4 → Mat 4 4} {x v : V 4}

lemma smul' (h : FlatTide g x v) (r : ℝ) : FlatTide g x (r • v) := by
  intro w hw
  rw [bil_smul_left] at hw
  rw [riemannApply_linear1.map_smul, riemannApply_linear3.map_smul]
  rcases mul_eq_zero.mp hw with hr | hw'
  · rw [hr, zero_smul]
  · rw [h w hw', smul_zero, smul_zero]

lemma polar [CurvatureAPI] (h : FlatTide g x v) (hg : IsMetricAt 2 g x)
    {u w : V 4} (hu : bil (g x) v u = 0) (hw : bil (g x) v w = 0) :
    bil (g x) u ((flat 4).riemannOp g x v v w) = 0 := by
  rw [Mfd.riemannOp_flat, bil_riemannOp, hg.riemannApply_skew_left, neg_eq_zero]
  have hs := h (u + w) (by rw [bil_add_right, hu, hw, zero_add])
  rw [riemannApply_linear2.map_add, riemannApply_linear4.map_add,
    riemannApply_linear4.map_add, h u hu, h w hw] at hs
  rarith [hs, hg.riemannApply_swap v w v u]

end Coord.FlatTide
namespace Lor.ScreenPath

open Screen

variable {g : Lor (flat 4)} {γ : ℝ → Tangent (flat 4)} {I : Set ℝ}

/-- Exact formula for final size when the screen tidal curvature vanishes. -/
lemma size_flatTide [ConnectAPI] [CurvatureAPI]
    (h : g.ScreenPath γ I)
    (ht : ∀ t ∈ I, Coord.FlatTide g.mat (γ t).base (γ t).vec)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {w : ℝ → V 4 × V 4} (hw : g.IsJacPair γ I w)
    (hn : Screen.Normal (g.mat (γ a).base) (γ a).vec (w a)) (s : ℝ) :
    size (g.mat (γ b).base) s (w b) =
      size (g.mat (γ a).base) s ((w a).1 + (b - a) • (w a).2, (w a).2) := by
  let G := fun t => g.mat (γ t).base
  let R := fun t => (flat 4).riemannOp g.mat (γ t).base (γ t).vec (γ t).vec (w t).1
  have n (t) (htI : t ∈ I) := hw.normal h ha hn htI
  have polar (t) (htI : t ∈ I) (u) (hu : bil (G t) (γ t).vec u = 0) :
      bil (G t) u (R t) = 0 :=
    (ht t htI).polar (Mfd.isMetricAt_flat_iff.mp (h.metric htI)) hu (n t htI).1
  have const {z y : ℝ → V 4}
      (dz : ∀ t ∈ I, (flat 4).HasCovWithinAt g.mat (fun r => (γ r).base)
        z (γ t).vec (y t) I t)
      (hz : ∀ t ∈ I, bil (G t) (z t) (y t) = 0) :
      bil (G b) (z b) (z b) = bil (G a) (z a) (z a) := by
    refine constancy h.ord (f := fun t => bil (G t) (z t) (z t)) ?_ ha hb
    intro t htI
    have d := (dz t htI).hasDeriv_bil (dz t htI) (h.metric₁ htI)
    rw [bil_comm (h.good htI).isSymm (y t) (z t), hz t htI, add_zero] at d
    exact d
  have kk := const (z := fun t => (w t).2) (y := R) (fun t h => (hw t h).2)
    (fun t h => polar t h _ (n t h).2)
  let z := fun t => (w t).1 + (b - t) • (w t).2
  have jj : bil (G b) (z b) (z b) = bil (G a) (z a) (z a) := by
    refine const (y := fun t => (b - t) • R t) ?_ ?_
    · intro t htI
      have d := (hw t htI).1.add ((hw t htI).2.smul
        ((hasDerivAt_id' t).const_sub b).hasDerivWithinAt)
      rw [neg_one_smul, add_neg_cancel_left] at d
      exact d
    · intro t htI
      have hz : bil (G t) (γ t).vec (z t) = 0 := by
        rw [show z t = _ + _ from rfl, bil_add_right, bil_smul_right,
          (n t htI).1, (n t htI).2, mul_zero, add_zero]
      rw [bil_smul_right, polar t htI _ hz, mul_zero]
  rw [show z b = (w b).1 by simp [z]] at jj
  rw [size, jj, kk]
  rfl

private lemma size_shear_bound {G : Mat 4 4} {v : V 4}
    (hg : Lorentz G) (hv : bil G v v = 0) (hv0 : v ≠ 0)
    {w : V 4 × V 4} (hn : Screen.Normal G v w) (hi : size G 1 w ≤ 1) (r s : ℝ) :
    size G s (w.1 + r • w.2, w.2) ≤ 2 * (1 + |r| + |s|) := by
  rw [size, Real.sqrt_le_one, one_pow, one_mul] at hi
  rw [size, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h₁ : bil G w.1 w.1 ≤ 1 := by
    rarith [hi, hg.perp_nonneg' hv.le hv0 hn.2]
  have h₂ : bil G w.2 w.2 ≤ 1 := by
    rarith [hi, hg.perp_nonneg' hv.le hv0 hn.1]
  have hw : bil G v (w.1 - r • w.2) = 0 := by
    rw [bil_sub_right, bil_smul_right, hn.1, hn.2, mul_zero, sub_self]
  have hn' := hg.perp_nonneg' hv.le hv0 hw
  rw [bil_sub_self hg.isSymm, bil_smul_smul] at hn'
  dsimp only
  rw [bil_add_self hg.isSymm, bil_smul_smul]
  rarith [hn', h₁, sq_nonneg r * h₂, sq_nonneg s * h₂, sq_abs r, sq_abs s,
    sq_nonneg r, sq_nonneg s, abs_nonneg r, abs_nonneg s, abs_nonneg r * abs_nonneg s]

lemma jacNorm_flatTide' [ConnectAPI] [CurvatureAPI] {a b : ℝ}
    (h : g.ScreenPath γ I)
    (ht : ∀ t ∈ I, Coord.FlatTide g.mat (γ t).base (γ t).vec)
    (ha : a ∈ I) (hb : b ∈ I) (s : ℝ) :
    1 ≤ g.jacNorm γ a b s ∧ g.jacNorm γ a b s ≤ 2 * (1 + |b - a| + |s|) := by
  constructor
  · obtain ⟨e, he⟩ := h.exists_ONB' ha
    obtain ⟨z, hz, hi⟩ := h.solve ha (e 0, 0)
    have hn : Screen.Normal (g.mat (γ a).base) (γ a).vec (z a) := by
      rw [hi]
      exact ⟨he.1 _, bil_zero_right ..⟩
    have hs (u : ℝ) : size (g.mat (γ a).base) u (e 0, 0) = 1 := by
      simp only [size, he.2, ite_eq_left, bil_zero_right, mul_zero, add_zero, Real.sqrt_one]
    refine (h.isGreatest ha hb s).2 ⟨z, hz, hn, by rw [hi, hs], ?_⟩
    rw [h.size_flatTide ht ha hb hz hn, hi]
    simpa only [smul_zero, add_zero] using hs s
  · obtain ⟨w, hw, hn, hi, he⟩ := (h.isGreatest ha hb s).1
    rw [← he, h.size_flatTide ht ha hb hw hn]
    exact size_shear_bound (h.good ha).toLorentz (h.null _ ha) (h.ne _ ha) hn hi _ _

end Lor.ScreenPath

namespace Screen

theorem makeAPI [ConnectAPI] [CurvatureAPI] : API where
  jacNorm_congr g _ _ _ _ _ he := g.jacNorm_congr' he
  jacNorm_shift := Lor.jacNorm_shift'
  jacNorm_pos := Lor.ScreenPath.jacNorm_pos'
  jacNorm_mul h ha hb hc := h.jacNorm_mul' ha hb hc
  continuousOn_jacNorm := Lor.ScreenPath.continuousOn_jacNorm'
  jacNorm_homothety h ha hb hc he :=
    Lor.jacNorm_homothety' hc fun t ht => he t (h.ord.uIcc_subset ha hb ht)
  jacNorm_map hf _ hg' _ _ _ _ := hf.jacNorm_map' hg'
  smul := Coord.FlatTide.smul'
  jacNorm_flatTide := Lor.ScreenPath.jacNorm_flatTide'
  exists_jacPair := Lor.ScreenPath.solve
  exists_ONB := Lor.ScreenPath.exists_ONB'
  isCompact_coeffBall := isCompact_coeffBall'
  jacNorm_isGreatest h ha hb he hw hi s := by
    rw [← h.jacSizes_eq_image ha hb he hw (funext fun d => funext (hi d))]
    exact h.isGreatest ha hb s
  isJacPair_flat_iff h := h.isJacPair_iff_jacMat

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Screen.makeAPI

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
