module

public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Moser
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Ambient extension of volume embeddings

This is a qualitative version of the transfer argument in Paper I,
“Transport of densities with a prescribed boundary collar” and
“Volume-preserving transfers between placements”.
All sets are subsets of ordinary Euclidean space.

* On a convex compact source, any Gevrey volume embedding extends to a
  global Gevrey volume motion. The motion can be supported in any connected
  open workspace containing the source and its image.
* For other compact sources we require that deleting the source leaves
  the workspace connected
  and that an ordinary (not necessarily volume preserving) isotopy is given.
* Compact families of data admit **uniform bounds**, without a continuous choice.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

public section

open Set Function Filter _root_.MeasureTheory
open scoped Topology

namespace AmbientExtension.Ambient

open scoped FastVector

/-!
## Extension in a parameter family

Make the extension of `Shape` volume preserving by precomposition using
`prescribe`: solve for the family of Jacobians, relatively at final time.
This all works locally in the parameter. On compact sets we obtain uniform
bounds by finite patching.
-/

section

variable {U K : Set R3}

theorem IsDiff.integral_detD_sub {f : R3 → R3} (h : IsDiff f)
    {S} (hS : IsCompact S) (hs : EqOn f id Sᶜ) :
    ∫ x, detD f x - 1 = 0 := by
  have hi : f '' S = S := by
    rw [← compl_inj_iff, ← image_compl_eq h.bij, hs.image_eq, image_id]
  have hc : Continuous (detD f) := continuous_iff_continuousAt.mpr fun x =>
    (GevreyAt.det (h.gev x).fderiv_right).continuousAt
  have hj : ∫ x in S, detD f x = ∫ _x in S, (1 : ℝ) := by
    have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
      (fun x _ => (h.gev x).hasFDerivAt.hasFDerivWithinAt) h.bij.injective.injOn
      (fun _ => (1 : ℝ))
    have abs_det (x) : |(fderiv ℝ f x).det| = detD f x := abs_of_pos (h.pos x)
    simpa only [hi, abs_det, smul_eq_mul, mul_one] using he.symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S),
    integral_sub (hc.continuousOn.integrableOn_compact hS)
      (continuous_const.continuousOn.integrableOn_compact hS), hj, sub_self]
  intro x hx
  rw [detD_congr (hs.eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx)), detD_id, sub_self]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Correct a whole family, not changing parameters where it is already identity.
For selected parameters with unit Jacobian near `K`, do not change the map there. -/
theorem Family.correct {D : P → R3 → R3} (h : Family U D)
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : IsClosed K) (hc' : IsConnected (U \ K))
    {T B : Set P} (hT : IsCompact T) (ht : ∀ p ∉ T, D p = id)
    (hnear : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ B, detD (D p) x = 1) :
    ∃ E, Family U E ∧ (∀ p x, detD (E p) x = 1) ∧ (∀ p, D p = id → E p = id) ∧
      ∀ p ∈ B, E p =ᶠ[𝓝ˢ K] D p := by
  let A := {p | D p ≠ id}
  have hA : A ⊆ T := fun p hp => by_contra fun h => hp (ht p h)
  obtain ⟨S, hS, hSU, hs⟩ := h.supp
  have hg : Test A U (fun p x => detD (D p) x - 1) := by
    refine ⟨fun q => (gevreyAt_detD (h.joint q)).sub gevreyAt_const, fun p hp x => ?_, S, hS, hSU, ?_⟩
    · rw [show D p = id from not_not.mp hp, detD_id, sub_self]
    · intro p x hx
      by_contra he
      apply hx
      dsimp only
      rw [detD_congr ((hs p).eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds he)),
        detD_id, sub_self]
  obtain ⟨ψ, hψ, hj, hid, hn⟩ := prescribe hU hc hK hc' hT hA
    (fun p => (h.diff p).pos) hg (fun p => (h.diff p).integral_detD_sub hS (hs p)) hnear
  have hfix (p x) (he : ψ p x = x) : invFun (ψ p) x = x :=
    (congrArg (invFun _) he.symm).trans ((hψ.diff p).left x)
  refine ⟨_, h.comp hψ.inv, fun p y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [detD_comp ((h.diff p).gev _) ((hψ.inv.diff p).gev _), ← hj,
      ← detD_comp ((hψ.diff p).gev _) ((hψ.inv.diff p).gev _),
      show ψ p ∘ invFun (ψ p) = id from funext (hψ.diff p).right, detD_id]
  · rw [hp]
    exact funext fun x => hfix p x (congrFun (hid p (fun ha => ha hp)) x)
  · exact hn.mono fun x hx => congrArg (D p) (hfix p x (hx p hp))

/-- Uniform solutions on a parameter set. -/
@[expose] def Patch (K U : Set R3) (F : P → R3 → R3) (A : Set P) : Prop :=
  ∃ S, IsCompact S ∧ S ⊆ U ∧ ∃ B, 1 ≤ B ∧ ∀ p ∈ A, ∃ M : Motion,
    M.IsMove ∧ M.IsGevrey ∧ M.SupportedIn S ∧ M.Bound B ∧ M 1 =ᶠ[𝓝ˢ K] F p

variable {F : P → R3 → R3} {A : Set P}

theorem patch_of_volume_family {D : P × ℝ → R3 → R3} (h : Family U D)
    (hj : ∀ z x, detD (D z) x = 1) (hid : ∀ p, D (p, 0) = id)
    {V} (hV : IsCompact V) (hA : A ⊆ V)
    (he : ∀ p ∈ A, D (p, 1) =ᶠ[𝓝ˢ K] F p) :
    Patch K U F A := by
  let φ := Real.smoothTransition
  let f := fun p (z : ℝ × R3) => D (p, φ z.1) z.2
  let g := fun p (z : ℝ × R3) => invFun (D (p, φ z.1)) z.2
  have gs : LocallyGevrey (fun q : P × ℝ × R3 => ((q.1, φ q.2.1), q.2.2)) :=
    fun _ => (gevreyAt_fst.prodMk gevreyAt_snd.fst.smoothTransition).prodMk gevreyAt_snd.snd
  have gf : LocallyGevrey (uncurry f) := h.joint.comp gs
  have gg : LocallyGevrey (uncurry g) := h.inv.joint.comp gs
  obtain ⟨S, hS, hSU, hs⟩ := h.supp
  obtain ⟨B, hB, hb⟩ := (Motion.eventually_family_bound hV hS gf.gOn gg.gOn).exists
  refine ⟨S, hS, hSU, B, hB, fun p hp => ?_⟩
  have gfp : LocallyGevrey (f p) := fun z =>
    ((gevreyAt_const (c := p)).prodMk gevreyAt_id).post (gf (p, z))
  have ggp : LocallyGevrey (g p) := fun z =>
    ((gevreyAt_const (c := p)).prodMk gevreyAt_id).post (gg (p, z))
  let M : Motion := {
    toFun := fun t => D (p, φ t)
    invFun := fun t => invFun (D (p, φ t))
    left_inv := fun _ => (h.diff _).left
    right_inv := fun _ => (h.diff _).right
    smooth := gfp.contDiff
    smooth_inv := ggp.contDiff
    det := fun _ => hj _
  }
  have hend (t) (ht : 1 ≤ t) : M t = D (p, 1) :=
    congrArg (fun z => D (p, z)) (Real.smoothTransition.one_of_one_le ht)
  have hm : M.IsMove := ⟨fun _ ht =>
    (congrArg (fun z => D (p, z)) (Real.smoothTransition.zero_of_nonpos ht)).trans (hid p),
    fun t ht => (hend t ht).trans (hend 1 le_rfl).symm⟩
  have hs : M.SupportedIn S := fun _ _ hx => hs _ hx
  exact ⟨M, hm, gfp, hs, hb _ (hA hp) M hm hs rfl rfl, (hend 1 le_rfl).symm ▸ he p hp⟩

theorem patch_of_family
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : IsClosed K) (hc' : IsConnected (U \ K))
    {D : P × ℝ → R3 → R3} (h : Family U D) (hid : ∀ p, D (p, 0) = id)
    {V} (hV : IsCompact V) (hA : A ⊆ V)
    (he : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ A, D (p, 1) x = F p x)
    (hj : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ A, detD (F p) x = 1) :
    Patch K U F A := by
  -- Turn off the map at large parameter/time to give the correction compact input.
  obtain ⟨χ, hχ, hcompact, -, -, heχ⟩ := exists_gev_cutoff
    (hV.prod (isCompact_singleton (x := (1 : ℝ)))) isOpen_univ (subset_univ _)
  let D' := D ∘ (fun q => (q.1, χ q * q.2))
  have h' : Family U D' := h.pull (fun q => gevreyAt_fst.prodMk ((hχ q).mul gevreyAt_snd))
  have he' : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ A, D' (p, 1) x = F p x := he.mono fun x hx p hp => by
    simpa [D', heχ.self_of_nhdsSet (p, 1) ⟨hA hp, rfl⟩] using hx p hp
  have ht (z) (hz : z ∉ tsupport χ) : D' z = id := by
    simp [D', image_eq_zero_of_notMem_tsupport hz, hid]
  have hn : ∀ᶠ x in 𝓝ˢ K, ∀ z ∈ A ×ˢ {(1 : ℝ)}, detD (D' z) x = 1 := by
    filter_upwards [he'.eventually_nhdsSet, hj] with x hx hj
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    obtain rfl : t = 1 := ht
    exact (detD_congr (hx.mono fun _ hy => hy p hp)).trans (hj p hp)
  obtain ⟨E, hE, ej, ei, en⟩ := h'.correct hU hc hK hc' hcompact ht hn
  refine patch_of_volume_family hE ej (fun p => ei _ ?_) hV hA ?_
  · simp [D', hid]
  exact fun p hp => (en (p, 1) ⟨hp, rfl⟩).trans (he'.mono fun _ hx => hx p hp)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem Patch.union {A'} (h : Patch K U F A) (h' : Patch K U F A') :
    Patch K U F (A ∪ A') := by
  obtain ⟨S, hS, hSU, B, hB, h⟩ := h
  obtain ⟨S', hS', hSU', B', hB', h'⟩ := h'
  refine ⟨_, hS.union hS', union_subset hSU hSU', max B B', le_max_of_le_left hB, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨M, hm, hg, hs, hb, he⟩ := h p hp
    exact ⟨M, hm, hg, hs.mono subset_union_left, hb.mono (le_max_left ..), he⟩
  · obtain ⟨M, hm, hg, hs, hb, he⟩ := h' p hp
    exact ⟨M, hm, hg, hs.mono subset_union_right, hb.mono (le_max_right ..), he⟩

theorem extend_family
    (hA : IsCompact A) (hK : IsCompact K)
    (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U) (hc' : IsPreconnected (U \ K))
    (hF : GevreyOn (uncurry F) (A ×ˢ K))
    (hr : ∀ p ∈ A, Regular K U (F p))
    (hd : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ A, (fderiv ℝ (F p) x).det = 1)
    (hiso : ∀ p ∈ A, Deform K U id (F p)) :
    Patch K U F A := by
  rcases K.eq_empty_or_nonempty with he | hne
  · subst K
    exact patch_of_volume_family Family.refl (fun _ x => detD_id x)
      (fun _ => rfl) hA .rfl (by simp [EventuallyEq])
  have hcK : IsConnected (U \ K) := by
    refine ⟨?_, hc'⟩
    by_contra h
    have he : K = U := Subset.antisymm hsub fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩
    have hall := IsClopen.eq_univ ⟨hK.isClosed, he.symm ▸ hU⟩ hne
    exact hK.ne_univ hall
  refine hA.induction_on ⟨∅, isCompact_empty, empty_subset _, 1, le_rfl, by simp⟩
    ?_ (fun _ _ => Patch.union) ?_
  · rintro _ _ h ⟨S, hS, hSU, B, hB, he⟩
    exact ⟨S, hS, hSU, B, hB, fun p hp => he p (h hp)⟩
  intro p hp
  obtain ⟨D, h, hid, T, hT, he⟩ := ordinary_family hK hU
    (fun x hx => hF (p, x) ⟨hp, hx⟩) (hr p hp) (hiso p hp)
  let W := {q | EqOn (D (q, 1)) (F q) T} ∩ A
  refine ⟨W, inter_mem (mem_nhdsWithin_of_mem_nhds he) self_mem_nhdsWithin,
    patch_of_family hU hc hK.isClosed hcK h hid hA inter_subset_right ?_ ?_⟩
  · exact mem_of_superset hT (fun _ hx _ hq => hq.1 hx)
  · exact hd.mono fun _ hx _ hq => hx _ hq.2

end

section

theorem convex_topology {K U : Set R3} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U) :
    IsPreconnected (U \ K) ∧ ∀ f, Regular K U f → Deform K U id f := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨by simpa, fun _ _ => .near (by simp [EventuallyEq])⟩
  · exact (shrinks_convex hK hconv hp).point hp hK hU hc hsub

variable {K U : Set R3} {f : R3 → R3}

theorem extend_family_convex {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {A : Set P} {F : P → R3 → R3}
    (hA : IsCompact A) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U)
    (hF : GevreyOn (Function.uncurry F) (A ×ˢ K))
    (hi : ∀ p ∈ A, InjOn (F p) K)
    (hm : ∀ p ∈ A, MapsTo (F p) K U)
    (hd : ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ A, (fderiv ℝ (F p) x).det = 1) :
    ∃ S, IsCompact S ∧ S ⊆ U ∧ ∃ B, 1 ≤ B ∧ ∀ p ∈ A, ∃ M : Motion,
      M.IsMove ∧ M.IsGevrey ∧ M.SupportedIn S ∧ M.Bound B ∧ M 1 =ᶠ[𝓝ˢ K] F p := by
  have hr (p) (hp : p ∈ A) : Regular K U (F p) := {
    gev x hx := (gevreyAt_const.prodMk gevreyAt_id).post (hF (p, x) ⟨hp, hx⟩)
    det x hx := (hd.self_of_nhdsSet x hx p hp).symm ▸ one_pos
    inj := hi p hp
    maps := hm p hp
  }
  obtain ⟨hc', hiso⟩ := convex_topology hK hconv hU hc hsub
  exact extend_family hA hK hU hc hsub hc' hF hr hd (fun p hp => hiso _ (hr p hp))

theorem extend_single (hK : IsCompact K)
    (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U) (hc' : IsPreconnected (U \ K))
    (hr : Regular K U f)
    (hd : ∀ᶠ x in 𝓝ˢ K, (fderiv ℝ f x).det = 1)
    (hiso : Deform K U id f) : Realizable K U f := by
  obtain ⟨S, hS, hSU, _, -, h⟩ := extend_family (F := fun _ : ℝ => f)
    (isCompact_singleton (x := (0 : ℝ))) hK hU hc hsub hc'
    (fun _ hx => gevreyAt_snd.post (hr.gev _ hx.2)) (fun _ _ => hr)
    (hd.mono fun _ hx _ _ => hx) (fun _ _ => hiso)
  obtain ⟨M, hm, hg, hs, -, he⟩ := h 0 rfl
  exact ⟨M, hm, hg, ⟨S, hS, hSU, hs⟩, he⟩

theorem extend_convex (hK : IsCompact K) (hconv : Convex ℝ K)
    (hU : IsOpen U) (hc : IsPreconnected U) (hsub : K ⊆ U)
    (hg : GevreyOn f K) (hi : InjOn f K) (hm : MapsTo f K U)
    (hd : ∀ᶠ x in 𝓝ˢ K, (fderiv ℝ f x).det = 1) :
    Realizable K U f := by
  have hr : Regular K U f := ⟨hg, fun x hx => (hd.self_of_nhdsSet x hx).symm ▸ one_pos, hi, hm⟩
  obtain ⟨hc', hiso⟩ := convex_topology hK hconv hU hc hsub
  exact extend_single hK hU hc hsub hc' hr hd (hiso f hr)

end

/-!
## Post-correction of volume on part of an embedding

`correct_local` patches the volume of an embedding by postcomposition,
on a bounded connected open set where change is allowed.
See Paper I "Transport of densities with a prescribed boundary collar".
-/

variable {K U : Set R3} {ρ : R3 → ℝ}

private theorem integral_inner (hU : IsOpen U) (h : IntegrableOn ρ U volume)
    {b : ℝ} (hb : b < ∫ x in U, ρ x) :
    ∃ S, IsCompact S ∧ S ⊆ U ∧ b < ∫ x in S, ρ x := by
  have := hU.locallyCompactSpace
  let s (n : ℕ) := Subtype.val '' compactCovering U n
  have hs n : IsCompact (s n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have he : ⋃ n, s n = U := by
    unfold s
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_val]
  have hm : Monotone s := fun _ _ h => image_mono (compactCovering_subset U h)
  have ht := tendsto_setIntegral_of_monotone (fun n => (hs n).measurableSet) hm (he.symm ▸ h)
  rw [he] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hb)).exists
  exact ⟨_, hs n, (subset_iUnion s n).trans_eq he, hn⟩

/-- First extend a positive density without normalizing the integral. -/
private theorem extension (hU : IsOpen U) (hK : IsCompact K)
    (hg : GevreyOn ρ K) (hp : ∀ x ∈ K, 0 < ρ x)
    (he : ∀ x ∈ K, x ∉ U → ∀ᶠ y in 𝓝 x, ρ y = 1) :
    ∃ g, LocallyGevrey g ∧ (∀ x, 0 < g x) ∧ g =ᶠ[𝓝ˢ K] ρ ∧
      ∃ S, IsCompact S ∧ S ⊆ U ∧ ∀ x ∉ S, g x = 1 := by
  let W := {x | GevreyAt ρ x ∧ 0 < ρ x}
  let V := {x | ρ x = 1}
  have hw : K ⊆ interior W := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      ((hg x hx).eventually.and ((hg x hx).continuousAt.eventually (lt_mem_nhds (hp x hx))))
  have hs : K \ interior V ⊆ U ∩ interior W := fun x hx =>
    ⟨by_contra fun h => hx.2 (mem_interior_iff_mem_nhds.mpr (he x hx.1 h)), hw hx.1⟩
  obtain ⟨f, hf, hfc, hfs, hfb, hfe⟩ := exists_gev_cutoff (hK.diff isOpen_interior)
    (hU.inter isOpen_interior) hs
  let g x := (1 - f x) • (1 : ℝ) + f x • ρ x
  have hw' : tsupport f ⊆ W := hfs.trans (inter_subset_right.trans interior_subset)
  have hz x (hx : x ∉ tsupport f) : g x = 1 := by simp [g, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨g, fun x => ?_, fun x => ?_, ?_, _, hfc, hfs.trans inter_subset_left, hz⟩
  · by_cases hx : x ∈ tsupport f
    · exact ((gevreyAt_const.sub (hf x)).smul gevreyAt_const).add ((hf x).smul (hw' hx).1)
    · exact gevreyAt_const.congr (((isClosed_tsupport f).isOpen_compl.eventually_mem hx).mono hz)
  · by_cases hx : x ∈ tsupport f
    · exact convex_Ioi (0 : ℝ) (mem_Ioi.mpr one_pos) (hw' hx).2
        (sub_nonneg.mpr (hfb x).2) (hfb x).1 (by simp)
    · simp [hz x hx]
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    by_cases hv : x ∈ interior V
    · have : ∀ᶠ y in 𝓝 x, ρ y = 1 := mem_interior_iff_mem_nhds.mp hv
      exact this.mono fun y hy => by simp [g, hy]
    · exact (eventually_nhdsSet_iff_forall.mp hfe x ⟨hx, hv⟩).mono fun y hy => by simp [g, hy]

/-- Prescribe the determinant near K by a diffeomorphism supported in U. -/
theorem prescribe_near (hU : IsOpen U) (hb : IsCompact (closure U))
    (hc : IsPreconnected U) (hK : IsCompact K) (hne : (U \ K).Nonempty)
    (hg : GevreyOn ρ K) (hp : ∀ x ∈ K, 0 < ρ x)
    (he : ∀ x ∈ K, x ∉ U → ∀ᶠ y in 𝓝 x, ρ y = 1)
    (hi : (∫ x in U ∩ K, ρ x) < volume.real U) :
    ∃ D, IsDiff D ∧ detD D =ᶠ[𝓝ˢ K] ρ ∧
      ∃ S, IsCompact S ∧ S ⊆ U ∧ EqOn D id Sᶜ := by
  obtain ⟨g, hg, hp, he, T, hT, hTU, hs⟩ := extension hU hK hg hp he
  -- g has all the desired properties except the integral; we must remove
  -- a units of mass, preserving positivity.
  let a := (∫ x in U, g x) - volume.real U
  have hint {f : R3 → ℝ} (h : LocallyGevrey f) : IntegrableOn f U volume :=
    (h.continuous.continuousOn.integrableOn_compact hb).mono_set subset_closure
  have hint' : IntegrableOn g (U \ K) volume := (hint hg).mono_set sdiff_subset
  have ho := hU.sdiff hK.isClosed
  have hm := hU.measurableSet.inter hK.measurableSet
  have ha : max 0 a < ∫ x in U \ K, g x := by
    rw [max_lt_iff]
    constructor
    · rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hint',
        show support g = univ from eq_univ_of_forall (fun x => (hp x).ne'),
        Measure.restrict_apply_univ]
      exact ho.measure_pos _ hne
    · rw [show U \ K = U \ (U ∩ K) by ext; simp,
        setIntegral_sdiff hm (hint hg) inter_subset_left]
      refine sub_lt_sub_left ?_ _
      rwa [setIntegral_congr_fun hm (fun x hx => he.self_of_nhdsSet hx.2)]
  -- Take a large cutoff f, so the integral d of fg is strictly bigger than
  -- both 0 and a. Then g - (a/d)fg works.
  obtain ⟨S, hS, hSU, hi⟩ := integral_inner ho hint' ha
  obtain ⟨f, hf, hfc, hfs, hfb, hfe⟩ := exists_gev_cutoff hS ho hSU
  let q x := f x * g x
  have hq : LocallyGevrey q := fun x => (hf x).mul (hg x)
  let d := ∫ x in U, q x
  have hd : max 0 a < d := by
    have he : EqOn g q S := by
      intro x hx
      simp [q, hfe.self_of_nhdsSet x hx]
    rw [setIntegral_congr_fun hS.measurableSet he] at hi
    exact hi.trans_le (setIntegral_mono_set (hint hq)
      (.of_forall fun x => mul_nonneg (hfb x).1 (hp x).le)
      (.of_forall (hSU.trans sdiff_subset)))
  obtain ⟨hd, hlt⟩ := max_lt_iff.mp hd
  let c := a / d
  let w x := g x - c * q x
  have hw : LocallyGevrey w := fun x => (hg x).sub (gevreyAt_const.mul (hq x))
  have hw' x : 0 < w x := by
    have hc : c < 1 := (div_lt_one hd).mpr hlt
    have hcf : c * f x < 1 := by
      rcases le_total 0 c with h | h
      · exact (mul_le_of_le_one_right h (hfb x).2).trans_lt hc
      · exact (mul_nonpos_of_nonpos_of_nonneg h (hfb x).1).trans_lt one_pos
    exact sub_pos.mpr (by
      unfold q
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (hp x) hcf)
  have hz x (hx : x ∉ tsupport f) : w x = g x := by
    simp [w, q, image_eq_zero_of_notMem_tsupport hx]
  have hs' x (hx : x ∉ T ∪ tsupport f) : w x = 1 :=
    (hz x (fun h => hx (.inr h))).trans (hs x (fun h => hx (.inl h)))
  have hsu := union_subset hTU (hfs.trans sdiff_subset)
  have hw0 : (∫ x, w x - 1) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x (hx : x ∉ U) => sub_eq_zero.mpr (hs' x (mt (@hsu x) hx))),
      integral_sub (hint hw) (hint fun _ => gevreyAt_const), setIntegral_const]
    unfold w
    rw [integral_sub (hint hg) (hint fun x => gevreyAt_const.mul (hq x)), integral_const_mul,
      show c * d = a from div_mul_cancel₀ _ hd.ne']
    simp [a]
  obtain ⟨D, hD, hj, hS⟩ := prescribe_single hU ⟨hne.mono sdiff_subset, hc⟩ hw' hw
    (hT.union hfc) hsu hs' hw0
  refine ⟨D, hD, EventuallyEq.trans ?_ he, hS⟩
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhdsSet.mpr
    (show K ⊆ _ from fun _ hx h => (hfs h).2 hx)]
  exact fun x hx => (hj x).trans (hz x hx)

/-- Given an embedding with the correct Jacobian near points mapping outside U,
normalize its Jacobian everywhere near K by postcomposition within U.

A simple sufficient condition for the mass budget: even the full desired mass
is strictly less than that of U; and U has some space outside the image.
-/
theorem correct_local {f : R3 → R3} {d : ℝ}
    (hK : IsCompact K) (hf : Regular K univ f)
    (hU : IsOpen U) (hb : IsCompact (closure U)) (hc : IsPreconnected U)
    (hne : (U \ (f '' K)).Nonempty) (hd : 0 < d)
    (hvol : volume.real K * d < volume.real U)
    (he : ∀ x ∈ K, f x ∉ U → ∀ᶠ z in 𝓝 x, detD f z = d) :
    ∃ D, IsDiff D ∧ (∀ᶠ x in 𝓝ˢ K, detD (D ∘ f) x = d) ∧
      ∃ S, IsCompact S ∧ S ⊆ U ∧ EqOn D id Sᶜ := by
  obtain ⟨V, hV, hKV, h⟩ := hf.collar hK isOpen_univ
  let ρ y := d / detD f (invFunOn f V y)
  have hp x (hx : x ∈ V) : 0 < detD f x := h.det x hx
  have hρ x (hx : x ∈ V) : ρ (f x) = d / detD f x := by
    unfold ρ
    rw [h.inj.leftInvOn_invFunOn hx]
  have hg : GevreyOn ρ (f '' K) := by
    intro y hy
    have hy' := image_mono (f := f) hKV hy
    have hm := invFunOn_mem hy'
    exact gevreyAt_const.div ((h.inv_gev hV _ hy').post (GevreyAt.det (h.gev _ hm).fderiv_right))
      (hp _ hm).ne'
  have hp' : ∀ y ∈ f '' K, 0 < ρ y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hρ _ (hKV hx)]
    exact div_pos hd (hp _ (hKV hx))
  have he' : ∀ y ∈ f '' K, y ∉ U → ∀ᶠ z in 𝓝 y, ρ z = 1 := by
    rintro _ ⟨x, hx, rfl⟩ hu
    rw [← (hf.gev x hx).map_nhds (hf.inv_det hx), eventually_map]
    filter_upwards [hV.eventually_mem (hKV hx), he x hx hu] with z hz he
    rw [hρ z hz, he, div_self hd.ne']
  have him := hK.image_of_continuousOn hf.gev.continuousOn
  have hi : (∫ y in U ∩ (f '' K), ρ y) < volume.real U := by
    refine (setIntegral_mono_set (hg.continuousOn.integrableOn_compact him)
      ((ae_restrict_mem him.measurableSet).mono fun y hy => (hp' y hy).le)
      (.of_forall inter_subset_right)).trans_lt ?_
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
      (fun x hx => (hf.gev x hx).hasFDerivAt.hasFDerivWithinAt) hf.inj]
    have he : EqOn (fun x => |(fderiv ℝ f x).det| • ρ (f x)) (fun _ => d) K := by
      intro x hx
      change |detD f x| * _ = d
      rw [abs_of_pos (hp x (hKV hx)), hρ x (hKV hx), mul_div_cancel₀ _ (hp x (hKV hx)).ne']
    rw [setIntegral_congr_fun hK.measurableSet he, setIntegral_const]
    exact hvol
  obtain ⟨D, hD, hj, hs⟩ := prescribe_near hU hb hc him hne hg hp' he' hi
  refine ⟨D, hD, eventually_nhdsSet_iff_forall.mpr fun x hx => ?_, hs⟩
  filter_upwards [hV.eventually_mem (hKV hx), (hf.gev x hx).continuousAt.eventually
    (eventually_nhdsSet_iff_forall.mp hj (f x) ⟨x, hx, rfl⟩)] with z hz he
  rw [detD_comp (hD.gev _) (h.gev z hz), he, hρ _ hz, div_mul_cancel₀ _ (hp z hz).ne']

end AmbientExtension.Ambient

end

end OAI.Analysis.IncompressibleFlow
