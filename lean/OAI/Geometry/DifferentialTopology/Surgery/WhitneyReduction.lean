import OAI.Geometry.DifferentialTopology.Surgery.SphereRecognition
import OAI.Geometry.DifferentialTopology.Surgery.WhitneyFraming

/-!
Pair intersections on the attaching spheres and choose disjoint sheet arcs. The disk embedding
property for gropes gives Whitney cancellation for the framed attachments.
-/

/-! Disjoint arcs on spheres. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {N I : Type}

def sphereSplit : OrthogonalSplit (Euclidean 3) ℂ ℝ :=
  orthogonalSplitOfFinrank (by simp[Complex.finrank_real_complex])

lemma isPreconnected_sphere₂ : IsPreconnected (univ : Set Sphere₂) :=
  letI := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (x := (0 : Euclidean 3)) (r := 1)
      (by rw [←finrank_eq_rank];simp))
  isPreconnected_univ

def translateImag (t : ℝ) (z : ℂ) := z + complexMk 0 t

lemma injectiveRegularOn_translateImag (t) : InjectiveRegularOn (translateImag t) univ :=
  ⟨fun x _ => (show SmoothInverseAt (translateImag t) (fun z => z-complexMk 0 t) x from
     ⟨⟨by unfold translateImag;fun_prop, by fun_prop, Eventually.of_forall (by simp[translateImag])⟩,
       Eventually.of_forall (by simp[translateImag])⟩).regularAt,fun _ _ _ _=>add_right_cancel⟩

def sphereArc (t : ℝ) : ℂ→Sphere₂ := Whitney.sphereSplit.invStereo ∘ translateImag t

lemma sphereArc_injective {t u} {x y} (a : x ∈ interval) (b : y ∈ interval)
    (l : sphereArc t x = sphereArc u y) :
    t = u ∧ x = y := by
 obtain h := Whitney.sphereSplit.invStereo_inj l
 have e := congr_arg Complex.im h
 simp [translateImag, (mem_interval.mp a).2, (mem_interval.mp b).2] at e
 subst u
 exact ⟨rfl, add_right_cancel h⟩

def crossingParams (r : N→ℝ) : CrossingIndex I N→Sphere₂
 | .inl _=>Whitney.sphereSplit.negateRight.pole
 | .inr (n,s)=>sphereArc (r n) (endpoint s)

lemma endpoint_inj : Injective endpoint := by
 rintro (_|_) (_|_) h<;> first|rfl|exfalso;norm_num [endpoint,side,Complex.ext_iff] at h

lemma crossingParams_inj {g : N→I} {r : N→ℝ} (c : Injective r) (k : I) :
   InjOn (crossingParams r) {w:CrossingIndex I N | sheetIndex g w=k}:=by
 rintro (i|⟨n,u⟩) s (j|⟨m,v⟩) t e
 · exact congr_arg _ (Eq.trans (show i = k from s) t.symm)
 · exact (Whitney.sphereSplit.invStereo_ne _ e.symm).elim
 · exact (Whitney.sphereSplit.invStereo_ne _ e).elim
 obtain ⟨a, b⟩ := sphereArc_injective (endpoint_interval u) (endpoint_interval v) e
 rw[c a, endpoint_inj b]

structure PairedSphereArcs(g : N→I) (x : CrossingIndex I N→Sphere₂) (F : N→ℂ→Sphere₂) : Prop where
 regular : ∀n, InjectiveRegularOn (F n) univ
 endpoints : ∀n s, F n (endpoint s) = x (.inr (n, s))
 avoids_unpaired : ∀n z, F n z ≠ x (.inl (g n))
 disjoint : ∀{z}, z ∈ interval→∀{w}, w ∈ interval→∀{n m}, g n = g m → F n z = F m w →n = m ∧ z = w

variable [Finite N][Finite I]

lemma exists_pairedArcs{g:N→I}{x:CrossingIndex I N→Sphere₂}(v:∀i,InjOn x {w|sheetIndex g w=i}):
   ∃F, PairedSphereArcs g x F := by
 let r(n : N) : ℝ := ↑((Finite.equivFin N n).val)
 have c:Injective r:=Nat.cast_injective.comp <| Fin.val_injective.comp (Finite.equivFin N).injective

 choose h a b using fun i => ambientIsotopic_finite (hasDimension_sphere 3) (by decide)
    isOpen_univ isPreconnected_sphere₂ (Set.toFinite _)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (crossingParams_inj c _) (v i)
 refine ⟨fun n => h (g n) ∘ sphereArc (r n), fun n => ?_, ?_, ?_, ?_⟩
 · exact ((injectiveRegularOn_translateImag _).compWith
       Whitney.sphereSplit.injectiveRegularOn_invStereo (mapsTo_univ ..)).compWith
       (⟨fun _ _ => (a _).regularAt _, (h (g n)).injective.injOn⟩ : InjectiveRegularOn ⇑(h (g n)) univ)
       (mapsTo_univ ..)

 · exact fun n s => b _ (.inr (n, s)) rfl
 · intro n z
   rw [← b (g n) (.inl (g n)) rfl]
   exact (h _).injective.ne (Whitney.sphereSplit.invStereo_ne _)
 intro z Z w W i j e t
 rw [comp_apply, comp_apply, e] at t
 exact (sphereArc_injective Z W <| (h _).injective t).imp (fun h=>c h) id

variable {M : Type}[TopologicalSpace M][SmoothRetract M][CompactSpace M] {l : SphereFrames I M}
 {g : N→I}{x : CrossingIndex I N→Sphere₂}{F : N→ℂ→Sphere₂}

def intersections (l : SphereFrames I M) (g : N→I) (x : CrossingIndex I N→Sphere₂) :
    CrossingIndex I N→M :=
  fun z => coreMap l (sheetIndex g z) (x z)

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma exists_pairedArcs_of_injective (p : Injective (intersections l g x)) :
    ∃F, PairedSphereArcs g x F :=
   exists_pairedArcs fun _ _ m _ n h => p
     (by rw[intersections, intersections, h, show sheetIndex g _ = _ from m, show sheetIndex g _ = _ from n])

def sheetArcs (l : SphereFrames I M) (g : N→I) (F : N→ℂ→Sphere₂) : N→ℂ→M :=
  fun n => coreMap l (g n) ∘ F n

omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma PairedSphereArcs.sheetArcs_endpoint (a : PairedSphereArcs g x F) (l : SphereFrames I M)
    (n s) : sheetArcs l g F n (endpoint s) = intersections l g x (.inr (n, s)) := by
  rw [sheetArcs, comp_apply, a.endpoints];rfl

def chosenPoints (l : SphereFrames I M) (x : I→Sphere₂) := range fun i => coreMap l i (x i)

namespace PairedSphereArcs
variable (a : PairedSphereArcs g x F) (m : FramedAttachment l)
include a m

omit [Finite N] [Finite I] [CompactSpace M] in
lemma parametrizesSheet (n) : ParametrizesSheet (sheetArcs l g F n) (cores l) := by
 rintro z
 refine ⟨coreMap_mem .., fun U h => ?_⟩
 rw [sheetArcs, image_comp]
 exact m.coversLocally (g n) (F n z) (F n '' U) ((a.regular _).regularAt z trivial|>.image_mem_nhds
     h)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma disjoint_sheetArcs {z w : ℂ} (Z : z ∈ interval) (W : w ∈ interval) {n k}
   (e : sheetArcs l g F n z = sheetArcs l g F k w) :
   n = k ∧ z = w := by
 have j := m.coreMap_apart (show coreMap l (g n) _ = coreMap l (g k) _ from e)
 change coreMap l (g n) (F n z) = coreMap l (g k) (F k w) at e
 rw [j] at e
 exact a.disjoint Z W j ((m.core_injectiveImmersionOn (g k)).inj trivial trivial e)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma not_chosenPoints (n z) : sheetArcs l g F n z ∉ chosenPoints l (x ∘ Sum.inl) := by
 rintro ⟨w, e⟩
 obtain rfl := m.coreMap_apart (show coreMap l w _ = coreMap l (g n) _ from e)
 exact a.avoids_unpaired _ _ ((m.core_injectiveImmersionOn (g n)).inj trivial trivial e.symm)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma disjointSheetArcs {B D : Set M}
   (h : cores l∩B ⊆ range (intersections l g x))
   (d : D ⊆ chosenPoints l (x ∘ Sum.inl)) :
  DisjointSheetArcs (cores l) B D (sheetArcs l g F) := by

  refine ⟨fun n => ⟨a.parametrizesSheet m n, fun z i p => ?_, fun _ _ e => a.not_chosenPoints m _ _
        (d e)⟩,
      fun {_} Z {_} W {_ _} e => a.disjoint_sheetArcs m Z W e⟩

  obtain ⟨w, e⟩ := h ⟨(a.parametrizesSheet m n z).1, p⟩
  rcases w with i|⟨k,s⟩
  · exact False.elim (a.not_chosenPoints m _ _ ⟨i, e⟩)
  rw [← a.sheetArcs_endpoint] at e
  exact ⟨s, (a.disjoint_sheetArcs m (endpoint_interval _) i e).2.symm⟩

omit [Finite N] [Finite I] [CompactSpace M] in
lemma exists_thickening(n) :
    ∃j : ComplexPlanePair→M, ∀z ∈ interval, ThickeningAt j (sheetArcs l g F n) z := by
 let J : ℂ≃L[ℝ] Euclidean 2 :=
   (linearIsometry (by simp[Complex.finrank_real_complex])).toContinuousLinearEquiv
 have q : RegularAt J 0 := RegularAt.of_invertible (by fun_prop) (by rw[ambientDeriv_invertible];exact invertible_invertible _)
 refine ⟨l (g n) ∘ Prod.map (F n) ⇑J, fun z h => ⟨?_, ?_⟩⟩
 · refine ((a.regular n|>.regularAt z trivial).prodMap q).compWith ?_
   simp only [Prod.map, map_zero]
   exact (m.thickeningAt _ _).regularAt
 exact Eventually.of_forall fun _=> by simp only [comp_apply,Prod.map,map_zero];rfl

end PairedSphereArcs

omit [CompactSpace M] in
lemma chosenPoints_closed (l : SphereFrames I M) (x : I→Sphere₂) : IsClosed (chosenPoints l x) :=
   (finite_range _).isClosed

omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma chosenPoints_sub : chosenPoints l (x ∘ Sum.inl) ⊆ cores l := by
 rintro _ ⟨_, rfl⟩;exact coreMap_mem ..

omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma cores_sheetArcs (a : PairedSphereArcs g x F) {P} (h : P ⊆ range (intersections l g x)) :
    P ⊆ chosenPoints l (x ∘ Sum.inl) ∪ ⋃n, range (sheetArcs l g F n ∘ endpoint) := by
  intro m w
  obtain ⟨i, rfl⟩ := h w
  rcases i with i|⟨n,s⟩
  · exact Or.inl ⟨i, rfl⟩
  exact Or.inr (mem_iUnion.mpr ⟨n, s, a.sheetArcs_endpoint _ _ _⟩)

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section
section

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma localSign_rebase {f : X→Y} {x : X}
 (u : Orientation X E)(v : Orientation Y E){A : F→L[ℝ] E}(i : A.IsInvertible)(p : RegularAt f x) :
 localSign (u.rebase i) (v.rebase i) f x = localSign u v f x := by
 obtain ⟨B, L, t⟩ := (u.rebase i).frame x
 rw [localSign_eq _ _ p t, localSign_eq u v p (t.rebase i.inverse)]
 rfl

end
namespace Surgery.Whitney

theorem exists_invertible_planeMap : Nonempty ↥({L:ComplexPlanePair→L[ℝ] PlanePair | L.IsInvertible}):=by
 let I : ℂ ≃ₗᵢ[ℝ] Euclidean 2 := linearIsometry (by simp[Complex.finrank_real_complex])
 let R := invertible_invertible I.toContinuousLinearEquiv
 exact ⟨_, invertible_product R R⟩

variable {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I N : Type} [Finite I] [DecidableEq I]
 {l p : SphereFrames I M} {D : I → M → Sphere₂}
 {f g : N→I}{x y : CrossingIndex I N→Sphere₂}
 {F G : N→ℂ→Sphere₂}
    (m : TransverseDualPair l p D)
    (k : SignedPairing l p D f g x y)
    (b : Orientation M PlanePair)

include m k
omit [CompactSpace M] [Finite I] in
lemma exists_corner_chart (U : PairedSphereArcs f x F) (V : PairedSphereArcs g y G)
  {L : ComplexPlanePair→L[ℝ] PlanePair}(i : L.IsInvertible)
  (n : N)(s : Bool) :
  let P := Prod.map (F n) (G n)
  let z := (endpoint s, endpoint s)
  ∃q : ComplexPlanePair→M, RegularAt q z ∧
      (∀w, q (w, z.2) = sheetArcs l f F n w) ∧
      (∀w, q (z.1, w) = sheetArcs p g G n w) ∧
      localSign Whitney.modelOrientation (b.rebase i) q z =
        localSign Whitney.modelOrientation (productOrientation.rebase i) P z *
          (attachmentSign b l (f n) * crossingSign (I := I) (.inr (n, s))) := by

  intro P z
  obtain ⟨H, a, u, v, w⟩ := m.sign_at_crossing k b (.inr (n, s))
  have d : RegularAt P z :=
     ((U.regular n).regularAt z.1 trivial).prodMap ((V.regular n).regularAt z.2 trivial)
  have e : P z = (x (.inr (n, s)), y (.inr (n, s))) :=
     Prod.ext (U.endpoints n s) (V.endpoints n s)

  have A:RegularAt H (P z):=by rw [e];exact a
  refine ⟨H ∘ P, d.compWith A, fun t => ?_, fun t => ?_, ?_⟩
  · change H (_, G n (endpoint s)) = _
    rw [V.endpoints, u];rfl
  · change H (F n (endpoint s), _) = _
    rw [U.endpoints, v];rfl
  rw [localSign_compWith Whitney.modelOrientation (productOrientation.rebase i) (b.rebase i) d A,
       localSign_rebase _ _ _ A, e, w];rfl

include b
variable [Finite N]

omit [Finite N] in
omit [CompactSpace M] [Finite I] in
lemma exists_thickenedBigon_of_arcs (U : PairedSphereArcs f x F) (V : PairedSphereArcs g y G)
    (n : N) :
    ∃j, ThickenedBigon (sheetArcs l f F n) (sheetArcs p g G n) j := by

 obtain ⟨⟨L, i⟩⟩ := exists_invertible_planeMap
 choose q a d e u using exists_corner_chart m k b U V (show L.IsInvertible from i) n
 obtain ⟨_, z⟩ := U.exists_thickening m.left n; obtain ⟨_, t⟩ := V.exists_thickening m.right n
 refine exists_thickenedBigon z t (fun s => ⟨a s, d s, e s⟩) (b.rebase i) ?_
 have h : ∀r ∈ univ, RegularAt (Prod.map (F n) (G n)) r := fun _ _ =>
    ((U.regular _).regularAt _ trivial).prodMap ((V.regular _).regularAt _ trivial)
 rw [u true, u false,
    localSign_constant Whitney.modelOrientation (productOrientation.rebase i) isPreconnected_univ h
      (mem_univ (endpoint true, endpoint true)) (mem_univ (endpoint false, endpoint false))]
 simp [crossingSign]

abbrev protectedPoints {I M N : Type}[TopologicalSpace M][SmoothRetract M]
    (l : SphereFrames I M)(x : CrossingIndex I N→Sphere₂) := chosenPoints l (x ∘ Sum.inl)

omit m b [Finite N] [DecidableEq I] [Finite I] [CompactSpace M] in
lemma protectedPoints_eq : protectedPoints l x = protectedPoints p y := by
 unfold protectedPoints chosenPoints
 rw [show (fun i => coreMap l i ((x ∘ Sum.inl) i)) = (fun i => coreMap p i ((y ∘ Sum.inl) i)) from
    funext fun i => k.agrees (.inl i)]

omit [CompactSpace M] in
lemma exists_bigonCharts :
    ∃J : N→ComplexPlanePair→M, BigonCharts (cores l) (cores p) (protectedPoints l x) J := by
 have s : intersections l f x = intersections p g y := funext k.agrees
 obtain ⟨G, V⟩ := exists_pairedArcs_of_injective (show Injective (intersections p g y) from k.inj)
 obtain ⟨F, U⟩ :=
   exists_pairedArcs_of_injective (show Injective (intersections l f x) from s.symm ▸ k.inj)
 choose J a using exists_thickenedBigon_of_arcs m k b U V
 have h:cores l∩cores p⊆range (intersections l f x):=by rw[s];exact k.covers

 refine ⟨_, bigonCharts a m.left.isCompact_cores.isClosed m.right.isCompact_cores.isClosed
     (chosenPoints_closed _ _)
    (U.disjointSheetArcs m.left h Subset.rfl)
    (V.disjointSheetArcs m.right ((inter_comm ..).le.trans k.covers) (protectedPoints_eq k).le)
    (cores_sheetArcs U h)⟩

end Surgery.Whitney

end

end OAI.Geometry.DifferentialTopology

/-! Whitney cancellation from the disk embedding property for gropes. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable [CompactSpace M][Nonempty M]
variable {I N : Type} [Finite I] [DecidableEq I] [Finite N]
  {l p : SphereFrames I M}
  {D : I→M→Sphere₂}
  {x y : CrossingIndex I N→Sphere₂}{f g : N→I}

omit [CompactSpace M] [Finite N] in
lemma exists_exteriorChart (a : TransverseDualPair l p D)
    (w : ∃f : M→Euclidean 4, InjectiveRegularOn f (coreExterior l))
    (v : SimplyConnectedExterior l p) : ∃q, ExteriorChart (cores l) (cores p)
      (protectedPoints l x) q := by

 obtain ⟨h, t⟩ := w
 let r : Euclidean 4≃L[ℝ] ComplexPlanePair := (LinearEquiv.ofFinrankEq _ _
      (by simp[ComplexPlanePair,finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
 let q := r ∘ h
 have d : InjectiveRegularOn q (coreExterior l) :=
     t.compWith
       (⟨fun z _ => RegularAt.of_invertible (by fun_prop) (by rw[ambientDeriv_invertible];exact invertible_invertible _), r.injective.injOn⟩ :
        InjectiveRegularOn ⇑r univ) (mapsTo_univ ..)
 refine ⟨_, a.left.isCompact_cores.isClosed, a.right.isCompact_cores.isClosed, chosenPoints_sub, d,
     killsLoops_iff_fill.mpr ?_⟩
 obtain ⟨e, l', m⟩ :=
   (d.mono (show CommonExterior l p ⊆
         _ from inter_subset_left)).injectiveLocalHomeoOn.exists_partialHomeomorph
    (a.left.isOpen_coreExterior.inter a.right.isOpen_coreExterior)
 have n:e.target=exteriorImage (cores l) (cores p) q:= by rw [←e.image_source_eq_target,l',m];rfl
 exact ExtendsSpheres.homeomorph v (((Homeomorph.setCongr l'.symm).trans
       e.toHomeomorphSourceTarget).trans
     (Homeomorph.setCongr n))

omit [Nonempty M] [Finite N] in
omit [CompactSpace M] [Finite I] in
lemma singleCrossings (a : TransverseDualPair l p D) (k : SignedPairing l p D f g x y)
   {e : M≃ₜM}(c : SeparatesExcept (cores l) (cores p) (protectedPoints l x) e) :
    SingleCrossings (p := 2) (q := 2) l p e (x ∘ Sum.inl) (y ∘ Sum.inl) := by

 have j(i : I) : coreMap l i (x (.inl i)) = coreMap p i (y (.inl i)) := k.agrees (.inl i)
 have h(i : I) : ⇑e=ᶠ[𝓝 (coreMap l i (x (.inl i)))] id := c.1.filter_mono (nhds_le_nhdsSet ⟨i, rfl⟩)
 refine ⟨fun i => a.transverse _ _ _ _ (j _), h, ?_⟩
 intro i r u v m
 obtain ⟨n, q⟩ := c.2 (show coreMap l i u ∈ _ from ⟨coreMap_mem .., ⟨_, coreMap_mem p r v, m.symm⟩⟩)
 change coreMap l n (x (.inl n)) = _ at q
 obtain rfl := a.left.coreMap_apart q
 have d : coreMap p r v = coreMap p n (y (.inl n)) := by
     apply e.injective
     rw [←m, ←j, ←q]
     exact (h n).eq_of_nhds.symm

 obtain rfl : r = n := a.right.coreMap_apart d
 exact ⟨rfl, (a.left.core_injectiveImmersionOn r).inj trivial trivial q.symm,
            (a.right.core_injectiveImmersionOn r).inj trivial trivial d⟩

omit [CompactSpace M] in
theorem exists_framedBigons (a : TransverseDualPair l p D)
    (w : ∃f : M→Euclidean 4, InjectiveRegularOn f (coreExterior l))
    (v : SimplyConnectedExterior l p)(b : Orientation M PlanePair) :
    ∃(N : Type) (_ : Finite N) (f g : N→I) (x y : CrossingIndex I N→Sphere₂),
      SignedPairing l p D f g x y ∧
      ∃(q : M→ComplexPlanePair) (H : N→ComplexPlanePair→M) (r : ℝ) (U : Set ComplexPlanePair)
       (h : FramedBigons (cores l) (cores p) (protectedPoints l x) q H r U),
         HasMeridianTori h.exteriorCollar := by
 obtain ⟨N, _, f, g, x, y, k⟩ := a.exists_signedPairing
 obtain ⟨_, j⟩ := exists_bigonCharts a k b
 obtain ⟨_, t⟩ := exists_exteriorChart (x := x) a w v
 obtain ⟨_, _, _, d⟩ := j.exists_framedBigons t
 exact ⟨N, inferInstance, _, _, _, _, k, _, _, _, _, d, d.hasMeridianTori⟩

theorem whitney_of_gropeDiskEmbedding (p : GropeDiskEmbedding) : WhitneyReduction := by
 rintro _ _ _ _ _ _ _ _ _ _ _ _ a _ v ⟨b⟩ w
 obtain ⟨_, _, _, _, _, _, k, _, _, _, _, h, _⟩ := exists_framedBigons a w v b
 obtain ⟨_, m⟩ := h.separate_of_gropeDiskEmbedding p
 exact ⟨_, _, _, singleCrossings a k m⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney
