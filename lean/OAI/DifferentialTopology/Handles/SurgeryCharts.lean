module

public import OAI.DifferentialTopology.Handles.SmoothCancellation

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X]

/-- Rescaling a chart to accommodate a prescribed compact subset of Euclidean space. -/
lemma fit_chart
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E}
    (k : IsCompact K)
    (x : X) (d : localDim x = finrank ℝ E) :
    ∃ f : E → X, DiffeoOn f K := by
  obtain ⟨u, v, q⟩ := has_chart x E d
  obtain ⟨U, o, n, c⟩ := DiffeoOn.extends_to_open
    (show DiffeoOn v {u x} from
      ⟨fun z p => (mem_singleton_iff.mp p).symm ▸ q.flip.localDiffeoAt, (injOn_singleton _ _)⟩)
    isCompact_singleton
  have l : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y∈K, u x+r • y∈U :=
    k.eventually_uniform_on_compact fun y _ => (continuousAt_const.add
      (continuousAt_fst.smul continuousAt_snd)).eventually
      (o.mem_nhds (by simp; exact n rfl))
  obtain ⟨r, a, y⟩ := exists_scale l
  let f : E → E := fun z => u x+r • z
  let g : E → E := fun z => r⁻¹ • (z - u x)
  have w : LeftInverse g f := fun z => by simp [g, f, inv_smul_smul₀ (ne_of_gt a.1)]
  refine ⟨_, (show DiffeoOn f K from ⟨fun z _ => ?_, w.injective.injOn⟩).join c y⟩
  have : LeftInverseGerm f g z := ⟨by dsimp [f]; fun_prop, by dsimp [g]; fun_prop, Eventually.of_forall w⟩
  exact this.immersionAt.localDiffeoAt_of_dim_eq (by rw [localDim_eq_finrank, localDim_eq_finrank])

lemma fit_proper {n}
    {K : Set (unitEuclideanSphere (n+1))}
    (k : IsCompact K) (ne : Kᶜ.Nonempty)
    (x : X) (d : localDim x = n) :
    ∃ f : unitEuclideanSphere (n+1) → X, ∃ U, IsOpen U ∧ K ⊆ U ∧ DiffeoOn f U := by
  obtain ⟨u, m⟩ := ne
  obtain ⟨W, h⟩ := (splitLastAxis n).exists_pole u
  let p := W.reflect
  have q {z} (e : z ∈ K) : z ≠ p.reflect.pole := by rw [W.reflect_reflect, h]; intro r; exact m (r ▸ e)
  have c : DiffeoOn p.projection K := ⟨fun _ e => p.localDiffeoAt_projection (q e),
    (show LeftInvOn p.stereographic p.projection K from fun _ e => p.stereographic_projection (q e)).injOn⟩
  obtain ⟨v, r⟩ := fit_chart (k.image_of_continuousOn c.cont) x (by simpa)
  exact ⟨_, (c.join r (mapsTo_image _ _)).extends_to_open k⟩

variable {I : Type} [Finite I] {k h : I → ℕ}
variable {S : Type} [TopologicalSpace S] [SmoothRetract S] [CompactSpace S]
variable {f : AttachingMaps k h M} {g : AttachingMaps h k S} {u : M → S}

omit [Finite I] [CompactSpace M] in
lemma AdmissibleAttachingMaps.collarComparison {e : M → X} {U : Set M}
    (a : AdmissibleAttachingMaps f) (b : DiffeoOn e U) (v : range (attachingMap f) ⊆ U) :
    AdmissibleAttachingMaps (fun i => e ∘ f i) ∧ CollarComparison f (fun i => e ∘ f i) U e :=
  ⟨⟨fun i z x => (a.localDiffeoAt i z x).join (b.localDiffeoAt _ (v (mem_attachingImage f _ _ x))),
    fun x y z => a.injective (b.injOn (v ⟨x, rfl⟩) (v ⟨y, rfl⟩) z)
  ⟩, ⟨v, b, fun _ => rfl⟩⟩

variable [CompactSpace X]

omit [CompactSpace M] [Finite I] in
lemma FramedSurgery.proper_transferredRegion {D}
    (a : FramedSurgery f g u)
    (v : range (attachingMap f) ⊆ D)
    (c : IsClosed D)
    (ne : Dᶜ.Nonempty) :
    IsCompact (transferredRegion g f u D) ∧ (transferredRegion g f u D)ᶜ.Nonempty := by
  rw [a.transferredRegion_eq ((pivot_surjectiveDifferential _).trans v), compl_compl]
  have z := a.diffeoOn.mono (show Dᶜ ⊆ openExterior f from fun _ x y => x (v (pivot_surjectiveDifferential _ y)))
  exact ⟨(z.image c.isOpen_compl).isClosed_compl.isCompact, ne.image u⟩

omit [CompactSpace M] in
lemma exists_surgery_from_chart [Nonempty M] [Nonempty S] [Nonempty X]
    (a : FramedSurgery f g u)
    {D : Set M} {U : Set S} {j : S → X}
    (v : range (attachingMap f) ⊆ D)
    (w : transferredRegion g f u D ⊆ U) (o : IsOpen U) (q : DiffeoOn j U)
    (n : ∀ i, 0<k i) :
    ∃ Z : CompactLevel, ∃ E l f' g', ∃ c : Z → X,
      IsOpen E ∧ D ⊆ E ∧ CollarComparison f f' E l ∧ FramedSurgery f' g' c := by
  have ⟨b, t⟩ := a.targetAdmissible.collarComparison q ((a.transferredRegion_marks v).trans w)
  obtain ⟨Z, f', d, c⟩ := b.exists_surgery_result n
  obtain ⟨r, h, p, _⟩ := a.swap
  obtain ⟨l, i,-,-⟩ := t.image_transferredRegion h c
  obtain ⟨e, F, m, k⟩ := c.swap
  refine ⟨Z, _, _, _, _, e, h.wide_open t.containsAttachments o,?_, i, F⟩
  intro x m
  by_cases d : x ∈ openExterior f
  · exact .inl ⟨u x, ⟨w (.inl ⟨_, ⟨m, d⟩, rfl⟩), a.maps d⟩, p d⟩
  · exact .inr (not_not.mp d)

abbrev HasCancelingPair (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    (I : Type) [Finite I] (p q : ℕ) :=
  ∃ Z : CompactLevel, ∃ A : Trace X Z, ∃ B : Trace Z X,
    HasSurgeryPresentation (constantIndex I p) (constantIndex I (q+1)) A ∧ HasSurgeryPresentation (constantIndex I (p+1)) (constantIndex I q) B ∧
    A •• B = cylinderTrace X

/-- Introduce a cancelling pair. -/
lemma exists_canceling_pair {J : Type} [Unique J] {p q : ℕ} (n : 0 < q)
    (x : X) (d : localDim x = p+q) : HasCancelingPair X J p q := by
  let t : 1 ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.mpr zero_lt_one
  let F := (lower_model (I := J) (lowerSplit p q)).resize t
  let G := (upper_model (I := J) (upperSplit p q)).resize t
  let D := range (attachingMap (resized 1 (lowerAttachment J p q))) ∪ range (attachingMap (resized 1 (upperAttachment J p q)))
  have w : IsClosed D := F.sourceAdmissible.continuousInjection.isClosedEmbedding.isClosed_range.union G.sourceAdmissible.continuousInjection.isClosedEmbedding.isClosed_range
  have v : Dᶜ.Nonempty := by
    refine ⟨((splitLastAxis q).reflect.pole, (splitLastAxis p).reflect.pole),?_⟩
    rintro (⟨z, h⟩|⟨z, h⟩)
    · exact (splitLastAxis p).stereographic_ne _ (congr_arg Prod.snd h)
    · exact (splitLastAxis q).stereographic_ne _ (congr_arg Prod.fst h)
  obtain ⟨c, r⟩ := F.proper_transferredRegion subset_union_left w v
  obtain ⟨j, U, o, k, y⟩ := fit_proper c r x d
  have : Nonempty X := ⟨x⟩
  have : Nonempty (unitEuclideanSphere (p+q+1)) := ⟨pole _⟩
  have : Nonempty (centerPair p q) := ⟨v.some⟩
  obtain ⟨Z, E, l, f', g', _, i, y, e, f⟩ := exists_surgery_from_chart F subset_union_left k o y (fun _ => Nat.zero_lt_succ _)
  obtain ⟨a, h⟩ := G.sourceAdmissible.collarComparison e.diffeoOn (subset_union_right.trans y)
  obtain ⟨_, _, _, b⟩ := a.exists_surgery_result (fun _ => n)
  obtain ⟨u, k, t⟩ := cancels_model e h i f b (by omega) t
  refine ⟨Z, _, _, f.surgeryPresentation.rev, b.surgeryPresentation.right k.symm,?_⟩
  rw [← trace_assoc, t, Trace.withCylinder, trace_assoc, homeomorphTrace_pair, one_right]
end DifferentialTopology.Handles

end

end

end OAI
