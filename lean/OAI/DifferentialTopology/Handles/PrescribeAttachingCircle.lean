module

public import OAI.DifferentialTopology.Handles.CrossBelt
public import OAI.DifferentialTopology.Handles.SurgeryCharts

namespace OAI

@[expose] public section

/-! Expose a leading 2-handle with any desired attaching circle. Its trailing 3-handle is extra. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y Z : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable {J : Type} [Finite J] {s t : J → ℕ}
  {z : AttachingMaps s t X} {w : AttachingMaps t s Y}

def reindexEuclidean (k : I → ℕ) (s : J → ℕ) :
    ∀ i,euclidean ((s ✣ k) i) ≃ₗᵢ[ℝ] euclidean ((k ✣ s) (Equiv.sumComm J I i))
  | .inl _ => .refl ..
  | .inr _ => .refl ..

lemma swap_two
    (a : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps g w) c) :
    ∃ b : FramedSurgery (sumAttachingMaps z f) (sumAttachingMaps w g) c, b.trace = a.trace := by
  rw [show sumAttachingMaps z f = reframe (Equiv.sumComm ..) (reindexEuclidean k s) (reindexEuclidean h t) (sumAttachingMaps f z)
      from funext (Sum.rec (fun _ => rfl) (fun _ => rfl)),
    show sumAttachingMaps w g = reframe (Equiv.sumComm ..) (reindexEuclidean h t) (reindexEuclidean k s) (sumAttachingMaps g w)
      from funext (Sum.rec (fun _ => rfl) (fun _ => rfl))]
  exact ⟨_, a.trace_reframe (e := Equiv.sumComm ..) _ _⟩

variable {j : AttachingMaps s t Y} {l : AttachingMaps t s Z} {d : Y → Z}
lemma FramedSurgery.flip [Nonempty X] (a : FramedSurgery f g c) (b : FramedSurgery j l d)
    (m : DisjointAttachments g j) (n : ∀ i, 0<t i) :
    ∃ W : CompactLevel, ∃ z, ∃ t' : AttachingMaps t s W, ∃ v, ∃ r : FramedSurgery z t' v,
    ∃ w : Trace W Z, AttachmentTransfer a z j ∧ HasSurgeryPresentation k h w ∧
      a.trace.withCylinder •• b.trace.withCylinder = r.trace.withCylinder •• w := by
  obtain ⟨z, y, e, h, _, c⟩ := a.compose_independent b m
  obtain ⟨i, g⟩ := swap_two e
  obtain ⟨W, _, _, p, _, _, q, _, _, r⟩ := i.split_first n
  exact ⟨W, z, _, _, p, _, h, q.surgeryPresentation, by
    rw [← a.commutesWithCylinder.mul_withCylinder,← c,← g, r, p.commutesWithCylinder.mul_withCylinder]⟩

lemma preserves_trace {V U} {a : X ≃ₜ X} {b : Y ≃ₜ Y}
    (p : FramedSurgery f g c)
    (w : IsAmbientIsotopyEnd a U) (v : IsAmbientIsotopyEnd b V) :
    (p.cast w.diffeo v.diffeo).trace.withCylinder = p.trace.withCylinder := by
  rw [p.cast_trace w.diffeo v.diffeo, p.commutesWithCylinder.w_ambientIsotopy w.symm v]

variable {r : unitEuclideanSphere 2 → X}
variable {u : Trace X M} {p : UniformAttachingMaps I 2 3 X} {q : UniformAttachingMaps I 3 2 M}

lemma move_off_loop
    (w : SurgeryBatch 2 u)
    (y : HasDimension X 4)
    (v : EmbeddingOn r univ) :
    ∃ (I : Type) (_ : Finite I) (p : UniformAttachingMaps I 2 3 X)
      (q : UniformAttachingMaps I 3 2 M),
      ∃ c, ∃ z : FramedSurgery p q c, u = z.trace.withCylinder ∧ MapsTo r univ (openExterior p) := by
  obtain ⟨J, h, p, q, c, k, rfl⟩ := w
  have t : CountablyParametrized 1 (range r) :=
    ⟨{parametrizeMap r}, countable_singleton _, fun _ u => by
      obtain ⟨t, rfl⟩ := u
      exact ⟨_, rfl, t, v.smoothAt _ trivial, (height_euclideanSphere 2 t).le, rfl⟩⟩
  obtain ⟨B, b, m⟩ := t
  obtain ⟨A, a, i⟩ := k.sourceAdmissible.parametrizedDimension
  obtain ⟨_, g, rfl, s, e⟩ := (frequently_transverse_isotopy isCompact_univ (U := univ) univ_mem a b).exists
  have x := e.disjoint i m (subset_univ _) (by decide) y
  refine ⟨J, h, _, _, _, _, (preserves_trace k s (IsAmbientIsotopyEnd.refl (univ : Set M))).symm,?_⟩
  rw [← openExterior_cast, openExterior, image_compl_eq g.bijective]
  exact fun _ _ u => disjoint_left.mp x u ⟨_, rfl⟩

-- install a new 2-handle.
lemma insert_pair_at_loop [Nonempty X]
    (v : EmbeddingOn r univ)
    (x : HasDimension X 4)
    (p : SphereExtensionProperty X 1) (q : SphereExtensionProperty X 2) :
    ∃ Y : CompactLevel, ∃ g j, ∃ t : X → Y, ∃ a : FramedSurgery (g : UniformAttachingMaps Unit 2 3 X) j t,
      ∃ B : Trace Y X, SurgeryBatch 3 B ∧ cylinderTrace X = a.trace.withCylinder •• B ∧ coreSphere g () = r := by
  let w := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨Y, _, _, s, d, h⟩ :=
    exists_canceling_pair (J := Unit) (p := 2) (q := 2) (by decide) w (x w)
  obtain ⟨f, g, _, a, rfl⟩ := s
  have n := a.sourceAdmissible.core_embeddingOn ()
  obtain ⟨e, o, u, i⟩ :=
    HomotopicOn.ambient_isotopy n v isCompact_univ x (height_euclideanSphere 2) (by decide) isOpen_univ
      (q.maps_homotopic p (continuousOn_univ.mp n.cont) (continuousOn_univ.mp v.cont))
  refine ⟨Y, _, _, _, a.cast o.diffeo (IsAmbientIsotopyEnd.refl univ).diffeo, _, SurgeryBatch.mk d,?_,?_⟩
  · exact h.symm.trans (congr_arg (· •• _) (preserves_trace a o (IsAmbientIsotopyEnd.refl (univ : Set Y))).symm)
  exact funext fun z => (i.filter_mono (nhds_le_nhdsSet (mem_univ z))).eq_of_nhds

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma AttachmentTransfer.map_coreSphere
    {a : FramedSurgery f g c}
    (t : AttachmentTransfer a z j)
    (i : J) :
    c ∘ coreSphere z i = coreSphere j i :=
  funext fun x => t.agrees ⟨i, x, 0⟩

-- M after old 2, Y after new. come back to a new order through T.
lemma embed_with
    {d : UniformAttachingMaps Unit 2 3 M} {j : UniformAttachingMaps Unit 3 2 Y}
    [Nonempty X] [Nonempty M]
    {c : X → M} {w}
    (a : FramedSurgery p q c) (b : FramedSurgery d j w)
    (m : MapsTo r univ (openExterior p))
    (k : coreSphere d () = c ∘ r) :
    ∃ W : CompactLevel, ∃ z x h, ∃ n : FramedSurgery (z : UniformAttachingMaps Unit 2 3 X) (x : UniformAttachingMaps Unit 3 2 W) h,
      ∃ u : Trace W Y, SurgeryBatch 2 u ∧ a.trace.withCylinder •• b.trace.withCylinder = n.trace.withCylinder •• u ∧ coreSphere z () = r := by
  have l : Disjoint (coreImages q) (coreImages d) := by
    refine disjoint_right.mpr fun y t => ?_
    obtain ⟨⟨⟩, x, e⟩ := mem_iUnion.mp t
    rw [k] at e
    rw [← e]
    exact a.maps (m trivial)
  obtain ⟨s, t, o⟩ := exists_scale (a.targetAdmissible.disjoint_after_resizing b.sourceAdmissible l)
  obtain ⟨W, z, _, _, n, _, q, g, h⟩ :=
    (a.resize t).flip (b.resize t) o (fun _ => show 0<(3 : ℕ) from by decide)
  rw [a.resize_withCylinder t, b.resize_withCylinder t] at h
  refine ⟨W, z, _, _, n, _, SurgeryBatch.mk g, h, funext fun x => ?_⟩
  apply a.diffeoOn.injOn _ (m trivial)
  · exact congr_fun ((q.map_coreSphere ()).trans (show coreSphere (resized s d) () = c ∘ r by rw [resized_coreSphere, k])) x
  · rw [← resized_openExterior s]
    exact q.sourceDisjoint.mem_openExterior ⟨(), x, 0⟩

/-- Expose a leading 2-handle with prescribed attaching circle. -/
lemma prescribe_attaching_loop
    [Nonempty X] [Nonempty M]
    (v : EmbeddingOn r univ)
    (x : HasDimension X 4)
    (p : SphereExtensionProperty M 1) (q : SphereExtensionProperty M 2)
    (y : SurgeryBatch 2 u)
    :
    ∃ Z W : CompactLevel, ∃ f : UniformAttachingMaps Unit 2 3 X, ∃ g t, ∃ a : FramedSurgery f (g : UniformAttachingMaps Unit 3 2 Z) t,
      ∃ w : Trace Z W, ∃ b : Trace W M, SurgeryBatch 2 w ∧ SurgeryBatch 3 b ∧
        u = a.trace.withCylinder •• w •• b ∧ coreSphere f () = r := by
  have e := y.preserves_dimension (by decide) x
  obtain ⟨_, _, _, _, _, n, rfl, l⟩ := move_off_loop y x v
  obtain ⟨W, _, _, _, o, _, s, h, k⟩ := insert_pair_at_loop (v.join n.diffeoOn.embeddingOn l) e p q
  obtain ⟨Z, _, _, _, m, _, b, r, u⟩ := embed_with n o l k
  refine ⟨Z, W, _, _, _, m, _, _, b, s,?_, u⟩
  rw [← trace_assoc,← r, trace_assoc,← h,← n.commutesWithCylinder.withCylinder]
  exact y.withCylinder_eq.symm
end DifferentialTopology.Handles

end

end

end OAI
