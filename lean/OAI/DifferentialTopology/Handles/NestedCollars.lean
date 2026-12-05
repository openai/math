module

public import OAI.DifferentialTopology.Handles.GluedEmbeddings
public import OAI.DifferentialTopology.Handles.HandleModels

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}

structure CollarComparison {A B I : Type}
    [TopologicalSpace A] [SmoothRetract A]
    [TopologicalSpace B] [SmoothRetract B] {k h : I → ℕ}
    (f : AttachingMaps k h A) (g : AttachingMaps k h B) (U : Set A) (j : A → B) : Prop where
  containsAttachments : range (attachingMap f) ⊆ U
  diffeoOn : DiffeoOn j U
  agreesOnAttachments : ∀ z, j (attachingMap f z) = attachingMap g z

abbrev openAttachingDomain (p q : ℕ) (t : ℝ) := {z : attachingChartDomain p q | ‖z.2‖ < t}
lemma openAttachingDomain_subset {m t}
    (c : m ≤ t) (p q) : openAttachingDomain p q m ⊆ openAttachingDomain p q t := fun _ u => lt_of_lt_of_le u c

variable {s t : ℝ} [Unique I]

omit [CompactSpace M] [Finite I] in
lemma CollarComparison.of
    {Z : Type} [TopologicalSpace Z] [SmoothRetract Z]
    {F : UniformAttachingMaps I p q Z} {G : UniformAttachingMaps I p q M} {j : Z → M} {U}
    (b : F default '' openAttachingDomain p q s ⊆ U)
    (w : DiffeoOn j U)
    (e : EqOn (j ∘ F default) (G default) (openAttachingDomain p q s))
    (h : t ∈ Ioo 0 s) :
    CollarComparison (resized t F) (resized t G) U j := by
  have n (x : unitEuclideanDisk q) : ‖t • x.val‖ < s := by
    rw [norm_smul, Real.norm_of_nonneg h.1.le]; nlinarith [x.le, h.1, h.2]
  refine ⟨range_subset_iff.mpr ?_, w,?_⟩
  · rintro ⟨i, x, y⟩
    obtain rfl : i = default := Subsingleton.elim _ _
    exact b ⟨(x, _), n y, rfl⟩
  rintro ⟨i, x, y⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  exact @e (x, _) (n y)

omit [CompactSpace M] [Finite I] in
lemma FramedNormalForm.exists_collar_comparison [Nonempty M]
    (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps g) (h : FramedNormalForm f g s)
    (u : s ≤ 1) (m : t ∈ Ioo 0 s) :
    ∃ U r, IsOpen U ∧
      CollarComparison (resized t (lowerAttachment I p q)) (resized t f) U r ∧
      CollarComparison (resized t (upperAttachment I p q)) (resized t g) U r := by
  let a' := AdmissibleAttachingMaps.uniform_of_subsingleton (I := I) _ (entryMap_diffeoOn (p := p) (q := q))
  have b' : AdmissibleAttachingMaps (upperAttachment I p q) := by
    refine AdmissibleAttachingMaps.uniform_of_subsingleton exitMap ?_
    have c : IsDiffeomorphism (@Prod.swap (unitEuclideanSphere (p+1)) (unitEuclideanSphere (q+1))) :=
      ⟨fun _ => (inverseGerms_fn _).localDiffeoAt, (Equiv.prodComm _ _).bijective⟩
    exact entryMap_diffeoOn.join (c.diffeoOn _) (mapsTo_univ _ _)
  let C := openAttachingDomain (q+1) p s
  let D := openAttachingDomain (p+1) q s
  have o : IsOpen C := isOpen_lt continuous_snd.norm continuous_const
  have d : IsOpen D := isOpen_lt continuous_snd.norm continuous_const
  have c₀ : C ⊆ closedAttachingDomain _ _ := fun _ k => le_trans (le_of_lt k) u
  have d₀ : D ⊆ closedAttachingDomain _ _ := fun _ k => le_trans (le_of_lt k) u
  let l := (a'.closedAttachingDomain_diffeoOn (default : I)).mono c₀
  let v := (b'.closedAttachingDomain_diffeoOn default).mono d₀
  have i : ∀ x ∈ C, ∀ y ∈ D,
      lowerAttachment I p q default x = upperAttachment I p q default y ↔
        f default x = g default y := fun x (h1 : ‖x.2‖ < s) y (h2 : ‖y.2‖ < s) =>
    ((model_framedNormalForm (I := I) (s := s)).normal_form h1.le h2.le).trans
      (h.normal_form h1.le h2.le).symm
  obtain ⟨w, hw, j, k⟩ := glue_open_embeddings o d l v
    ((a.closedAttachingDomain_diffeoOn default).mono c₀) ((b.closedAttachingDomain_diffeoOn default).mono d₀) i
  exact ⟨_, w, (l.image o).union (v.image d),
    CollarComparison.of subset_union_left hw j m, CollarComparison.of subset_union_right hw k m⟩
end DifferentialTopology.Handles

end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X N Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h M} {g : AttachingMaps h k X} {c : M → X}

variable {u : Set M} {r : M → N} {d : N → Y}
 {e : AttachingMaps k h N} {l : AttachingMaps h k Y}

namespace CollarComparison
variable (m : CollarComparison f e u r)
include m

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma attachmentImage_subset : range (attachingMap e) ⊆ r '' u := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, m.containsAttachments ⟨z, rfl⟩, m.agreesOnAttachments z⟩

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_attachment_iff {z} (p : z ∈ u) :
    r z ∈ range (attachingMap e) ↔ z ∈ range (attachingMap f) := by
  rw [← show r ∘ attachingMap f = attachingMap e from funext m.agreesOnAttachments, range_comp]
  exact m.diffeoOn.injOn.mem_image_iff m.containsAttachments p

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_openExterior_iff {z} (p : z ∈ u) :
    r z ∈ openExterior e ↔ z ∈ openExterior f := by
  have k (i) : coreSphere e i = r ∘ coreSphere f i :=
    funext fun x => (m.agreesOnAttachments ⟨i, x, 0⟩).symm
  have v : coreImages e = r '' coreImages f := by simp [coreImages, k, range_comp, image_iUnion]
  exact not_congr (show _ by
    rw [v, m.diffeoOn.injOn.mem_image_iff ((pivot_surjectiveDifferential _).trans m.containsAttachments) p])

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_closedExterior_iff {z} (a : AdmissibleAttachingMaps f) (b : AdmissibleAttachingMaps e)
    (p : z ∈ u) :
    r z ∈ closedExterior e ↔ z ∈ closedExterior f := by
  by_cases n : z ∈ range (attachingMap f)
  · obtain ⟨x, rfl⟩ := n
    rw [m.agreesOnAttachments, a.attachingMap_mem_iff, b.attachingMap_mem_iff]
  exact iff_of_true ((framedCircle e _).resolve_left (by rw [m.mem_attachment_iff p]; exact n))
    ((framedCircle f _).resolve_left n)

end CollarComparison
abbrev transferredRegion (g : AttachingMaps h k X) (f : AttachingMaps k h M)
    (c : M → X) (u : Set M) := c '' (u ∩ openExterior f) ∪ coreImages g

namespace FramedSurgery

variable (a : FramedSurgery f g c)
include a

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma transferredRegion_openExterior {z} (p : z ∈ openExterior f) :
    c z ∈ transferredRegion g f c u ↔ z ∈ u := by
  rw [mem_union, a.diffeoOn.injOn.mem_image_iff inter_subset_right p]
  exact ⟨fun h => (h.resolve_right (a.maps p)).1, fun t => .inl ⟨t, p⟩⟩

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma transferredRegion_eq (w : coreImages f ⊆ u) : transferredRegion g f c u = (c '' uᶜ)ᶜ := by
  have q : uᶜ ⊆ openExterior f := fun _ y z => y (w z)
  ext x
  by_cases t : x ∈ openExterior g
  · obtain ⟨y, ty, rfl⟩ := a.bij.surjOn t
    rw [mem_compl_iff, a.transferredRegion_openExterior ty, a.diffeoOn.injOn.mem_image_iff q ty]
    simp
  refine iff_of_true (.inr (not_not.mp t)) ?_
  rintro ⟨z, d, rfl⟩
  exact t (a.maps (q d))

omit [CompactSpace X] [Finite I] in
lemma transferredRegion_open (w : coreImages f ⊆ u) (o : IsOpen u) :
    IsOpen (transferredRegion g f c u) := by
  rw [a.transferredRegion_eq w]
  exact (o.isClosed_compl.isCompact.image_of_continuousOn
    (a.diffeoOn.cont.mono (fun _ y z => y (w z)))).isClosed.isOpen_compl

omit [CompactSpace M] [CompactSpace X] [CompactSpace N] [CompactSpace Y] [Finite I] in
lemma image_of_attachment {z : attachingRegions h k} (w : attachingMap g z ∈ openExterior g) :
    ∃ t, attachingMap f t ∈ openExterior f ∧ c (attachingMap f t) = attachingMap g z ∧
        ∀ {d : N → Y} {e : AttachingMaps k h N} {l : AttachingMaps h k Y},
          FramedSurgery e l d → d (attachingMap e t) = attachingMap l z := by
  rcases z with ⟨i, x, y⟩
  let t := attachingCoordinates (x, y)
  have n := (a.targetAdmissible.mem_openExterior_iff (i := i) (z := t) (attachingCoordinates_closedAttachingDomain _)).mp w
  obtain ⟨j, v⟩ := exists_radialCoordinates n
  have m : ‖t.2‖ ∈ Ioc (0 : ℝ) 1 := ⟨norm_pos_iff.mpr n, attachingCoordinates_closedAttachingDomain _⟩
  refine ⟨indexedAttachment f i (radialCoordinates j x _) (radialCoordinates_mem _ _ m),
    a.sourceAdmissible.mem_openExterior_of_radius_pos _ _ _ m,?_,?_⟩
  · rw [attachingMap_indexedAttachment, a.switchesRadialCoordinates _ _ _ m]; exact congr_arg (g i) v.symm
  · intro d e l b
    exact (b.switchesRadialCoordinates _ _ _ m).trans (congr_arg (l i) v.symm)

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma transferredRegion_marks (w : range (attachingMap f) ⊆ u) : range
    (attachingMap g) ⊆ transferredRegion g f c u := by
  rintro _ ⟨z, rfl⟩
  by_cases n : attachingMap g z ∈ openExterior g
  · obtain ⟨t, q, e, _⟩ := a.image_of_attachment (N := M) (Y := X) n
    exact .inl ⟨_, ⟨w ⟨t, rfl⟩, q⟩, e⟩
  exact .inr (not_not.mp n)
end FramedSurgery

omit [CompactSpace N] [CompactSpace Y] [CompactSpace M] [CompactSpace X] in
/-- Transport a literal chart across surgery. -/
lemma CollarComparison.image_transferredRegion [Nonempty M]
    (w : CollarComparison f e u r)
    (a : FramedSurgery f g c) (b : FramedSurgery e l d) :
    ∃ t : X → Y, CollarComparison g l (transferredRegion g f c u) t ∧
      (∀ x ∈ u ∩ openExterior f, t (c x) = d (r x)) ∧
      t '' transferredRegion g f c u = transferredRegion l e d (r '' u) := by
  obtain ⟨n, q, j, _⟩ := a.swap
  let G := u ∩ openExterior f
  let K := transferredRegion g f c u ∩ openExterior g
  have v : MapsTo n K G := by
    rintro x ⟨m, k⟩
    obtain ⟨t, g, rfl⟩ := m.resolve_right k
    rwa [j g.2]
  have R : MapsTo (r ∘ n) K (openExterior e) := by
    intro z h; exact (w.mem_openExterior_iff (v h).1).mpr (v h).2
  have e₀ : (r ∘ n) '' K = r '' u ∩ openExterior e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, m, rfl⟩; exact ⟨⟨_, (v m).1, rfl⟩, R m⟩
    rintro _ ⟨⟨x, m, rfl⟩, k⟩
    have y := (w.mem_openExterior_iff m).mp k
    exact ⟨_, ⟨(a.transferredRegion_openExterior y).mpr m, a.maps y⟩, congr_arg r (j y)⟩
  have y := a.transferredRegion_marks w.containsAttachments
  obtain ⟨t, hy, i, m, t₁⟩ := extend_across_cores a.targetAdmissible b.targetAdmissible y
    (((q.diffeoOn.mono inter_subset_right).join w.diffeoOn (fun _ h => (v h).1)).join b.diffeoOn R)
    (b.maps.comp R)
    (fun z h => by
      obtain ⟨p, m, h', e₁⟩ := a.image_of_attachment (N := N) (Y := Y) h
      simp [comp_apply,← h', j m, w.agreesOnAttachments, e₁ b])
  refine ⟨t, ⟨y, m, hy⟩, fun x u => ?_,?_⟩
  · rw [i (a.maps u.2), comp_apply, comp_apply, j u.2]
  · rw [t₁, image_comp, e₀]

end DifferentialTopology.Handles

end

end

end OAI
