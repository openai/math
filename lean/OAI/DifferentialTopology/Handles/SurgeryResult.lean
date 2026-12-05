module

public import OAI.DifferentialTopology.Handles.ChangeFrames
public import OAI.DifferentialTopology.GluedTopology

/-! Construction of the result of surgery and its smooth retraction. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
variable {I : Type} {k h : I → ℕ} {δ : ℝ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

structure SurgeryBijection (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y) :
    Prop where
  exteriorBijection : BijOn c (openExterior f) (openExterior g)
  injectiveOnCore : Injective (fun z : Σ i, unitEuclideanSphere (h i) => coreSphere g z.1 z.2)
  radialSwitch : ∀ i, [Nonempty (unitEuclideanSphere (k i))] →
    ∀ z : attachingChartDomain (h i) (k i), z.2 ≠ 0 → c (f i (swapRadialCoordinates z)) = g i z

omit [TopologicalSpace X] [SmoothRetract X] in
lemma exists_surgeryBijection [Nonempty X] (f : AttachingMaps k h X) (p : (openExterior f).Nonempty) :
    ∃ (Y : Type) (_ : Nonempty Y) (g : AttachingMaps h k Y) (c : X → Y), SurgeryBijection f g c := by
  classical
  let Y := (openExterior f) ⊕ (Σ i, unitEuclideanSphere (h i))
  obtain ⟨y, u⟩ := p
  let c (x : X) : Y := if m : x ∈ openExterior f then Sum.inl ⟨x, m⟩ else Sum.inl ⟨y, u⟩
  let g : AttachingMaps h k Y := fun i z =>
     if v : z.2 = 0 then Sum.inr ⟨i, z.1⟩ else c (f i (radialCoordinates (normalize v) z.1 ‖z.2‖))
  have a (s : Σ i, unitEuclideanSphere (h i)) : coreSphere g s.1 s.2 = Sum.inr s := dite_eq_left rfl
  refine ⟨_, ⟨c y⟩, g, c, ⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · intro x d b
    obtain ⟨i, z, t⟩ := mem_iUnion.mp b
    simp [coreSphere, c, g, d] at t
  · intro x d y e v
    simp [c, d, e] at v
    exact congr_arg Subtype.val (Sum.inl.inj v)
  · rintro (⟨x, d⟩|⟨i, z⟩) u
    · exact ⟨x, d, dite_eq_left d⟩
    exact (u (mem_iUnion.mpr ⟨i, z, a ⟨i, z⟩⟩)).elim
  · rw [show (fun z : Σ i, unitEuclideanSphere (h i) => _) = Sum.inr from funext a]
    exact Sum.inr_injective
  intro i w z p
  simp only [g, dite_eq_right p, turn_radialDirection]

namespace SurgeryBijection
variable (a : SurgeryBijection f g c) (q : ExtendedAttachingMaps f δ)
include a

omit [TopologicalSpace X] [SmoothRetract X] in
lemma interchange_radii (i) (x : unitEuclideanSphere (k i)) (y : unitEuclideanSphere (h i)) {r}
    (d : r ∈ Ioc (0 : ℝ) 1) :
    c (f i (radialCoordinates x y r)) = g i (radialCoordinates y x r) := by
  have : Nonempty (unitEuclideanSphere (k i)) := ⟨x⟩
  have e : (radialCoordinates y x r).2 ≠ 0 := fromPolar_ne (q := (x, r)) d.1
  rw [← a.radialSwitch _ _ e, pivot_radialCoordinates _ _ d.1]

include q

lemma inverse_coordinates {i} [Nonempty (unitEuclideanSphere (k i))]
    {z : attachingChartDomain (h i) (k i)}
    (p : ‖z.2‖ ≤ δ) (n : z.2 ≠ 0)
    {x} (w : x ∈ openExterior f) (e : g i z = c x) : f i (swapRadialCoordinates z) = x := by
  rw [← a.radialSwitch _ _ n] at e
  exact a.exteriorBijection.injOn (q.mem_openExterior ((norm_nonneg _).trans p) i ((norm_swapRadialCoordinates z).le.trans p)
    (swapRadialCoordinates_ne_zero n)) w e

lemma compactHausdorff {i} {z : attachingChartDomain (h i) (k i)} (p : ‖z.2‖ ≤ δ) :
    g i z ∈ openExterior g ↔ z.2 ≠ 0 := by
  constructor
  · rcases z with ⟨y, t⟩; rintro u (rfl : t = 0)
    exact u (mem_iUnion.mpr ⟨i, y, rfl⟩)
  intro n
  have : Nonempty (unitEuclideanSphere (k i)) := ⟨normalize n⟩
  rw [← a.radialSwitch _ _ n]
  exact a.exteriorBijection.mapsTo (q.mem_openExterior ((norm_nonneg _).trans p) i
    ((norm_swapRadialCoordinates z).le.trans p) (swapRadialCoordinates_ne_zero n))

lemma unique_parameters {i j} {z : attachingChartDomain (h i) (k i)}
    {w : attachingChartDomain (h j) (k j)}
    (m : ‖z.2‖ ≤ δ) (n : ‖w.2‖ ≤ δ)
    (e : g i z = g j w) :
    (⟨i, z⟩ : Σ i, attachingChartDomain (h i) (k i)) = ⟨j, w⟩ := by
  have u : z.2 ≠ 0 ↔ w.2 ≠ 0 := by rw [← a.compactHausdorff q m, ← a.compactHausdorff q n, e]
  by_cases x : z.2 ≠ 0
  · have y := u.mp x
    have : Nonempty (unitEuclideanSphere (k i)) := ⟨normalize x⟩
    have : Nonempty (unitEuclideanSphere (k j)) := ⟨normalize y⟩
    have b := (norm_swapRadialCoordinates z).le.trans m
    have d := (norm_swapRadialCoordinates w).le.trans n
    have t := a.inverse_coordinates q m x
       (q.mem_openExterior ((norm_nonneg _).trans n) j d (swapRadialCoordinates_ne_zero y))
       (e.trans (a.radialSwitch _ _ y).symm)
    obtain rfl := q.disjointImages b d t
    have v := (q.diffeoOn _).injOn b d t
    have : Nonempty (unitEuclideanSphere (h i)) := ⟨z.1⟩
    rw [← swapRadialCoordinates_involutive x, v, swapRadialCoordinates_involutive y]
  obtain ⟨v, r⟩ := z; obtain ⟨l, s⟩ := w
  obtain rfl : s = 0 := not_not.mp (mt u.mpr x)
  obtain rfl : r = 0 := not_not.mp x
  have t := a.injectiveOnCore (a₁ := ⟨i, v⟩) (a₂ := ⟨j, l⟩) e
  obtain rfl := congr_arg Sigma.fst t
  rw [sigma_mk_injective t]

/-- Images near the core and near a fixed point of the exterior remain distinct. -/
lemma eventually_ne [Finite I] (v : IsOpen (openExterior f)) (s : 0 < δ)
    {i} (z : attachingChartDomain (h i) (k i)) (m : z.2 = 0) (x) (d : x ∈ openExterior f) :
    ∀ᶠ p in 𝓝 (z,x), g i p.1 ≠ c p.2 := by
  have j : ∀ᶠ p in 𝓝 (z,x), ∀ w ∈ (univ : Set (unitEuclideanSphere (k i))),
      f i (radialCoordinates w p.1.1 ‖p.1.2‖) ≠ p.2 := by
    apply isCompact_univ.eventually_uniform_on_compact
    intro w _
    have u : f i (radialCoordinates w z.1 ‖z.2‖) ≠ x := by
      simpa [m, radialCoordinates] using show coreSphere f i w ≠ x from
        fun e => d (mem_iUnion.mpr ⟨i, w, e⟩)
    by_contra r
    apply u
    push Not at r
    refine tendsto_nhds_unique_of_frequently_eq ?_ (by apply ContinuousAt.tendsto; fun_prop) r
    apply ((q.diffeoOn i).smoothAt _ (show ‖(radialCoordinates w z.1 ‖z.2‖).2‖ ≤ δ by
      simpa [m, radialCoordinates] using s.le)).continuousAt.tendsto.comp
    apply ContinuousAt.tendsto; unfold radialCoordinates; fun_prop
  have o : ContinuousAt (fun p => ‖p.1.2‖) (z, x) := by fun_prop
  filter_upwards [j, o.eventually (gt_mem_nhds (by simpa [m] using s)),
    continuousAt_snd.eventually (v.eventually_mem d)] with p r t n e
  have m := (a.compactHausdorff q t.le).mp (by rw [e]; exact a.exteriorBijection.mapsTo n)
  have : Nonempty (unitEuclideanSphere (k i)) := ⟨normalize m⟩
  exact r _ trivial (a.inverse_coordinates q t.le m n e)

end SurgeryBijection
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

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
variable {I : Type} {k h : I → ℕ} {δ : ℝ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable [Finite I]
namespace SurgeryBijection
variable (a : SurgeryBijection f g c) (q : ExtendedAttachingMaps f δ) (w : 1 < δ) (r : AdmissibleAttachingMaps f)
include a q
open ChartDomain

abbrev openAttachingDomain (δ : ℝ) (n m : ℕ) := {z : attachingChartDomain n m | ‖z.2‖ < δ}

abbrev germ (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y)
    (δ : ℝ) : Option I → ChartDomain Y
  | none => chartDomain c (openExterior f) (closedExterior f)
  | some i => chartDomain (g i) (openAttachingDomain δ (h i) (k i)) (closedAttachingDomain (h i) (k i))

include r in
lemma compatible_exterior_chart (i) : Overlap (germ f g c δ (some i)) (germ f g c δ none) := by
  constructor
  · intro z m x d e
    change g i z = c x at e
    change ‖z.2‖ < δ at m
    have v := (a.compactHausdorff q m.le).mp (e.symm ▸ a.exteriorBijection.mapsTo d)
    have : Nonempty (unitEuclideanSphere (k i)) := ⟨normalize v⟩
    refine ⟨f i ∘ swapRadialCoordinates, a.inverse_coordinates q m.le v d e, (pivot_localDiffeoAt v).join
      ((q.diffeoOn i).localDiffeoAt _ ((norm_swapRadialCoordinates z).le.trans m.le)),?_⟩
    exact (ContinuousAt.eventually_ne continuousAt_snd v).mono fun _ t => a.radialSwitch _ _ t
  rintro (z : attachingChartDomain _ _) (m : ‖z.2‖ < δ) (x : X) d t
  by_cases v : z.2 = 0
  · exact (t (a.eventually_ne q r.isOpen_openExterior ((norm_nonneg _).trans_lt m) z v x d)).elim
  have : Nonempty (unitEuclideanSphere (k i)) := ⟨normalize v⟩
  change g i z = c x
  rw [← a.radialSwitch _ _ v]
  congr 1
  have y := ((q.diffeoOn i).smoothAt _ ((norm_swapRadialCoordinates z).le.trans m.le)).continuousAt.tendsto.comp
    (((pivot_smoothAt v).continuousAt.tendsto).comp (continuous_fst.tendsto (z, x)))
  refine tendsto_nhds_unique_of_frequently_eq y (continuous_snd.tendsto (z, x)) ?_
  have h : ∀ᶠ p in 𝓝 (z,x), ‖p.1.2‖ < δ ∧ p.1.2 ≠ 0 ∧ p.2 ∈ openExterior f := by
    change x ∈ openExterior f at d
    exact ((show ContinuousAt (fun p : attachingChartDomain _ _ × X => ‖p.1.2‖) (z, x) by fun_prop).eventually
      (gt_mem_nhds m)).and
       (((show ContinuousAt (fun p => p.1.2) (z, x) by fun_prop).eventually_ne v).and
         (continuousAt_snd.eventually (r.isOpen_openExterior.eventually_mem d)))
  exact (t.and_eventually h).mono fun _ e =>
    a.inverse_coordinates q e.2.1.le e.2.2.1 e.2.2.2 e.1

variable [CompactSpace X]
include r w

lemma gluingData : GluingData (germ f g c δ) := by
  have o : ∀ i, Valid (germ f g c δ i) := by
    rintro (_|i)
    · exact ⟨r.isOpen_openExterior, r.closed.isCompact, closedExterior_subset_openExterior f, a.exteriorBijection.injOn⟩
    exact ⟨isOpen_lt (continuous_norm.comp continuous_snd) continuous_const,
      compact_closedAttachingDomain _ _, fun _ y => lt_of_le_of_lt y w, fun _ u _ v e =>
      sigma_mk_injective (i := i) (β := fun j => attachingChartDomain (h j) (k j)) (a.unique_parameters q u.le v.le e)⟩
  refine ⟨o,?_,?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      exact overlap_self _ (o i)
    match i, j with
    | some i, none => exact a.compatible_exterior_chart q r i
    | none, some j => exact (a.compatible_exterior_chart q r j).swap
    | none, none => exact overlap_self _ (o _)
    | some i, some j =>
      exact overlap_disj (o _).domainOpen (o _).domainOpen fun _ u _ v t =>
        e (congr_arg (fun z => some z.1) (a.unique_parameters q u.le v.le t))
  intro y
  by_cases d : y ∈ coreImages g
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.mp d
    refine ⟨some i, (u, 0), norm_zero.trans_le ?_, rfl⟩
    exact zero_le_one
  obtain ⟨x, y, rfl⟩ := a.exteriorBijection.surjOn (show y ∈ openExterior g from d)
  rcases exists_interior_preimage f x with m|⟨i, z, m, rfl⟩
  · exact ⟨none, x, m, rfl⟩
  have u := (r.mem_openExterior_iff m.le).mp y
  obtain ⟨v, t⟩ := FramedSurgery.exists_radialCoordinates u
  have k0 := And.intro (norm_pos_iff.mpr u) m.le
  rw [t, a.interchange_radii _ _ _ k0]
  exact ⟨some i, radialCoordinates v _ _, radialCoordinates_mem _ _ k0, rfl⟩

omit q w in
theorem exists_smooth_surgery : ∃ _ : TopologicalSpace Y, ∃ _ :
    SmoothRetract Y, CompactSpace Y ∧ FramedSurgery f g c := by
  obtain ⟨δ, w, q⟩ := r.exists_extension
  obtain ⟨top, m, n, t⟩ := (a.gluingData q w r).exists_glued_retract
  let := top
  let := n
  refine ⟨_, n, m, ⟨r, ExtendedAttachingMaps.admissibleAttachments ⟨?_,?_⟩, t none, a.exteriorBijection.image_eq, a.interchange_radii⟩⟩
  · intro i; exact (t (some i)).mono fun _ h => lt_of_le_of_lt h w
  intro i j z y u v e
  exact congr_arg Sigma.fst (a.unique_parameters q (u.trans w.le) (v.trans w.le) e)

end SurgeryBijection

theorem AdmissibleAttachingMaps.framedSurgery [CompactSpace X] [Nonempty X]
    (a : AdmissibleAttachingMaps f) (p : (openExterior f).Nonempty) :
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ _ : SmoothRetract Y,
      CompactSpace Y ∧ Nonempty Y ∧ ∃ g c, FramedSurgery f (Y := Y) g c := by
  obtain ⟨R, n, g, c, d⟩ := exists_surgeryBijection f p
  obtain ⟨Y, b, l, u⟩ := d.exists_smooth_surgery a
  exact ⟨R, Y, b, l, n, g, c, u⟩

omit [Finite I] in
lemma FramedSurgery.preserves_dimension [TopologicalSpace Y] [SmoothRetract Y]
    {n : ℕ} (p : FramedSurgery f g c) (q : HasDimension X n)
    (d : ∀ i, k i + h i = n+1) : HasDimension Y n := by
  intro y
  by_cases t : y ∈ openExterior g
  · obtain ⟨x, z, rfl⟩ := p.bij.surjOn t
    exact (p.diffeoOn.localDiffeoAt _ z).same.symm.trans (q x)
  obtain ⟨i, x, rfl⟩ := mem_iUnion.mp (not_not.mp t)
  rw [← (p.targetAdmissible.localDiffeoAt i (x, 0) (by simp)).same]
  have := size_attachingChartDomain (x, (0 : euclidean (k i)))
  specialize d i
  omega

end DifferentialTopology.Handles

end

end

end OAI
