import OAI.Geometry.DifferentialTopology.RetractAtlas
import OAI.Geometry.DifferentialTopology.Surgery.Resizing

/-!
Compare points on the two sides of a framed surgery and prove preservation of manifold dimension.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
variable {I : Type} {k h : I → ℕ} {δ : ℝ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

structure SurgeryCorrespondence (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y) :
    Prop where
  bijOn : BijOn c (coreExterior f) (coreExterior g)
  inj_core : Injective (fun z : Σ i, Sphere (h i) => coreMap g z.1 z.2)
  exchanges : ∀ i, [Nonempty (Sphere (k i))] →
    ∀ z : AttachingModel (h i) (k i), z.2 ≠ 0 → c (f i (swapRadial z)) = g i z

omit [TopologicalSpace X] [SmoothRetract X] in
lemma exists_surgeryCorrespondence [Nonempty X] (f : AttachingMaps k h X)
    (p : (coreExterior f).Nonempty) :
    ∃ (Y : Type) (_ : Nonempty Y) (g : AttachingMaps h k Y) (c : X → Y),
      SurgeryCorrespondence f g c := by
  classical
  let Y := (coreExterior f) ⊕ (Σ i, Sphere (h i))
  obtain ⟨y, u⟩ := p
  let c (x : X) : Y := if m : x ∈ coreExterior f then Sum.inl ⟨x, m⟩ else Sum.inl ⟨y, u⟩
  let g : AttachingMaps h k Y := fun i z =>
     if v : z.2 = 0 then Sum.inr ⟨i, z.1⟩ else c (f i (radialArc (unitDir v) z.1 ‖z.2‖))
  have a (s : Σ i, Sphere (h i)) : coreMap g s.1 s.2 = Sum.inr s := dite_eq_left rfl
  refine ⟨_, ⟨c y⟩, g, c, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x d b
    obtain ⟨i, z, t⟩ := mem_iUnion.mp b
    simp [coreMap, c, g, d] at t
  · intro x d y e v
    simp [c, d, e] at v
    exact congr_arg Subtype.val (Sum.inl.inj v)
  · rintro (⟨x,d⟩|⟨i,z⟩) u
    · exact ⟨x, d, dite_eq_left d⟩
    exact (u (mem_iUnion.mpr ⟨i, z, a ⟨i, z⟩⟩)).elim
  · rw [show (fun z : Σ i, Sphere (h i) => _) = Sum.inr from funext a]
    exact Sum.inr_injective
  intro i w z p
  simp only [g, dite_eq_right p, unitDir_direction]

namespace SurgeryCorrespondence
variable (a : SurgeryCorrespondence f g c) (q : ThickAttachment f δ)
include a

omit [TopologicalSpace X] [SmoothRetract X] in
lemma sends_radial (i) (x : Sphere (k i)) (y : Sphere (h i)) {r} (d : r ∈ Ioc (0 : ℝ) 1) :
    c (f i (radialArc x y r)) = g i (radialArc y x r) := by
  have : Nonempty (Sphere (k i)) := ⟨x⟩
  have e : (radialArc y x r).2 ≠ 0 := ofPolar_ne (q := (x, r)) d.1
  rw [← a.exchanges _ _ e, swapRadial_radialArc _ _ d.1]

include q

lemma swapRadial_eq {i} [Nonempty (Sphere (k i))] {z : AttachingModel (h i) (k i)}
    (p : ‖z.2‖ ≤ δ) (n : z.2 ≠ 0)
    {x} (w : x ∈ coreExterior f) (e : g i z = c x) : f i (swapRadial z) = x := by
  rw [← a.exchanges _ _ n] at e
  exact a.bijOn.injOn (q.mem_coreExterior ((norm_nonneg _).trans p) i
      ((norm_swapRadial_snd z).le.trans p)
    (swapRadial_snd_ne_zero n)) w e

lemma mem_coreExterior_iff {i} {z : AttachingModel (h i) (k i)} (p : ‖z.2‖ ≤ δ) :
    g i z ∈ coreExterior g ↔ z.2 ≠ 0 := by
  constructor
  · rcases z with ⟨y, t⟩; rintro u (rfl : t = 0)
    exact u (mem_iUnion.mpr ⟨i, y, rfl⟩)
  intro n
  have : Nonempty (Sphere (k i)) := ⟨unitDir n⟩
  rw [← a.exchanges _ _ n]
  exact a.bijOn.mapsTo (q.mem_coreExterior ((norm_nonneg _).trans p) i
    ((norm_swapRadial_snd z).le.trans p) (swapRadial_snd_ne_zero n))

lemma injective_charts {i j} {z : AttachingModel (h i) (k i)} {w : AttachingModel (h j) (k j)}
    (m : ‖z.2‖ ≤ δ) (n : ‖w.2‖ ≤ δ)
    (e : g i z = g j w) :
    (⟨i, z⟩ : Σ i, AttachingModel (h i) (k i)) = ⟨j, w⟩ := by
  have u : z.2 ≠ 0 ↔ w.2 ≠ 0 := by rw [← a.mem_coreExterior_iff q m, ← a.mem_coreExterior_iff q n,e]
  by_cases x : z.2 ≠ 0
  · have y := u.mp x
    have : Nonempty (Sphere (k i)) := ⟨unitDir x⟩
    have : Nonempty (Sphere (k j)) := ⟨unitDir y⟩
    have b := (norm_swapRadial_snd z).le.trans m
    have d := (norm_swapRadial_snd w).le.trans n
    have t := a.swapRadial_eq q m x
       (q.mem_coreExterior ((norm_nonneg _).trans n) j d (swapRadial_snd_ne_zero y))
       (e.trans (a.exchanges _ _ y).symm)
    obtain rfl := q.disjoint b d t
    have v := (q.regular _).inj b d t
    have : Nonempty (Sphere (h i)) := ⟨z.1⟩
    rw [← swapRadial_involutive x, v, swapRadial_involutive y]
  obtain ⟨v, r⟩ := z; obtain ⟨l, s⟩ := w
  obtain rfl : s = 0 := not_not.mp (mt u.mpr x)
  obtain rfl : r = 0 := not_not.mp x
  have t := a.inj_core (a₁ := ⟨i, v⟩) (a₂ := ⟨j, l⟩) e
  obtain rfl := congr_arg Sigma.fst t
  rw [sigma_mk_injective t]

/-- The core contains all its limit points. -/
lemma separated [Finite I] (v : IsOpen (coreExterior f)) (s : 0 < δ)
    {i} (z : AttachingModel (h i) (k i)) (m : z.2 = 0) (x) (d : x ∈ coreExterior f) :
    ∀ᶠ p in 𝓝 (z, x), g i p.1 ≠ c p.2 := by
  have j : ∀ᶠ p in 𝓝 (z, x), ∀ w ∈ (univ : Set (Sphere (k i))),
      f i (radialArc w p.1.1 ‖p.1.2‖) ≠ p.2 := by
    apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ)
    intro w _
    have u : f i (radialArc w z.1 ‖z.2‖) ≠ x := by
      simpa [m, radialArc] using show coreMap f i w ≠ x from
        fun e => d (mem_iUnion.mpr ⟨i, w, e⟩)
    by_contra r
    apply u
    push Not at r
    refine tendsto_nhds_unique_of_frequently_eq ?_ (by apply ContinuousAt.tendsto; fun_prop) r
    apply ((q.regular i).smoothAt _ (show ‖(radialArc w z.1 ‖z.2‖).2‖ ≤ δ by
      simpa [m, radialArc] using s.le)).cont.tendsto.comp
    apply ContinuousAt.tendsto; unfold radialArc; fun_prop
  have o : ContinuousAt (fun p => ‖p.1.2‖) (z,x) := by fun_prop
  filter_upwards [j, o.eventually (gt_mem_nhds (by simpa [m] using s)),
    continuousAt_snd.eventually (v.eventually_mem d)] with p r t n e
  have m := (a.mem_coreExterior_iff q t.le).mp (by rw [e]; exact a.bijOn.mapsTo n)
  have : Nonempty (Sphere (k i)) := ⟨unitDir m⟩
  exact r _ trivial (a.swapRadial_eq q t.le m n e)

end SurgeryCorrespondence

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! The result of a framed surgery admits a smooth neighborhood retraction. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
variable {I : Type} {k h : I → ℕ} {δ : ℝ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable [Finite I]
namespace SurgeryCorrespondence
variable (a : SurgeryCorrespondence f g c) (q : ThickAttachment f δ) (w : 1 < δ)
  (r : FramedAttachment f)
include a q
open AtlasPatch

abbrev openRegion (δ : ℝ) (n m : ℕ) := {z : AttachingModel n m | ‖z.2‖ < δ}

abbrev germ (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y)
    (δ : ℝ) : Option I → AtlasPatch Y
  | none => atlasPatch c (coreExterior f) (closedExterior f)
  | some i => atlasPatch (g i) (openRegion δ (h i) (k i)) (attachingRegion (h i) (k i))

include r in
lemma compatible_exterior (i) : Compatible (germ f g c δ (some i)) (germ f g c δ none) := by
  constructor
  · intro z m x d e
    change g i z = c x at e
    change ‖z.2‖ < δ at m
    have v := (a.mem_coreExterior_iff q m.le).mp (e.symm ▸ a.bijOn.mapsTo d)
    have : Nonempty (Sphere (k i)) := ⟨unitDir v⟩
    refine ⟨f i ∘ swapRadial, a.swapRadial_eq q m.le v d e, (regularAt_swapRadial v).compWith
      ((q.regular i).regularAt _ ((norm_swapRadial_snd z).le.trans m.le)), ?_⟩
    exact (ContinuousAt.eventually_ne continuousAt_snd v).mono fun _ t => a.exchanges _ _ t
  rintro (z : AttachingModel _ _) (m : ‖z.2‖ < δ) (x : X) d t
  by_cases v : z.2 = 0
  · exact (t (a.separated q r.isOpen_coreExterior ((norm_nonneg _).trans_lt m) z v x d)).elim
  have : Nonempty (Sphere (k i)) := ⟨unitDir v⟩
  change g i z = c x
  rw [← a.exchanges _ _ v]
  congr 1
  have y := ((q.regular i).smoothAt _ ((norm_swapRadial_snd z).le.trans m.le)).cont.tendsto.comp
    (((smoothAt_swapRadial v).cont.tendsto).comp (continuous_fst.tendsto (z, x)))
  refine tendsto_nhds_unique_of_frequently_eq y (continuous_snd.tendsto (z, x)) ?_
  have h : ∀ᶠ p in 𝓝 (z, x), ‖p.1.2‖ < δ ∧ p.1.2 ≠ 0 ∧ p.2 ∈ coreExterior f := by
    change x ∈ coreExterior f at d
    exact ((show ContinuousAt (fun p : AttachingModel _ _ × X => ‖p.1.2‖)
          (z, x) by fun_prop).eventually
      (gt_mem_nhds m)).and
       (((show ContinuousAt (fun p => p.1.2) (z, x) by fun_prop).eventually_ne v).and
         (continuousAt_snd.eventually (r.isOpen_coreExterior.eventually_mem d)))
  exact (t.and_eventually h).mono fun _ e =>
    a.swapRadial_eq q e.2.1.le e.2.2.1 e.2.2.2 e.1

variable [CompactSpace X]
include r w

lemma atlas : Atlas (germ f g c δ) := by
  have o : ∀ i, Valid (germ f g c δ i) := by
    rintro (_|i)
    · exact ⟨r.isOpen_coreExterior, r.isClosed_closedExterior.isCompact,
          closedExterior_subset_coreExterior f, a.bijOn.injOn⟩
    exact ⟨isOpen_lt (continuous_norm.comp continuous_snd) continuous_const,
      compact_attachingRegion _ _, fun _ y => lt_of_le_of_lt y w, fun _ u _ v e =>
      sigma_mk_injective (i := i) (β := fun j => AttachingModel (h j) (k j)) (a.injective_charts q u.le v.le e)⟩
  refine ⟨o, ?_, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      exact compatible_self _ (o i)
    match i,j with
    | some i,none => exact a.compatible_exterior q r i
    | none,some j => exact (a.compatible_exterior q r j).swap
    | none,none => exact compatible_self _ (o _)
    | some i,some j =>
      exact compatible_disj (o _).isOpen (o _).isOpen fun _ u _ v t =>
        e (congr_arg (fun z => some z.1) (a.injective_charts q u.le v.le t))
  intro y
  by_cases d : y ∈ cores g
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.mp d
    refine ⟨some i, (u, 0), norm_zero.trans_le ?_, rfl⟩
    exact zero_le_one
  obtain ⟨x, y, rfl⟩ := a.bijOn.surjOn (show y ∈ coreExterior g from d)
  rcases exterior_or_interior f x with m|⟨i,z,m,rfl⟩
  · exact ⟨none, x, m, rfl⟩
  have u := (r.mem_coreExterior_iff m.le).mp y
  obtain ⟨v, t⟩ := FramedSurgery.exists_radial_coords u
  have k0 := And.intro (norm_pos_iff.mpr u) m.le
  rw [t, a.sends_radial _ _ _ k0]
  exact ⟨some i, radialArc v _ _, radial_mem_attachingRegion _ _ k0, rfl⟩

omit q w in
theorem exists_smooth_structure :
    ∃ _ : TopologicalSpace Y, ∃ _ : SmoothRetract Y, CompactSpace Y ∧ FramedSurgery f g c := by
  obtain ⟨δ, w, q⟩ := r.exists_thickening
  obtain ⟨top, m, n, t⟩ := (a.atlas q w r).exists_smoothRetract
  let := top
  let := n
  refine ⟨_, n, m, ⟨r, ThickAttachment.framedAttachment ⟨?_, ?_⟩, t none, a.bijOn.image_eq,
        a.sends_radial⟩⟩
  · intro i; exact (t (some i)).mono fun _ h => lt_of_le_of_lt h w
  intro i j z y u v e
  exact congr_arg Sigma.fst (a.injective_charts q (u.trans w.le) (v.trans w.le) e)

end SurgeryCorrespondence

theorem FramedAttachment.exists_surgery [CompactSpace X] [Nonempty X]
    (a : FramedAttachment f) (p : (coreExterior f).Nonempty) :
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ _ : SmoothRetract Y,
      CompactSpace Y ∧ Nonempty Y ∧ ∃ g c, FramedSurgery f (Y := Y) g c := by
  obtain ⟨R, n, g, c, d⟩ := exists_surgeryCorrespondence f p
  obtain ⟨Y, b, l, u⟩ := d.exists_smooth_structure a
  exact ⟨R, Y, b, l, n, g, c, u⟩

omit [Finite I] in
lemma FramedSurgery.preserves_dimension [TopologicalSpace Y] [SmoothRetract Y]
    {n : ℕ} (p : FramedSurgery f g c) (q : HasDimension X n)
    (d : ∀ i, k i + h i = n+1) : HasDimension Y n := by
  intro y
  by_cases t : y ∈ coreExterior g
  · obtain ⟨x, z, rfl⟩ := p.bij.surjOn t
    exact (p.regular.regularAt _ z).dim_eq.symm.trans (q x)
  obtain ⟨i, x, rfl⟩ := mem_iUnion.mp (not_not.mp t)
  rw [← (p.target.regularAt i (x, 0) (by simp)).dim_eq]
  have := localDim_attachingModel (x, (0 : Euclidean (k i)))
  specialize d i
  omega

end

end OAI.Geometry.DifferentialTopology.Surgery
