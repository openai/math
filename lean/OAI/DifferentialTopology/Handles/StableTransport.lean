module

public import OAI.DifferentialTopology.Handles.RegularChords
public import OAI.DifferentialTopology.Handles.LocalPathsInPatches

namespace OAI

@[expose] public section

/-! Transport along chords, locally stable. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

section
variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

variable {X : Type}[TopologicalSpace X][RegularSpace X] {K : Set X} {f : X → Y}

/-- Homotopy of nearby maps. In a neighborhood it even comes from a single smooth formula. -/
lemma eventually_smooth_interpolation {I : Set ℝ} {U : Set Y}
    (i : IsCompact I) (k : IsCompact K)
    (c : ContinuousOn f K) (o : IsOpen U) (d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ∀t∈I,∀x∈K,
        SmoothAt interpolateTriple ((t, f x), g x) ∧ interpolatePoints t (f x) (g x) ∈ U := by
 have r := (i.prod k).eventually_forall_of_prod_nhdsWithin (m := compactOpenNhds K f)
    (p := fun g z => SmoothAt interpolateTriple ((z.1, f z.2), g z.2) ∧ interpolatePoints z.1 (f z.2) (g z.2) ∈ U)
 refine (r ?_).mono fun g h t e x j => h (t, x) ⟨e, j⟩
 rintro ⟨t, x⟩ p
 rw[nhdsWithin_prod_eq]
 have T : Tendsto (fun z : (X → Y) × (ℝ×X) => ((z.2.1, f z.2.2), z.1 z.2.2))
    (compactOpenNhds K f ×ˢ 𝓝[I] t ×ˢ 𝓝[K] x) (𝓝 ((t, f x), f x)) :=
   ((tendsto_fst.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds).prodMk_nhds
     ((c x p.2).tendsto.comp (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((tendsto_evaluation k (c x p.2)).comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))
 exact T.eventually ((mix_smoothAt _ _).eventually.and
    ((mix_smoothAt _ _).continuousAt.eventually (o.eventually_mem (by rw[interpolateTriple, interpolatePoints_same]; exact d p.2))))

/-- The corresponding continuous homotopy statement. -/
lemma eventually_admissible_interpolation {I : Set ℝ} {U : Set Y}
    (i : IsCompact I) (k : IsCompact K)
    (c : ContinuousOn f K) (o : IsOpen U) (d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ContinuousOn g K→
        ContinuousOn (interpolateMaps f g) (I ×ˢ K) ∧ MapsTo (interpolateMaps f g) (I ×ˢ K) U := by
 filter_upwards[eventually_smooth_interpolation i k c o d] with g a b
 refine ⟨?_, fun _ m => (a _ m.1 _ m.2).2⟩
 have h : ContinuousOn (fun z : ℝ×X => ((z.1, f z.2), g z.2)) (I ×ˢ K) := by
    fun_prop (disch := intro x p; exact p.2)
 exact fun x m =>
    ((a _ m.1 _ m.2).1.continuousAt.comp_continuousWithinAt (f := fun z : ℝ×X => ((z.1, f z.2), g z.2)) (h x m))

end

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

variable {f : timeParameter → X} {A B : Set X} {a b : timeParameter}

lemma HasChordRelation.chordRestriction (j : HasChordRelation U H f)
 (m : IsProductPatch U A) (n : IsProductPatch U B)
 (x : EndpointSegment A f 0 a) (y : EndpointSegment B f 1 b)
 (h : IsPathTransport U H) (k : ExteriorChord U f) :
 ChordRestriction U A B H f a b := by
   obtain ⟨D, l, E, r, _, _, c, d, t⟩ := j
   have u {e : timeParameter} : Tendsto f (𝓝[interiorTimes] e) (𝓝 (f e)) :=
         (k.continuous.tendsto _).mono_left nhdsWithin_le_nhds
   obtain ⟨p, la, lc, ll⟩ := ((endpointSegment_near k.continuous l).and
      ((endpointSegment_near k.continuous (m.isOpen.mem_nhds x.start)).and
        (u.eventually (m.transportValues_subset h x.start k.startOutside l)))).exists
   obtain ⟨q, ra, rc, rr⟩ := ((endpointSegment_near k.continuous r).and
      ((endpointSegment_near k.continuous (n.isOpen.mem_nhds y.start)).and
        (u.eventually (n.transportValues_subset h y.start k.endOutside r)))).exists
   exact ChordRestriction.slide ⟨(t.slide k h c d la ra).toCommutesAfterTransport.of_transportValues_subset ll rr⟩ k h lc rc x y

lemma hasChordRelation_iff
 (m : IsProductPatch U A) (n : IsProductPatch U B)
 (x : EndpointSegment A f 0 a) (y : EndpointSegment B f 1 b)
 (h : IsPathTransport U H) (k : ExteriorChord U f) :
  HasChordRelation U H f ↔ ChordRestriction U A B H f a b :=
   ⟨fun t => t.chordRestriction m n x y h k, fun t => ⟨_, m.isOpen.mem_nhds x.start, _, n.isOpen.mem_nhds y.start,
     _, _, x, y, t⟩⟩

omit [SmoothRetract X] in
lemma CommutesAfterTransport.transport_segment_iff {x y s t : X} {d e g l : G}
 (h : IsPathTransport U H) (m : A ⊆ U) (n : B ⊆ U)
 (i : d ∈ transportValues A H x s) (j : e ∈ transportValues B H y t) (v : d*l = g*e) :
   CommutesAfterTransport A B H x y g ↔ CommutesAfterTransport A B H s t l :=
 ⟨fun a => a.slide h m n i j v, fun a => a.slide h m n ((h.restrict m).inv_mem i)
     ((h.restrict n).inv_mem j)
     (by rw[inv_mul_eq_iff_eq_mul,←mul_assoc, v, mul_inv_cancel_right])⟩

omit [SmoothRetract X] in lemma chordRestriction_def : ChordRestriction U A B H f a b ↔
    CommutesAfterTransport (U ∩ A) (U ∩ B) H (f a) (f b) (H (f ∘ intervalSegment a b)) := ⟨ChordRestriction.toCommutesAfterTransport, fun t => ⟨t⟩⟩

omit [SmoothRetract X] in
lemma chordRestriction_homotopy {r : timeParameter → X} (h : IsPathTransport U H)
 {g : timeParameter×timeParameter → X}
 (i : ContinuousInto g U)
 (l :∀ t, g (0, t) ∈ A) (u :∀ t, g (1, t) ∈ B)
 (c :∀ t, g (t, 0) = f (intervalSegment a b t))
 (d :∀ t, g (t, 1) = r (intervalSegment a b t)) :
    ChordRestriction U A B H f a b ↔ ChordRestriction U A B H r a b := by
 rw[chordRestriction_def, chordRestriction_def]
 have t₁ := (show ContinuousInto (fun t => g (0, t)) (U ∩ A) from
    ⟨i.continuous.comp (by fun_prop), fun t => ⟨i.mapsInto _, l t⟩⟩).leads (H := H)
 have t₂ := (show ContinuousInto (fun t => g (1, t)) (U ∩ B) from
    ⟨i.continuous.comp (by fun_prop), fun t => ⟨i.mapsInto _, u t⟩⟩).leads (H := H)
 rw[c, d, intervalSegment_l] at t₁
 rw[c, d, intervalSegment_r] at t₂
 exact CommutesAfterTransport.transport_segment_iff h inter_subset_left inter_subset_left t₁ t₂ (by
  rw[show f ∘ intervalSegment a b = _ from (funext c).symm, show r ∘ intervalSegment a b = _ from (funext d).symm]
  exact (h.squareLaw i).symm)

def HasProductPatch (U : Set X) (x : X) :=∃ A, x ∈ A ∧ IsProductPatch U A

lemma eventually_hasChordRelation_iff (k : ExteriorChord U f) (o : IsOpen U)
 (x : HasProductPatch U (f 0)) (y : HasProductPatch U (f 1)) :
 ∀ᶠg in compactOpenNhds univ f, ExteriorChord U g→∀{G:Type}[Group G] (H:(timeParameter→X)→G),IsPathTransport U H→
    (HasChordRelation U H g ↔ HasChordRelation U H f) := by
 obtain ⟨A, i, n⟩ := x
 obtain ⟨B, j, m⟩ := y
 obtain ⟨a, l⟩ := (endpointSegment_near k.continuous (n.isOpen.mem_nhds i)).exists
 obtain ⟨b, r⟩ := (endpointSegment_near k.continuous (m.isOpen.mem_nhds j)).exists
 let hit {C : Set timeParameter} (u : IsCompact C) {V : Set X} (o : IsOpen V) (w : MapsTo f C V) :=
       (eventually_admissible_interpolation (show IsCompact timeInterval from isCompact_Icc)
             u k.continuous.continuousOn o w).filter_mono
            (compactOpenNhds_mono (subset_univ _) (fun _ _ => rfl))
 have d : MapsTo f (uIcc a b) U := k.interiorMapsTo.mono (ordConnected_Ioo.uIcc_subset l.interior r.interior)
    Subset.rfl
 filter_upwards [hit isCompact_uIcc o d,
       hit isCompact_uIcc n.isOpen l.mapsTo, hit isCompact_uIcc m.isOpen r.mapsTo] with g p q s e Γ _ H h
 have u := p e.continuous.continuousOn
 have v := (q e.continuous.continuousOn).2
 have z := (s e.continuous.continuousOn).2
 have a': EndpointSegment A g 0 a := ⟨l.interior, fun t w => by simpa using v (x := (1, t)) ⟨one_mem_timeInterval, w⟩⟩
 have b': EndpointSegment B g 1 b := ⟨r.interior, fun t w => by simpa using z (x := (1, t)) ⟨one_mem_timeInterval, w⟩⟩
 have W : ContinuousInto (fun x : timeParameter×timeParameter => (x.2.val, intervalSegment a b x.1)) (timeInterval ×ˢ uIcc a b) :=
      ⟨by fun_prop, fun x => ⟨x.2.prop, intervalSegment_in a b _⟩⟩
 rw[hasChordRelation_iff n m l r h k, hasChordRelation_iff n m a' b' h e, iff_comm]
 exact chordRestriction_homotopy h (W.comp u.1 u.2) (fun t => v ⟨t.prop, by simp⟩)
    (fun t => z ⟨t.prop, by simp⟩) (by simp) (by simp)

structure RegularChord (U : Set X) (f : timeParameter → X) : Prop extends ExteriorChord U f where
 startPatch : HasProductPatch U (f 0)
 endPatch : HasProductPatch U (f 1)

variable {S : Type}[TopologicalSpace S]

lemma hasChordRelation_iff_of_family {g : S → timeParameter → X} {s : Set S}
 (h : IsPathTransport U H) (o : IsOpen U)
 (k : IsPreconnected s) (c : ContinuousOn (uncurry g) (s ×ˢ univ))
 (l :∀ u ∈ s, RegularChord U (g u)) {a b : S} (i : a ∈ s) (j : b ∈ s) :
 HasChordRelation U H (g a) ↔ HasChordRelation U H (g b) := by
 refine k.induction₂' (fun a b => HasChordRelation U H (g a) ↔ HasChordRelation U H (g b))
   ?_ (fun _ _ _ _ _ _ => Iff.trans) i j
 intro x w
 have t : Tendsto g (𝓝[s] x) (compactOpenNhds univ (g x)) := reach_compactOpenNhds (fun y z => by
    rw[←nhdsWithin_prod_eq]
    exact c (x, y) ⟨w, z⟩)
 filter_upwards [t.eventually (eventually_hasChordRelation_iff (l _ w).toExteriorChord o (l _ w).startPatch (l _ w).endPatch),
     self_mem_nhdsWithin] with y u v
 exact ⟨(u (l _ v).toExteriorChord H h).symm, u (l _ v).toExteriorChord H h⟩

end DifferentialTopology.Handles

end

end

end OAI
