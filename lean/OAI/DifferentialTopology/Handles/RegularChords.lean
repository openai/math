module

public import OAI.DifferentialTopology.Handles.PathValues

namespace OAI

@[expose] public section

/-! Regular chord constraints. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure CommutesAfterTransport (A B : Set X) (H : (timeParameter → X) → G) (x y : X) (g : G) :
    Prop where
 commute : ∀ {a b}, a ∈ transportValues A H x x → b ∈ transportValues B H y y → Commute a (g ◩ b)

variable {A B D E : Set X} {x y s t : X} {g u d e : G}

lemma CommutesAfterTransport.of_transportValues_subset (c : CommutesAfterTransport A B H x y g)
   (i : transportValues D H x x ⊆ transportValues A H x x)
   (j : transportValues E H y y ⊆ transportValues B H y y) :
   CommutesAfterTransport D E H x y g := ⟨fun a b => c.commute (i a) (j b)⟩
lemma CommutesAfterTransport.restrict (c : CommutesAfterTransport A B H x y g)
   (i : D ⊆ A) (j : E ⊆ B) : CommutesAfterTransport D E H x y g :=
     c.of_transportValues_subset (transportValues_mono i) (transportValues_mono j)

lemma CommutesAfterTransport.slide (c : CommutesAfterTransport A B H x y g)
 (h : IsPathTransport U H) (l : A ⊆ U) (m : B ⊆ U)
 (i : d ∈ transportValues A H x s) (j : e ∈ transportValues B H y t)
 (z : d*u = g*e) :
 CommutesAfterTransport A B H s t u := by
   constructor
   intro a b v w
   have k := c.commute ((h.restrict l).conj_mem i v) ((h.restrict m).conj_mem j w)
   rw[←conj_mul,←z, conj_mul] at k
   exact (MulAut.conj d).injective (by rw[map_mul, map_mul]; exact k.eq)

variable {f : timeParameter → X} {a b r s : timeParameter}

lemma intervalSegment_in (a b t : timeParameter) : intervalSegment a b t ∈ uIcc a b := by
  apply convex_Icc (𝕜 := ℝ) ((min a b).val) ((max a b).val)
      (x := a.val) (y := b.val)
      ⟨show min a b ≤ a from min_le_left .., show a ≤ max a b from le_max_left ..⟩
      ⟨show min a b ≤ b from min_le_right .., show b ≤ max a b from le_max_right ..⟩
      (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring)

abbrev interiorTimes := Ioo (0 : timeParameter) 1

lemma intervalSegment_interiorTimes (x : a ∈ interiorTimes) (y : b ∈ interiorTimes)
    (t : timeParameter) : intervalSegment a b t ∈ interiorTimes :=
 ordConnected_Ioo.uIcc_subset x y (intervalSegment_in a b t)

structure ExteriorChord (U : Set X) (f : timeParameter → X) : Prop where
 continuous : Continuous f
 startOutside : f 0 ∉ U
 endOutside : f 1 ∉ U
 interiorMapsTo : MapsTo f interiorTimes U

lemma ExteriorChord.restrict_segment (k : ExteriorChord U f) (p : a ∈ interiorTimes)
    (q : b ∈ interiorTimes) : ContinuousInto (f ∘ intervalSegment a b) U :=
   ⟨k.continuous.comp (by fun_prop), fun t => k.interiorMapsTo (intervalSegment_interiorTimes p q t)⟩

lemma ExteriorChord.mul_segments (k : ExteriorChord U f) (h : IsPathTransport U H)
  (p : a ∈ interiorTimes) (q : b ∈ interiorTimes) (l : r ∈ interiorTimes) :
  H (f ∘ intervalSegment a b)* H (f ∘ intervalSegment b r) = H (f ∘ intervalSegment a r) := by
  have w := h.squareLaw (show ContinuousInto (fun s : timeParameter×timeParameter =>
    f (intervalSegment (intervalSegment a b s.1) (intervalSegment a r s.1) s.2)) U from
     ⟨k.continuous.comp (by fun_prop), fun s => k.interiorMapsTo (intervalSegment_interiorTimes (intervalSegment_interiorTimes p q _) (intervalSegment_interiorTimes p l _) _)⟩)
  simpa only[intervalSegment_l, intervalSegment_r, intervalSegment_self, h.const _ (k.interiorMapsTo p), one_mul, comp_def] using w

/-- Commutation after transporting between the two ends of a chord. -/
structure ChordRestriction (U A B : Set X) (H : (timeParameter → X) → G) (f : timeParameter → X)
    (a b : timeParameter) : Prop extends
 CommutesAfterTransport (U ∩ A) (U ∩ B) H (f a) (f b) (H (f ∘ intervalSegment a b)) where

structure EndpointSegment (A : Set X) (f : timeParameter → X) (e a : timeParameter) : Prop where
 interior : a ∈ interiorTimes
 mapsTo : MapsTo f (uIcc e a) A

def HasChordRelation (U : Set X) (H : (timeParameter → X) → G) (f : timeParameter → X) : Prop :=
 ∃ A ∈ 𝓝 (f 0), ∃ B ∈ 𝓝 (f 1), ∃ a b : timeParameter, EndpointSegment A f 0 a ∧ EndpointSegment B f 1 b ∧ ChordRestriction U A B H f a b

omit [TopologicalSpace X] in lemma EndpointSegment.start {e} (p : EndpointSegment A f e a) : f e ∈ A := p.mapsTo left_mem_uIcc
omit [TopologicalSpace X] in lemma EndpointSegment.end' {e} (p : EndpointSegment A f e a) : f a ∈ A := p.mapsTo right_mem_uIcc

omit [Group G] in lemma EndpointSegment.bridge
  {e} (p : EndpointSegment A f e a) (q : EndpointSegment A f e r) (k : ExteriorChord U f) :
  H (f ∘ intervalSegment a r) ∈ transportValues (U ∩ A) H (f a) (f r) := by
  have v := k.restrict_segment p.interior q.interior
  exact ⟨_, ⟨v.continuous, fun t => ⟨v.mapsInto t,
   (uIcc_subset_uIcc_union_uIcc (b := e) (intervalSegment_in a r t)).elim
     (fun i => p.mapsTo (uIcc_comm a e ▸ i)) (fun i => q.mapsTo i)⟩⟩, by simp, by simp, rfl⟩

lemma ChordRestriction.slide (t : ChordRestriction U A B H f a b) (k : ExteriorChord U f)
    (h : IsPathTransport U H)
  (p : EndpointSegment A f 0 a) (q : EndpointSegment B f 1 b)
  (j : EndpointSegment A f 0 r) (l : EndpointSegment B f 1 s) :
  ChordRestriction U A B H f r s := by
   exact ⟨t.toCommutesAfterTransport.slide h inter_subset_left inter_subset_left (p.bridge j k) (q.bridge l k)
     ((k.mul_segments h p.interior j.interior l.interior).trans
       (k.mul_segments h p.interior q.interior l.interior).symm)⟩

instance endpointSegment_bot (r : timeParameter) : NeBot (𝓝[interiorTimes] r) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  unfold interiorTimes
  rw [closure_Ioo zero_ne_one]
  exact r.prop

lemma endpointSegment_near (c : Continuous f) {e : timeParameter}
  (i : A ∈ 𝓝 (f e)) :
  ∀ᶠu in 𝓝[interiorTimes] e, EndpointSegment A f e u:=by
  let : LocallyPathConnectedSpace timeParameter := Convex.locallyPathConnectedSpace ℝ (convex_Icc ..)
  obtain ⟨P, ⟨l, w⟩, t⟩ := (locallyConnectedSpace_iff_connected_basis.mp inferInstance e).mem_iff.mp
     (c.tendsto e i)
  filter_upwards[self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds l] with y z j
  exact ⟨z, fun _ u => t (w.ordConnected.uIcc_subset (mem_of_mem_nhds l) j u)⟩

end DifferentialTopology.Handles

end

end

end OAI
