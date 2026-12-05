module

public import OAI.DifferentialTopology.Handles.PatchMeridians
public import OAI.DifferentialTopology.MovingPoints

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

variable {K L W U : Set X}

lemma exists_neighborhoods_inter_subset [T2Space X]
   (k : IsCompact K) (l : IsCompact L)
   (w : IsOpen W) (t : K ∩ L ⊆ W) :
    ∃ P Q, IsOpen P ∧ IsOpen Q ∧ K ⊆ P ∧ L ⊆ Q ∧ P ∩ Q ⊆ W := by
 obtain ⟨P, Q, i, j, r, s, d⟩ := SeparatedNhds.of_isCompact_isCompact_isClosed k
    (l.diff w) (l.diff w).isClosed (disjoint_left.mpr fun _ a b => b.2 (t ⟨a, b.1⟩))
 refine ⟨P, Q ∪ W, i, j.union w, r,?_,?_⟩
 · intro x e; by_cases a : x ∈ W
   · exact Or.inr a
   exact .inl (s ⟨e, a⟩)
 rintro x ⟨a, b | c⟩
 · exact (disjoint_left.mp d a b).elim
 exact c

lemma exists_joined_neighborhood [LocallyPathConnectedSpace X]
   (k : IsPreconnected K) (o : IsOpen U) (w : K ⊆ U) :
 ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W,∀ y ∈ W, JoinedIn U x y := by
 rcases K.eq_empty_or_nonempty with e|⟨x, v⟩
 · exact ⟨∅, by simp [e]⟩
 exact ⟨_, o.pathComponentIn x, fun y i =>
     k.induction₂' (JoinedIn U) (fun y j =>
       (eventually_nhdsWithin_of_eventually_nhds
        (o.pathComponentIn y |>.eventually_mem (show y ∈ _ from JoinedIn.refl (w j))))
          |>.mono fun _ t => ⟨t, JoinedIn.symm t⟩)
       (by intros; exact JoinedIn.trans ‹_› ‹_›) v i, fun _ n _ t => (JoinedIn.symm n).trans t⟩

def HasInessentialNeighborhood (V K : Set X) :=
 ∃ A, IsOpen A ∧ K ⊆ A ∧ A ⊆ V ∧ InessentialIn V A

lemma HasInessentialNeighborhood.union [T2Space X] [LocallyPathConnectedSpace X]
   (k : IsCompact K) (l : IsCompact L) (m : IsPreconnected (K ∩ L))
   (b : HasInessentialNeighborhood U K) (c : HasInessentialNeighborhood U L) :
   HasInessentialNeighborhood U (K ∪ L) := by
 obtain ⟨A, r, i, b, a⟩ := b
 obtain ⟨B, s, j, c, e⟩ := c
 obtain ⟨W, o, v, t⟩ := exists_joined_neighborhood m (r.inter s) (inter_subset_inter i j)
 obtain ⟨P, Q, d, d', k, l, w⟩ := exists_neighborhoods_inter_subset k l o v
 exact ⟨_, (r.inter d).union (s.inter d'),
    union_subset_union (subset_inter i k) (subset_inter j l),
    union_subset (inter_subset_left.trans b) (inter_subset_left.trans c),
    fun H h => TrivialHolonomyOn.union h b c (a H h) (e H h) (r.inter d) (s.inter d')
      inter_subset_left inter_subset_left (fun _ i _ j =>
      t _ (w ⟨i.1.2, i.2.2⟩) _ (w ⟨j.1.2, j.2.2⟩))⟩

lemma exists_homotopy_near_compact [SmoothRetract X] {f : X → X}
    (d : ∀ x ∈ K, f x = x) (a : Continuous f) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ HomotopicOn id f U univ := by
 let V := {x | ∀ t ∈ timeInterval, SmoothAt interpolateTriple ((t, x), f x)}
 have i {x} (m : x ∈ K) : x ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    apply isCompact_Icc.eventually_uniform_on_compact
    intro t e
    have s : Continuous (fun p : X × ℝ => ((p.2, p.1), f p.1)) := by fun_prop
    exact (s.tendsto (x, t)).eventually (SmoothAt.eventually (by dsimp; rw [d x m]; exact mix_smoothAt ..))
 refine ⟨_, isOpen_interior, fun _ m => i m, interpolateMaps id f, ⟨?_, mapsTo_univ _ _,?_,?_, by simp⟩⟩
 · intro z v
   exact (SmoothAt.continuousAt (interior_subset v.2 z.1 v.1) |>.comp
      (f := fun p : ℝ × X => ((p.1, p.2), f p.2)) (by fun_prop)).continuousWithinAt
 · exact fun x _ => interpolatePoints_zero ..
 exact fun x _ => interpolatePoints_one ..

variable {Y : Type}
 [TopologicalSpace Y]

variable {f g : Y → X} {S : Set Y} {p : timeParameter → Y}
    {G : Type} [Group G] {H : (timeParameter → X) → G}

lemma IsPathTransport.homotopicOn (h : IsPathTransport U H) (w : HomotopicOn f g S U)
    (a : ContinuousInto p S) (e : p 0 = p 1) (j : H (g ∘ p) = 1) :
     H (f ∘ p) = 1 := by
 obtain ⟨v, t⟩ := w
 have m := h.squareLaw (p := fun z => v (z.1.val, p z.2))
    ⟨t.continuousOn.comp_continuous (f := fun z : timeParameter × timeParameter => (z.1.val, p z.2))
      (continuous_subtype_val.comp continuous_fst |>.prodMk (a.continuous.comp continuous_snd))
       (fun z => ⟨z.1.prop, a.mapsInto _⟩),
       fun z => t.mapsTo (x := (z.1.val, p z.2)) ⟨z.1.prop, a.mapsInto _⟩
         ⟩
 have f₁ (r) : v ((1 : timeParameter).val, p r) = g (p r) := t.final (a.mapsInto r)
 have f₀ (r) : v ((0 : timeParameter).val, p r) = f (p r) := t.initial (a.mapsInto r)
 unfold comp at j
 simp only [e, f₀, f₁, j, mul_one] at m
 exact mul_right_cancel ((m).symm.trans (one_mul _).symm)

lemma HasInessentialNeighborhood.range_hasInessentialNeighborhood [SmoothRetract X] {r : X → Y}
    (a : Continuous f)
   (b : Continuous r) (e : LeftInverse r f)
   (t : SphereExtensionProperty Y 2) : HasInessentialNeighborhood univ (range f) := by
 obtain ⟨V, o, i, w⟩ := exists_homotopy_near_compact (K := range f) (f := f ∘ r)
    (by rintro _ ⟨x, rfl⟩; exact congr_arg _ (e x)) (a.comp b)
 refine ⟨V, o, i, subset_univ _,?_⟩
 intro G _ H h p c l
 exact h.homotopicOn (p := p) w c l (t.trivialForAllTransports (b.comp c.continuous) (congr_arg r l) _
     (h.pullback a.continuousOn (mapsTo_univ f _)))

lemma HasInessentialNeighborhood.sphereExtensionProperty
    (a : HasInessentialNeighborhood (univ : Set X) univ) : SphereExtensionProperty X 2 := by
 obtain ⟨_, _, i, d, j⟩ := a
 exact InessentialIn.fill (j.restrict (subset_univ _) i)

end DifferentialTopology.Handles

end

end

end OAI
