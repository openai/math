module

public import OAI.GeometricTopology.EmbeddedArc.Isotopy

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Topology TopologicalSpace Filter SmoothEmbedding Module
open scoped ContDiff NNReal
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {U K V : Set E}

/-- From finite towers we want the kind of control used in the shrinking step — placement not a
bound on number of intersections. Keep the test localizable in any neighborhood. -/
structure Displaceable (U K : Set E) : Prop where
 compact : IsCompact K
 inside : K ⊆ U
 graph (V : Set E) (u : IsOpen V) (k : K ⊆ V) : ∃ x t, MovableSet U x t ∧ t ⊆ V ∧
    ∀ W : Set E, IsOpen W → t ⊆ W → ∃ q : SmoothHomeomorph E, q.SupportedIn V ∧ MapsTo q K W

omit [Nontrivial E] in
lemma supported_conjugate (q m : SmoothHomeomorph E) (d : m.SupportedIn ((q : E → E)⁻¹' V)) :
    ((q.inverse.compose m).compose q).SupportedIn V := by
 obtain ⟨k, s, c, D⟩ := d
 refine ⟨_, image_subset_iff.mpr s, c.image q.homeomorph.continuous, fun x v =>?_⟩
 change q (m (q.inverse x)) = x; rw [D (q.inverse x) (fun d => v ⟨_, d, q.homeomorph.apply_symm_apply x⟩)]; exact q.homeomorph.apply_symm_apply _

namespace Displaceable
variable (p : Displaceable U K)
include p
omit [Nontrivial E] in
lemma image (q : SmoothHomeomorph E) (u : MapsTo q U V) : Displaceable V (q '' K) where
 compact := p.compact.image q.homeomorph.continuous
 inside := (image_mono p.inside).trans (image_subset_iff.mpr u)
 graph W v h := by
   obtain ⟨x, t, k, b, d⟩ := p.graph (q.homeomorph ⁻¹' W) (v.preimage q.homeomorph.continuous) (image_subset_iff.mp h)
   refine ⟨_, _, k.image q u, image_subset_iff.mpr b, fun A s m => ?_⟩
   obtain ⟨r, m, k'⟩ := d (q.homeomorph ⁻¹' A) (s.preimage q.homeomorph.continuous) (image_subset_iff.mp m)
   refine ⟨_, supported_conjugate q r m,?_⟩; rintro x ⟨y, h, rfl⟩; change q (r (q.inverse (q y))) ∈ _; rw [show q.inverse (q y) = y from q.homeomorph.symm_apply_apply y]; exact k' h
omit [Nontrivial E] in
lemma mono (u : U ⊆ V) : Displaceable V K := by simpa [SmoothHomeomorph.identity] using (p.image (V := V) SmoothHomeomorph.identity (fun _ k => u k))
end Displaceable
variable {ι : Type*} [Finite ι] {p : ι → Set E} (z : ∀ i, Displaceable U (p i))
  (d : Pairwise (Disjoint on p))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma exists_disjoint_neighborhoods (c : Pairwise (Disjoint on p)) (k : ∀ i, IsCompact (p i)) :
    ∃ B : ι → Set E, (∀ i, IsOpen (B i)) ∧ Pairwise (Disjoint on B) ∧ ∀ i, p i ⊆ B i := by
 classical
 have A {i j : ι} (h : i≠j) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Disjoint (thickening ε (p i)) (thickening ε (p j)) := by
   obtain ⟨x, v, g⟩ := (c h : Disjoint (p i) (p j)).exists_thickenings (k i) (k j).isClosed
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds v)] with ε d
   exact g.mono (thickening_mono d.le _) (thickening_mono d.le _) -- check
 have v : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀i j, ∀_:i≠j, Disjoint (thickening ε (p i)) (thickening ε (p j)) := eventually_all.mpr (fun _=>eventually_all.mpr (fun _=> eventually_all.mpr fun h=> A h))
 obtain ⟨y, i, k⟩ := v.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
 exact ⟨fun i => thickening y (p i), fun _ => isOpen_thickening, fun _ _ => i _ _, fun _ => self_subset_thickening k _⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [Finite ι] in
lemma curveUnion_iUnion (f : Finset ι) {t : ι → Set E} (v : ∀ i, CurveUnion E (t i)) :
    CurveUnion E (⋃ i ∈ f, t i) := by
 classical induction f using Finset.induction_on with
 | empty => simp [CurveUnion.none]
 | insert x f _ a => simp_rw [Finset.mem_insert, iUnion_iUnion_eq_or_left]; exact (v x).join a

lemma exists_supported_displacement (o : IsOpen U) (n : 3<Module.finrank ℝ E) {t : ι → E}
    (c : ∀ i, MovableSet U (t i) (p i)) (B : ι → Set E)
   (v : ∀ i, IsOpen (B i)) (i : ∀ j, t j ∈ B j) : Pairwise (Disjoint on p) →
   ∃ q : SmoothHomeomorph E, q.SupportedIn U ∧ ∀ j, MapsTo q (p j) (B j) := by
 classical
 intro D
 let := Fintype.ofFinite ι
 suffices a : ∀ l : Finset ι, ∃ q : SmoothHomeomorph E, q.SupportedIn U ∧ (∀ j ∈ l, MapsTo q (p j) (B j)) ∧
      ∀ j ∉ l, EqOn q id (p j) by
   obtain ⟨q, t, v, d⟩ := a Finset.univ; exact ⟨q, t, fun i => v _ (Finset.mem_univ _)⟩
 intro l
 induction l using Finset.induction_on with
 | empty => exact ⟨_, SmoothHomeomorph.supported_identity, by simp, fun _ _ _ _ => rfl⟩
 | insert x l d a =>
   obtain ⟨q, k, u, m⟩ := a
   let l := Finset.univ.erase x -- shadow
   let K := ⋃ i∈l, q '' p i -- shifted previous AND future backfill
   have L := curveUnion_iUnion l (fun i => CurveUnion.shift (c i).curveUnion q)
   have h : q '' p x = p x := by rw [image_congr (m x d), image_id]
   have g i (j : i ≠ x) : q '' p i ⊆ K := subset_iUnion₂ (s := fun i (_ : i ∈ l) => q '' p i) i (Finset.mem_erase.mpr ⟨j, Finset.mem_univ _⟩)
   obtain ⟨r, a, b⟩ := (c x).exists_displacement n o (v x) (i x) L (by
     rw [disjoint_iUnion_left]; intro i; rw [disjoint_iUnion_left]; intro k
     rw [← h]; exact disjoint_image_of_injective q.homeomorph.injective (D (Finset.ne_of_mem_erase k)))
   have F i (d : i ≠ x) (y : E) (v : y ∈ p i) : r (q y) = q y := a.apply_of_notMem _ (fun t => t.2 (g i d (mem_image_of_mem _ v)))
   refine ⟨q.compose r, k.compose (a.mono sdiff_subset), fun i h y v =>?_, fun i h y v =>?_⟩
   · change r (q y) ∈ _; rcases Finset.mem_insert.mp h with rfl|t
     · rw [show q y = y from m i d v]; exact b v
     rw [F i (fun e => d (e ▸ t)) y v]; exact u _ t v
   exact (F i (fun e => h (by simp [e])) y v).trans (m _ (fun u => h (Finset.mem_insert_of_mem u)) v)

-- combine the *local* preparation squeezes of piths. Doesn't move relative to other apertures.
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem glue_supported_maps {O : ι → Set E} (d : Pairwise (Disjoint on O))
    (q : ι → SmoothHomeomorph E) (u : ∀ i, (q i).SupportedIn (O i)) (v : ∀ i, O i ⊆ U) :
   ∃ k : SmoothHomeomorph E, k.SupportedIn U ∧ ∀ i, EqOn k (q i) (O i) := by
 classical
 let := Fintype.ofFinite ι
 suffices b : ∀ l : Finset ι,∃ k : SmoothHomeomorph E, k.SupportedIn U ∧ (∀ i ∈ l, EqOn k (q i) (O i)) ∧
      ∀ i ∉ l, EqOn k id (O i) by
   obtain ⟨k, v, w, z⟩ := b Finset.univ; exact ⟨k, v, fun i => w _ (Finset.mem_univ _)⟩
 intro s; induction s using Finset.induction_on with
 | empty => exact ⟨_, SmoothHomeomorph.supported_identity, by simp, fun _ _ _ _ => rfl⟩
 | insert x s r a =>
   obtain ⟨k, m, w, z⟩ := a
   refine ⟨k.compose (q x), m.compose ((u _).mono (v _)), fun i l y d' =>?_, fun i l y d' =>?_⟩
   · change q x (k y) = _; rcases Finset.mem_insert.mp l with rfl|l
     · exact congrArg (q i) (z _ r d')
     rw [w _ l d']; exact (u _).apply_of_notMem _ (fun h => disjoint_left.mp (d (fun h : i = x => r (h ▸ l))) (((u i).mem_iff _).2 d') h)
   have F : k y = y := z i (fun t => l (Finset.mem_insert_of_mem t)) d'; change q x (k y) = _; rw [F]; exact
     (u _).apply_of_notMem _ (fun p => disjoint_left.mp (d (fun e : i = x => l (by simp [e]))) d' p)

include z
/-- Simultaneous shrinking of the piths; stencils chosen far enough apart. Rather than having
to include balls already in single-curve statements, pick roots inside arbitrary (pairwise disjoint)
neighborhoods, and do placement relative to those. -/
theorem exists_simultaneous_motion {O : ι → Set E} (g : ∀ i, IsOpen (O i)) (o : IsOpen U)
    (c : ∀ i, O i ⊆ U) (a : ∀ i, p i ⊆ O i)
   (i : Pairwise (Disjoint on O)) (n : 3 < finrank ℝ E) :
   ∃ x : ι → E, (∀ j, x j ∈ O j) ∧ ∀ S : ι → Set E, (∀ i, IsOpen (S i)) → (∀ j, x j ∈ S j) →
     ∃ r : SmoothHomeomorph E, r.SupportedIn U ∧ ∀ j, MapsTo r (p j) (S j) := by
 choose x t P W F using fun i => (z i).graph (O i) (g i) (a i)
 refine ⟨x, fun j => W _ (P j).mem, fun B v w =>?_⟩
 obtain ⟨q, r, h⟩ := exists_supported_displacement o n P B v w (fun l m e => (i e : Disjoint (O l) (O m)).mono (W _) (W _))
 choose d y p using fun j=> F j (q.homeomorph ⁻¹' B j) ((v j).preimage q.homeomorph.continuous) (h j) -- p shadow
 obtain ⟨R, f, D⟩ := glue_supported_maps i d y c
 exact ⟨R.compose q, f.compose r, fun j x e => by change q (R x) ∈ _; rw [D j (a j e)]; exact p j e⟩

end
end GeometricTopology.EmbeddedArc

end

end OAI
