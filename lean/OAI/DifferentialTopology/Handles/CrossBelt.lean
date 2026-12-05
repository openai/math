module

public import OAI.DifferentialTopology.Handles.ExteriorDisks

namespace OAI

@[expose] public section

/-! A loop crossing a 1-handle belt geometrically once. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.normalSlice (a : AdmissibleAttachingMaps f)
    (i : I) (x : unitEuclideanSphere (k i)) :
    EmbeddingOn (fun y => f i (x, y)) (closedBall 0 1) := by
  let m : euclidean (h i) → attachingChartDomain (k i) (h i) := fun y => (x, y)
  have d (t) : LeftInverseGerm m Prod.snd t :=
    ⟨by dsimp [m]; fun_prop, by fun_prop, EventuallyEq.rfl⟩
  exact (show EmbeddingOn m (closedBall 0 1) from
    ⟨fun t _ => (d t).immersionAt, (show LeftInverse Prod.snd m from fun _ => rfl).injective.injOn⟩).join
    (a.closedAttachingDomain_diffeoOn i).embeddingOn (fun t q => mem_closedBall_zero_iff.mp q)

variable {e : UniformAttachingMaps Unit 4 1 X}

def CrossesBeltOnce (e : UniformAttachingMaps Unit 4 1 X) (r : unitEuclideanSphere 2 → X) :=
  ∃ x y, TransverseAt (coreSphere e ()) r x y ∧
    ∀ p q, coreSphere e () p = r q → p = x ∧ q = y

omit [CompactSpace X] in
lemma AdmissibleAttachingMaps.exists_embedded_crossing_loop
    (b : AdmissibleAttachingMaps e)
    (h : IsPathConnected (openExterior e))
    (t : HasDimension X 4) :
    ∃ r, EmbeddingOn r univ ∧ CrossesBeltOnce e r := by
  let v : unitEuclideanSphere 4 := pole 3
  obtain ⟨r, n, d, m⟩ := path_embeddingOn h b.isOpen_openExterior t (b.normalSlice () v)
    (fun x => (b.mem_openExterior_iff (i := ()) (z := (v, x.val)) x.unit.le).mpr x.ne)
  let a := splitLastAxis 1
  let z : unitEuclideanSphere 2 := a.pole
  have eq : a.projection z = 0 := by dsimp [z]; rw [← a.zero_stereographic, a.projection_stereographic]
  have k : TransverseAt (coreSphere e ()) r v z := by
    refine transverseAt_axes (((InverseGerms.identity v).localDiffeoAt.prodMap (a.localDiffeoAt_projection (x := z) (by
      rw [show z = a.stereographic 0 by simp [z]]; exact a.stereographic_ne _))).join (b.localDiffeoAt () _
        (by simp [Prod.map, eq]))) (Eventually.of_forall fun v => by simp [coreSphere, Prod.map, eq])
        ?_
    filter_upwards [(openCap_open a 1).mem_nhds (show z ∈ openCap a 1 from
      ⟨0, mem_ball_self zero_lt_one, a.zero_stereographic⟩)] with y l
    obtain ⟨x, h, rfl⟩ := l
    simp only [comp_apply, Prod.map, OrthogonalSplit.projection_stereographic, id_eq]
    exact (show a.stereographic x = stereographicCap (splitLastAxis 1) 1 (⟨x, ball_subset_closedBall h⟩ : unitEuclideanDisk 1)
      from congr_arg a.stereographic (one_smul _ _).symm).symm ▸ d _
  refine ⟨r, n, v, z, k,?_⟩
  intro p q y
  obtain ⟨x, s, rfl⟩ : q ∈ openCap (splitLastAxis 1) 1 := by
    by_contra u
    exact m u (y ▸ mem_coreImages _ _ _)
  have w : r ((splitLastAxis 1).stereographic x) = e () (v, x) := by
    simpa only [stereographicCap, one_smul] using d ⟨x, ball_subset_closedBall s⟩
  obtain ⟨rfl, j⟩ := Prod.mk.inj (b.parameters_eq (z := (p, 0)) (w := (v, x))
    (by simp) (mem_ball_zero_iff.mp s).le (show _ from y.trans w))
  exact ⟨rfl, j ▸ a.zero_stereographic⟩

omit [CompactSpace X] in
lemma CrossesBeltOnce.cancelingPair {f : UniformAttachingMaps Unit 2 3 X}
    (h : CrossesBeltOnce e (coreSphere f ())) :
    ∃ l r, GeometricCancellation (p := 1) (q := 3) e f (.refl X) l r := by
  obtain ⟨x, y, c, d⟩ := h
  exact ⟨fun _ => x, fun _ => y, fun _ => c, fun _ => EventuallyEq.rfl,
    fun _ _ _ _ h => ⟨rfl, d _ _ h⟩⟩
end DifferentialTopology.Handles

end

end

end OAI
