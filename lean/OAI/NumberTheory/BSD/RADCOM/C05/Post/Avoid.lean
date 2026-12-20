module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Fills
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Rich increments from spare axes

Two axes of each kind outside base axes yield richness of strictly positive
increments. First we get closure via perturbation of rays, then exact
generation by convexity.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Filter Topology

variable {k : Kinds} {s t : Finset ℕ} {S : Submodule ℝ (QRow ℕ)}
  {A : HMat ℕ}

/-- Each kind has an axis in t escaping S. -/
def Escape (k : Kinds) (t : Finset ℕ) (S : Submodule ℝ (QRow ℕ)) : Prop :=
  ∀ c : Bool, ∃ i ∈ t, k i = c ∧ QMat.unitRow i ∉ S


private theorem ray_closure (e : Escape k t S)
    {v : QRow ℕ} (h : k.RayOn t v) {x : ℝ} (hx : 0 ≤ x) :
    x • v.sq ∈ closure {A | Generates k t S A} := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [zero_smul]
    exact subset_closure Generates.zero
  by_cases hv : v ∈ S
  swap; · exact subset_closure (Generates.ray h hv hx)
  obtain ⟨c,g⟩ := h.ray.2
  obtain ⟨i,hi,rfl,ne⟩ := e c
  let u := QMat.unitRow i
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have tr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tv : Tendsto (fun n => v + r n • u) atTop (𝓝 v) := by
    simpa using ((tr.smul_const u).const_add v)
  have ts := (((QMat.continuous_sq.tendsto v).comp tv).const_smul x)
  apply isClosed_closure.mem_of_tendsto ts
  apply Eventually.of_forall
  intro n
  have nr : r n ≠ 0 := by unfold r; positivity
  have nv : v + r n • u ∉ S := by
    simpa only [S.add_mem_iff_right hv, S.smul_mem_iff nr]
  refine subset_closure (Generates.ray ⟨h.cols.add ((QMat.cols_unitRow hi).smul _),
    fun (hz : v + r n • u = 0) => nv (hz ▸ S.zero_mem), k i, g.add ?_⟩ nv hx)
  have q : r n = ((1 / ((n : ℚ)+1) : ℚ) : ℝ) := by push_cast; rfl
  rw [q, Rat.cast_smul_eq_qsmul]
  exact (QMat.Graded.unitRow i).rat_smul _


private theorem steps_closure (e : Escape k t S)
    (h : (k.coord t).Steps true A) :
    A ∈ closure {B | Generates k t S B} := by
  induction h with
  | zero => exact subset_closure Generates.zero
  | tail _ hw ih =>
    exact map_mem_closure₂ continuous_add ih (ray_closure e hw.ray.coord hw.nonneg)
      (fun _ a _ b => Generates.add a b)

-- As in Grid.ShapeCap
private theorem interior_closure_subset {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set V} (h : Convex ℝ U) :
    interior (closure U) ⊆ U := by
  intro x hx
  apply interior_subset
  refine (h.interior_closure_eq_interior_of_nonempty_interior ?_) ▸ hx
  rw [h.interior_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  rw [← (h.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x, hx⟩)]
  exact affineSpan_le.mpr <|
    closure_minimal (subset_affineSpan _ _) (affineSpan ℝ U).closed_of_finiteDimensional


theorem Generates.of_strict [HMat.RegionTheory] (e : Escape k t S)
    (ha : k.Valid t true A) (h : (HMat.diagId t).Strict A) :
    Generates k t S A := by
  let d := k.coord t
  let U := {x : d.space | Generates k t S x}
  have hc : Convex ℝ U :=
    fun _ hx _ hy _ _ h1 h2 _ => (Generates.smul hx h1).add (Generates.smul hy h2)
  let P := {x : d.space | 0 < d.cap ∅ x}
  have ho : IsOpen P :=
    isOpen_lt continuous_const (d.face_empty.continuous_cap.comp continuous_subtype_val)
  have hA : (⟨A, ha.coord⟩ : d.space) ∈ P := ha.coord.cap_empty_pos.mpr h
  refine interior_closure_subset hc (interior_maximal ?_ ho hA)
  intro x hx
  have hv := Shape.mem_space.mp x.prop
  rw [closure_subtype]
  refine closure_mono ?_ (steps_closure e (hv.steps_of_strict (hv.cap_empty_pos.mp hx)))
  exact fun _ hb => ⟨⟨_, (Generates.valid hb).coord⟩, hb, rfl⟩


/-- Two fresh axes of each kind. -/
def Spare (k : Kinds) (s t : Finset ℕ) : Prop :=
  ∀ c, ∃ i ∈ t, ∃ j ∈ t, i ∉ s ∧ j ∉ s ∧ i ≠ j ∧ k i = c ∧ k j = c

open scoped Quaternion

private theorem unit_mem {i j : ℕ} (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j)
    {w : QRow ℕ} (h : QMat.unitRow i ∈ World.rows s ⊔ w.rowSpace) :
    w () i ≠ 0 ∧ w () j = 0 := by
  obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.mp h
  have uc := QMat.rowLE_diagId.mp (QMat.rowLE_iff_mem.mpr hu)
  obtain ⟨x,rfl⟩ := QMat.mem_rowSpace.mp hv
  have val (b) (hb : b ∉ s) :
      x () () * w () b = if b = i then 1 else 0 := by
    have ue : u () b = 0 := by_contra fun h => hb (uc h)
    simpa [QMat.mul_apply_fintype, ue, QMat.unitRow_apply] using
      congrArg (fun z : QRow ℕ => z () b) eq
  have hz : x () () * w () i ≠ 0 := by rw [val i hi, ite_eq_left rfl]; exact one_ne_zero
  have p := mul_ne_zero_iff.mp hz
  exact ⟨p.2, (mul_eq_zero.mp ((val j hj).trans (ite_eq_right (Ne.symm ne)))).resolve_left p.1⟩

theorem Spare.escape (h : Spare k s t) (w : QRow ℕ) :
    Escape k t (World.rows s ⊔ w.rowSpace) := by
  intro c
  obtain ⟨i, hi, j, hj, ni, nj, ne, ki, kj⟩ := h c
  by_cases hm : QMat.unitRow i ∈ World.rows s ⊔ w.rowSpace
  · exact ⟨j, hj, kj, fun hjm =>
      (unit_mem nj ni ne.symm hjm).1 (unit_mem ni nj ne hm).2⟩
  · exact ⟨i, hi, ki, hm⟩

theorem Spare.fills [HMat.RegionTheory] (h : Spare k s t) :
    Fills k s t := by
  intro P hp nn x hx w
  exact Generates.of_strict (h.escape w) (hp.add (Kinds.Valid.diagId.real_smul _))
    ((HMat.strict_smul_self _ hx).mono (le_add_of_nonneg_left nn))


variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length]
  (W : World T C) [hW : W.Good]
include hW

theorem exists_spare {s t : Finset ℕ} (le : s ⊆ t) :
    ∃ r, W.Has r ∧ Disjoint t r ∧ Spare W.k s (t ∪ r) := by
  choose i hi ni using fun c => (W.infinite c).exists_notMem_finset t
  choose j hj nj using fun c => (W.infinite c).exists_notMem_finset (insert (i c) t)
  simp only [Finset.mem_insert, not_or] at nj
  refine ⟨Finset.univ.image i ∪ Finset.univ.image j, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with ⟨c,_,rfl⟩ | ⟨c,_,rfl⟩
    · exact (hi c).1
    · exact (hj c).1
  · rw [Finset.disjoint_left]
    intro a ha h
    simp only [Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨c,_,rfl⟩ | ⟨c,_,rfl⟩
    · exact ni c ha
    · exact (nj c).2 ha
  · intro c
    exact ⟨i c, Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ c))),
      j c, Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ c))),
      fun a => ni c (le a), fun a => (nj c).2 (le a), Ne.symm (nj c).1, (hi c).2, (hj c).2⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Post
