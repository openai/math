module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PathTame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] [T.RankComplete] {r : Regime}

section
variable {I : Type} {u : I → ℝ} {l m : I → Label}
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}

private theorem mid (t : Fin 2 → ℝ) : RChain.sumPref t 1 = t 0 := by
  change RChain.sumPref t (tgt fstV) = _
  rw [RChain.sumPref_step, show src fstV = (fstV : Fin 3) from rfl,
    RChain.sumPref_first, zero_add]
  rfl

private theorem two_chain (hl : RRegular u l) (hm : RRegular u m) :
    RChain u (fun i => Two.edges (l i) (m i)) := by
  constructor
  · apply poly_glue_slices
    intro k
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact hl.poly_K
    · exact hm.poly_K
  · apply poly_glue_slices
    intro k
    rcases show k = fstV ∨ k = 1 ∨ k = lastV by revert k; decide with rfl|rfl|rfl
    · simp only [RChain.sumPref_first]; exact .const ..
    · simp only [mid]; exact hl.exp_neg_a
    · simp only [RChain.sumPref_last, Fin.sum_univ_two]
      exact (hl.mul hm).exp_neg_a
  · apply poly_glue_slices
    intro k
    rcases show k = fstV ∨ k = 1 ∨ k = lastV by revert k; decide with rfl|rfl|rfl
    · simp only [RChain.sumPref_first]; exact .const ..
    · simp only [mid]; exact hl.exp_b
    · simp only [RChain.sumPref_last, Fin.sum_univ_two]
      exact (hl.mul hm).exp_b

private theorem product
    (h : RWt T r u l F) (k : RWt T r u m G)
    (hl : Regular u l) (hm : Regular u m)
    (hc : r ≠ .L → RChain u (fun i => Two.edges (l i) (m i))) :
    RWt T r u (fun i => l i * m i) (fun i => (F i).comp (G i)) := by
  refine (RWt.chain_bound (X := fun i => Two.verts (X i) (Y i) (Z i))
    (l := fun i => Two.edges (l i) (m i))
    (F := fun i => Two.arrows (F i) (G i))
    (.const ..) h.source ?_ (Two.regular hl hm) hc (hl.mul hm)
    (fun _ => Two.chainBound ..)).congr (fun i => Mat.chain_two ..)
  apply RWt.of_slices
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact h
  · exact k

end

theorem ProductImpl.comp {I : Type} {u : I → ℝ} {l m : I → Label}
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    (h : RWt T r u l F) (k : RWt T r u m G)
    (hl : RRegular u l) (hm : RRegular u m) :
    RWt T r u (fun i => l i * m i) (fun i => (F i).comp (G i)) := by
  exact product h k hl.toRegular hm.toRegular (fun _ => two_chain hl hm)

/-- In L, slopes only need to be moderate. -/
theorem ProductImpl.comp_L {I : Type} {u : I → ℝ} {l m : I → Label}
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    (h : RWt T .L u l F) (k : RWt T .L u m G)
    (hl : Regular u l) (hm : Regular u m) :
    RWt T .L u (fun i => l i * m i) (fun i => (F i).comp (G i)) := by
  exact product h k hl hm (fun e => (e rfl).elim)

variable {X Y Z W : DSeq C} {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}

/-- Absolute convergence in rank. -/
theorem ProductImpl.sum_pair (h : IsRMap T r F) (k : IsRMap T r G) :
    F.Pair G ∧ ∀ z x, Summable (fun y => RankCat.rk (F y x ≫ G z y)) := by
  let V := Two.verts X Y Z
  let A := Two.arrows F G
  have hX : RSeq T X := by obtain ⟨_,g⟩ := h; exact g.source
  have ha (i) : IsRMap T r (A i) := by
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact h
    · exact k
  have sm := IsRMap.summable_paths (X := V) ha hX
  refine ⟨(Mat.summablePath_two_iff (X := V) A).mp (fun z x => (sm z x).1), fun z x => ?_⟩
  exact ((MPath.two V x z).summable_iff.mpr (sm z x).2).congr
    (fun y => congrArg RankCat.rk (Mat.pathTerm_two (X := V) A _ _ _))

/-- Triple product summability. -/
theorem ProductImpl.triple (h : IsRMap T r F) (k : IsRMap T r G) (t : IsRMap T r H) :
    F.Triple G H := by
  let V : Fin (3+1) → DSeq C := consV X (Two.verts Y Z W)
  let A : ∀ i, Mat (V (src i)) (V (tgt i)) := consV F (Two.arrows G H)
  have hX : RSeq T X := by obtain ⟨_,g⟩ := h; exact g.source
  have ha (i) : IsRMap T r (A i) := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact h
    · exact k
    · exact t
  exact (Mat.summablePath_three_iff (X := V) A).mp
    (fun z x => (IsRMap.summable_paths (X := V) ha hX z x).1)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
