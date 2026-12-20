module

public import OAI.NumberTheory.BSD.AG.Widths.Shear

/-!
# Structured diagonalization of block Hermitian matrices
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

namespace WidthElim

/-- An axis not involved in any off-diagonal coupling (for a Hermitian W). -/
def Isolated (W : Width) (i : Axis) : Prop :=
  ∀ ⦃j⦄, i ≠ j → W i j = 0

lemma Isolated.col (h : Isolated W i) (hw : BlockWidth W) (ne : i ≠ j) : W j i = 0 := by
  rw [← hw.star_apply, h ne, star_zero]

lemma Isolated.rf (h : Isolated W i) : W.rf i = W i i • i.row := by
  ext1 k
  by_cases e : i = k
  · subst k; simp
  · simp [h e, Axis.row_apply, Ne.symm e]

lemma Isolated.pull (h : Isolated W i) (hf : FixedAxis A i) : Isolated (pullW A W) i := by
  intro j ne
  rw [pullW, mul_assoc, hf.star.mul_row]
  change (W * A).rf i j = 0
  rw [rf_mul, h.rf, smul_vecMul, Axis.row_vecMul, hf.rf]
  simp [Axis.row_apply, ne.symm]

lemma isolated_ordinary (hw : RealWidth W) (hi : i.div = false) : Isolated W i :=
  fun _ ne => hw.ordinary hi ne

/-- Allowed change of coordinates at W: preserve its scalar restrictions
and leave isolated axes untouched. -/
structure Adapted (J : Scope) (W A : Width) : Prop where
  supp : A.In J
  block : Block A
  rat : RatBlock W → RatBlock A
  real : RealMatrix W → RealMatrix A
  fixed : ∀ i ∈ J, Isolated W i → FixedAxis A i

lemma Adapted.realSubst (h : Adapted J W A) (hw : RealWidth W) : RealSubst A :=
  h.block.realSubst_of_fixed h.supp.2
    fun i hi hd => h.fixed i hi (isolated_ordinary hw hd)

lemma Adapted.goodSubst (h : Adapted J W A) (hw : GoodWidth W) : GoodSubst A :=
  (h.rat hw.toRatBlock).goodSubst_of_fixed h.supp.2
    fun i hi hd => h.fixed i hi (isolated_ordinary hw.toRealWidth hd)

lemma Adapted.proj : Adapted J W (projW J) :=
  ⟨.proj, .proj, fun _ => .proj, fun _ => .proj, fun _ hi _ => .proj hi⟩

lemma Adapted.mul (ha : Adapted J W A) (hb : Adapted J W B) : Adapted J W (A * B) where
  supp := ha.supp.mul hb.supp
  block := ha.block.mul hb.block
  rat hw := (ha.rat hw).mul (hb.rat hw)
  real hw := (ha.real hw).mul (hb.real hw)
  fixed i hi e := (ha.fixed i hi e).mul (hb.fixed i hi e)

lemma Adapted.transfer (ha : Adapted J W A) (hb : Adapted J (pullW A W) B) :
    Adapted J W B where
  supp := hb.supp
  block := hb.block
  rat hw := hb.rat (hw.pullW (ha.rat hw))
  real hw := hb.real (hw.pullW (ha.real hw))
  fixed i hi e := hb.fixed i hi (e.pull (ha.fixed i hi e))

/-- A change of coordinates together with its inverse. -/
structure Pair (J : Scope) (W A B : Width) : Prop where
  fwd : Adapted J W A
  bwd : Adapted J W B
  mul : A * B = projW J
  rev : B * A = projW J

lemma Pair.proj : Pair J W (projW J) (projW J) :=
  ⟨.proj, .proj, In.proj.2.mul_proj, In.proj.2.mul_proj⟩

lemma Pair.trans {C D : Width} (h : Pair J W A B) (g : Pair J (pullW A W) C D) :
    Pair J W (A * C) (D * B) where
  fwd := h.fwd.mul (h.fwd.transfer g.fwd)
  bwd := (h.fwd.transfer g.bwd).mul h.bwd
  mul := by
    rw [← mul_assoc, mul_assoc A, g.mul, h.fwd.supp.2.mul_proj, h.mul]
  rev := by
    rw [← mul_assoc, mul_assoc D, h.rev, g.bwd.supp.2.mul_proj, g.rev]

lemma Pair.pull_back (h : Pair J W A B) (hs : W.In J) :
    pullW B (pullW A W) = W := by
  rw [pullW_pullW, h.mul, hs.pullW_proj]

private lemma adapted_shear (hi : i ∈ J) (hn : ¬ Isolated W i)
    (hs : x.support ⊆ J) (hb : BlockRow i.color x)
    (hq : RatBlock W → ∀ k, x k ∈ QI) (hr : RealMatrix W → ∀ k, (x k).im = 0)
    (hf : ∀ k, Isolated W k → x k = 0) : Adapted J W (shearW J i x) where
  supp := .shearW hi hs
  block := hb.shearW
  rat hw := RatRow.shearW ⟨hb, hq hw⟩
  real hw := .shearW (hr hw)
  fixed k hk e := .shearW hk (by rintro rfl; exact hn e) (hf k e)

lemma Pair.shear (hi : i ∈ J) (hn : ¬ Isolated W i)
    (hs : x.support ⊆ J) (he : x i = 0) (hb : BlockRow i.color x)
    (hq : RatBlock W → ∀ k, x k ∈ QI) (hr : RealMatrix W → ∀ k, (x k).im = 0)
    (hf : ∀ k, Isolated W k → x k = 0) :
    Pair J W (shearW J i x) (shearW J i (-x)) where
  fwd := adapted_shear hi hn hs hb hq hr hf
  bwd := adapted_shear hi hn (by simpa) hb.neg
    (fun hw k => QI.neg_mem (hq hw k))
    (fun hw k => by simp [hr hw k])
    (fun k e => by simp [hf k e])
  mul := shearW_mul_neg hi hs he
  rev := shearW_neg_mul hi hs he

-- Isolate an axis using its diagonal as pivot.
private lemma isolate (hw : BlockWidth W) (hs : W.In J) (hi : i ∈ J)
    (hd : W i i ≠ 0) : ∃ A B, Pair J W A B ∧ Isolated (pullW A W) i := by
  by_cases hn : Isolated W i
  · exact ⟨_, _, .proj, by rw [hs.pullW_proj]; exact hn⟩
  let x : MarkRow := (-(W i i)⁻¹) • (W.rf i).erase i
  have xe : x i = 0 := by simp [x]
  have xk {k : Axis} (ne : k ≠ i) : x k = -(W i i)⁻¹ * W i k := by
    simp [x, ne]
  have xr {k : Axis} (h : (W i k).im = 0) : (x k).im = 0 := by
    by_cases e : k = i
    · simp [e, xe]
    rw [xk e]
    simp [h, hw.diag_im]
  have xs : x.support ⊆ J := by
    intro k hk
    by_contra e
    apply (Finsupp.mem_support_iff.mp hk)
    rw [xk (by rintro rfl; exact e hi), hs.2 e, mul_zero]
  have xb : BlockRow i.color x := by
    refine ⟨?_, fun h k => xr (hw.real h)⟩
    intro k h
    rw [xk (fun e => h (by rw [e])), hw.cross h.symm, mul_zero]
  have xq (h : RatBlock W) (k : Axis) : x k ∈ QI := by
    by_cases e : k = i
    · simp [e, xe]
    rw [xk e]
    exact QI.mul_mem (QI.neg_mem (QI.inv_mem (h.rat _ _))) (h.rat _ _)
  have xf (k : Axis) (hk : Isolated W k) : x k = 0 := by
    have ne : k ≠ i := by rintro rfl; exact hn hk
    rw [xk ne, hk.col hw ne, mul_zero]
  refine ⟨_, _, .shear hi hn xs xe xb xq (fun h k => xr (h _ _)) xf, ?_⟩
  intro k ne
  rw [hs.pullW_shearW_apply, xe, xk ne.symm]
  simp [hd]

-- An off-diagonal coupling gives a new isolated axis. If the two
-- diagonals are both zero, first shear to produce a pivot.
private lemma improve (hw : BlockWidth W) (hs : W.In J) (ne : i ≠ j)
    (nz : W i j ≠ 0) :
    ∃ A B, Pair J W A B ∧ ∃ k ∈ J, ¬ Isolated W k ∧ Isolated (pullW A W) k := by
  have hi : i ∈ J := by_contra fun e => nz (hs.1 e)
  have hj : j ∈ J := by_contra fun e => nz (hs.2 e)
  have ni : ¬ Isolated W i := fun h => nz (h ne)
  have nj : ¬ Isolated W j := fun h => nz (h.col hw ne.symm)
  by_cases ci : W i i ≠ 0
  · obtain ⟨A, B, p, h⟩ := isolate hw hs hi ci
    exact ⟨A, B, p, i, hi, ni, h⟩
  by_cases cj : W j j ≠ 0
  · obtain ⟨A, B, p, h⟩ := isolate hw hs hj cj
    exact ⟨A, B, p, j, hj, nj, h⟩
  rw [not_ne_iff] at ci cj
  let x := Finsupp.single j (W i j)
  have xj : x j = W i j := Finsupp.single_eq_same
  have xk {k : Axis} (h : k ≠ j) : x k = 0 := by
    simp [x, h.symm]
  have xr (h : (W i j).im = 0) (k : Axis) : (x k).im = 0 := by
    by_cases e : k = j
    · rwa [e, xj]
    simp [xk e]
  have p : Pair J W (shearW J i x) (shearW J i (-x)) := by
    refine .shear hi ni (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hj))
      (xk ne) ⟨?_, fun h => xr (hw.real h)⟩ ?_ (fun h => xr (h _ _)) ?_
    · intro k h
      exact xk (by rintro rfl; exact nz (hw.cross h.symm))
    · intro h k
      by_cases e : k = j
      · rw [e, xj]
        exact h.rat _ _
      simp [xk e]
    · intro k hk
      exact xk (by rintro rfl; exact nj hk)
  have d : pullW (shearW J i x) W j j ≠ 0 := by
    rw [hs.pullW_shearW_apply, xj, ci, cj, ← hw.star_apply i j, zero_add,
      mul_zero, add_zero, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by simpa) nz)
  obtain ⟨A, B, g, h⟩ := isolate (hw.pullW p.fwd.block) p.fwd.supp.2.pullW hj d
  exact ⟨_, _, p.trans g, j, hj, nj, by rwa [pullW_mul]⟩

def Diagonal (W : Width) : Prop := ∀ ⦃i j⦄, i ≠ j → W i j = 0

lemma Diagonal.eq_diag (h : Diagonal W) (hs : W.In J) :
    W = diag J fun i => W i i := by
  ext1 i j
  rw [diag_apply]
  by_cases e : i = j
  · subst j
    by_cases hi : i ∈ J
    · rw [ite_eq_left ⟨hi, rfl⟩]
    · simp [hi, hs.1 hi]
  · simp [e, h e]

/-- Diagonalize, preserving colors, reality and rationality. The mutually
inverse transformations fix isolated axes of W, so in the case of a
RealWidth (resp. GoodWidth) they are RealSubst (resp. GoodSubst). -/
theorem diagonalize (hw : BlockWidth W) (hs : W.In J) :
    ∃ A B, Pair J W A B ∧ Diagonal (pullW A W) := by
  classical
  -- Induct on the set of non-isolated axes in J.
  generalize he : J.filter (fun i => ¬ Isolated W i) = K
  induction K using Finset.strongInductionOn generalizing W with
  | _ K ih =>
    by_cases d : Diagonal W
    · exact ⟨_, _, .proj, by rwa [hs.pullW_proj]⟩
    simp only [Diagonal, not_forall, exists_prop] at d
    obtain ⟨i, j, ne, nz⟩ := d
    obtain ⟨A, B, p, k, hk, nk, gk⟩ := improve hw hs ne nz
    have sub : J.filter (fun i => ¬ Isolated (pullW A W) i) ⊂ K := by
      rw [← he]
      constructor
      · intro l hl
        obtain ⟨hl, nl⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hl, fun h => nl (h.pull (p.fwd.fixed l hl h))⟩
      · intro s
        exact (Finset.mem_filter.mp (s (Finset.mem_filter.mpr ⟨hk, nk⟩))).2 gk
    obtain ⟨C, D, q, g⟩ := ih _ sub (hw.pullW p.fwd.block) p.fwd.supp.2.pullW rfl
    exact ⟨_, _, p.trans q, by rwa [pullW_mul]⟩

end WidthElim
end OAI.NumberTheory.BSD
