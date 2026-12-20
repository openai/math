module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.TermLength
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Region

/-!
# Eliminating fresh axes

Compare a joint width and the Schur elimination on base axes.
If fresh capacity is positive, the joint width dominates a split width
still with positive fresh capacity, and with base width arbitrarily
close to the elimination.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open HMat
open scoped Classical

variable {T : Tower} {C : Sheet}

/-- Base + fresh comparison data. -/
structure Elimination (W : World T C) (s : Finset ℕ) where
  t : Finset ℕ
  F : Face
  A : HMat ℕ
  B : HMat ℕ
  M : QMat ℕ ℕ
  disjoint : Disjoint s t
  has : W.Has s
  fresh : W.At t F B
  left : W.Valid s A
  cross : W.k.Cross s t M

variable {W : World T C} {s : Finset ℕ}

namespace Elimination

variable (e : Elimination W s)

/-- Width on both sets of axes. -/
def joint : HMat ℕ := e.A + e.B + (2 : ℝ) • e.M.herm

/-- Elimination on base axes. -/
def base : HMat ℕ :=
  e.A - ((diagId e.t).tinv e.F.cost e.B).push e.M

/-- Fresh capacity multiplier. -/
def weight : ℝ := (diagId e.t).capacity e.F.cost e.B

theorem valid_base : W.Valid s e.base :=
  e.left.sub (e.cross.push
    (e.fresh.valid.tinv e.fresh.face.kvalid e.fresh.face.kcost))

theorem valid_joint : W.Valid (s ∪ e.t) e.joint :=
  (e.left.add_union e.fresh.valid).add ((e.cross.mono
    Finset.subset_union_left Finset.subset_union_right).herm.real_smul _)

theorem test : W.Test s (s ∪ e.t) e.F e.joint :=
  (World.On.append e.has e.fresh e.disjoint).withWidth e.valid_joint

theorem test_base : W.Test s s ∅ e.base :=
  .base e.has e.valid_base

theorem apart : Disjoint (diagId s).mat.rowSpace (diagId e.t).mat.rowSpace :=
  (QMat.cols_diagId _).disjoint_rowSpace (QMat.cols_diagId _) e.disjoint

variable [RegionTheory]

theorem weight_nonneg : 0 ≤ e.weight :=
  e.fresh.face.kcost.capacity_nonneg _


/-- Capacity formula, eliminating fresh axes first. -/
theorem capacity {G D} (hg : W.IsFace s G) (hd : W.Valid s D) :
    (diagId (s ∪ e.t)).capacity (G ∪ e.F).cost (D + e.joint) =
      e.weight * (diagId s).capacity G.cost (D + e.base) := by
  have hm : e.M.herm = e.M.adj.herm := by
    apply HMat.ext
    rw [mat_herm, mat_herm, QMat.adj_adj, add_comm]
  rw [diagId_union e.disjoint, add_comm (diagId s),
    Face.cost_union (hg.kdisjoint e.fresh.face e.disjoint), add_comm G.cost,
    joint, hm, ← add_assoc, ← add_assoc, add_comm (D + e.A),
    e.fresh.face.kcost.capacity_schur hg.kcost e.apart.symm e.fresh.valid.rowLE_diagId
      (hd.add e.left).rowLE_diagId (QMat.colLE_diagId.mpr e.cross.adj.rows)
      (QMat.rowLE_diagId.mpr e.cross.adj.cols),
    pull_adj, add_sub_assoc]
  rfl

/-- Compare against split centers with the given base width. -/
theorem dominates_width (hp : 0 < e.weight)
    {A} (ha : W.Valid s A) (hs : (diagId s).Strict (e.base - A)) :
    ∃ B, W.Valid e.t B ∧ 0 < (diagId e.t).capacity e.F.cost B ∧ A + B ≤ e.joint := by
  have cap : 0 < (diagId (s ∪ e.t)).capacity e.F.cost (-A + e.joint) := by
    simpa only [Finset.empty_union] using
      show 0 < (diagId (s ∪ e.t)).capacity ((∅ : Face) ∪ e.F).cost (-A + e.joint) by
        rw [e.capacity (WallDom.isFace_empty _) ha.neg, Face.cost_empty,
          capacity_zero_cost, add_comm, ← sub_eq_add_neg]
        exact mul_pos hp ((relDelta_pos (diagId_nonneg _)
          (e.valid_base.sub ha).rowLE_diagId).mpr hs)
  have va := (ha.neg.mono Finset.subset_union_left).add e.valid_joint
  obtain ⟨x, ε, hε, le⟩ :=
    (e.test.ambient.face.kcost.capacity_pos va.rowLE_diagId).mp cap
  refine ⟨ε • diagId e.t - x • e.F.cost, (Kinds.Valid.diagId.real_smul ε).sub
    (e.fresh.face.kvalid.real_smul x), ?_, ?_⟩
  · exact e.fresh.face.kcost.capacity_pos_of_tstrict
      ⟨x, by rw [sub_add_cancel]; exact strict_smul_self _ hε⟩
  · rw [← le_neg_add_iff_add_le, sub_le_iff_le_add]
    refine le_trans ?_ le
    rw [World.tail_all, diagId_union e.disjoint, smul_add]
    exact le_add_of_nonneg_left (smul_nonneg hε.le (diagId_nonneg _))

variable [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]
  [C.Linear KB] [hW : W.Good] {l : Lane C}
include hW

theorem lane (hl : l.Valid W s) :
    (l.X W (s ∪ e.t) e.F e.joint).rk =
      e.weight * (l.X W s ∅ e.base).rk := by
  rw [hl.rk e.test, e.capacity hl.face hl.offset, mul_left_comm, hl.rk_base e.valid_base]

/-- Instead eliminate the base axes first. -/
theorem lane_left (hl : l.Valid W s) :
    (l.X W (s ∪ e.t) e.F e.joint).rk =
      (l.X W s ∅ e.A).rk * (diagId e.t).capacity e.F.cost
        (e.B - ((diagId s).tinv l.face.cost (l.offset + e.A)).pull e.M) := by
  rw [hl.rk e.test, diagId_union e.disjoint,
    Face.cost_union (hl.face.kdisjoint e.fresh.face e.disjoint),
    joint, ← add_assoc, ← add_assoc,
    hl.face.kcost.capacity_schur e.fresh.face.kcost e.apart
      (hl.offset.add e.left).rowLE_diagId e.fresh.valid.rowLE_diagId
      (QMat.colLE_diagId.mpr e.cross.rows) (QMat.rowLE_diagId.mpr e.cross.cols),
    ← mul_assoc, hl.rk_base e.left]

end Elimination
end OAI.NumberTheory.BSD.RADCOM.C05.Post
