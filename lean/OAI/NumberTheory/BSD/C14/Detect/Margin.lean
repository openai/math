module

public import OAI.NumberTheory.BSD.C14.Detect.Scales
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.AG.Widths.Sq
public import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.FMat.Spectral
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C14.Detect
open FMat Mixed

structure Plane where
  s : Sizes
  y : Axis
  v : Axis
  ne : y ≠ v

namespace Plane
variable (P : Plane)

def graph (k : ℤ) : MarkRow := P.v.row - k • P.y.row

def tor : MarkRow := P.s.M • P.y.row

def gcost (k : ℤ) : Width := P.s.a • outer (P.graph k)

def tcost (b : ℚ) : Width := b • outer P.tor

lemma tcost_eq (b : ℚ) : P.tcost b = (b*P.s.M^2) • P.y.sq := by
  rw [tcost, tor, ← Nat.cast_smul_eq_nsmul ℚ, outer_smul_of_trivial, smul_smul]

lemma gcost_nonneg (k : ℤ) : 0 ≤ P.gcost k :=
  smul_nonneg P.s.a_pos.le (outer_nonneg _)

lemma sum_gcost :
    ∑ k ∈ P.s.tests, P.gcost k = P.s.f • P.v.sq + P.s.spread • P.y.sq := by
  have h (k : ℤ) :
      P.gcost k = P.s.a • P.v.sq + (P.s.a * (k:ℚ)^2) • P.y.sq -
        (P.s.a * (k:ℚ)) • crossW P.v.row P.y.row := by
    rw [gcost, graph, ← Int.cast_smul_eq_zsmul ℚ, outer_sub,
      outer_smul_of_trivial, crossW_smul_right, smul_sub, smul_add,
      smul_smul, smul_smul]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.sum_smul, ← Finset.sum_smul, ← Sizes.spread, ← Finset.mul_sum, ← Int.cast_sum,
    P.s.sum_tests, Int.cast_zero, mul_zero, zero_smul, sub_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, P.s.card_mul_a]

/-- Shapes in this plane (allow auxiliary variables). -/
structure OnPlane (S : Shape) : Prop extends S.Valid where
  axes : S.z = {P.y} ∪ {P.v}

/-- Leaves at least `b` in y after subtracting graph costs for K. -/
structure Margin (S : Shape) (K : Finset ℤ) (b : ℚ) : Prop extends P.OnPlane S where
  reserve : b • P.y.sq + ∑ k ∈ K, P.gcost k ≤ S.marker

/-- Full reserve needed for torsion. -/
def B : ℚ := P.s.r * P.s.M ^ 2

variable {P} {S : Shape} {K : Finset ℤ} {b c : ℚ} {k : ℤ}

namespace OnPlane
variable (h : P.OnPlane S)
include h

lemma y_mem : P.y ∈ S.z := by rw [h.axes]; simp

lemma v_mem : P.v ∈ S.z := by rw [h.axes]; simp

lemma ycost (e : ℚ) : GoodWidthIn S.z (e • P.y.sq) :=
  (h.row_z h.y_mem).outer.qsmul h.unif_z.2 e

lemma gcost (k : ℤ) : GoodWidthIn S.z (P.gcost k) :=
  ((h.row_z h.v_mem).sub ((h.row_z h.y_mem).zsmul k)).outer.qsmul h.unif_z.2 _

lemma dec {d : Width} (hd : GoodWidthIn S.z d) : P.OnPlane (S.dec d) :=
  ⟨h.dec_z hd, h.axes⟩

lemma margin {w : ℚ} (hw : 0 ≤ w)
    (hmark : S.marker = P.s.wide w • P.y.sq + P.s.f • P.v.sq) :
    P.Margin S P.s.tests (P.B + P.s.h) := by
  refine ⟨h, ?_⟩
  rw [hmark, P.sum_gcost, add_comm (P.s.f • _), ← add_assoc, ← add_smul,
    add_comm _ P.s.spread, ← add_assoc]
  exact add_le_add
    (smul_le_smul_of_nonneg_right (P.s.wide_gt hw).le (outer_nonneg _)) le_rfl

end OnPlane

namespace Margin

lemma graph_insert (h : P.Margin S (insert k K) b) (hk : k ∉ K) :
    P.Margin (S.dec (P.gcost k)) K b := by
  refine ⟨h.dec (h.gcost k), ?_⟩
  rw [Shape.dec_z_marker (h.gcost k).2, le_sub_iff_add_le, add_assoc,
    add_comm _ (P.gcost k), ← Finset.sum_insert hk]
  exact h.reserve

variable (h : P.Margin S K b)
include h

lemma mono (hc : c ≤ b) : P.Margin S K c :=
  ⟨h.toOnPlane,
   (add_le_add (smul_le_smul_of_nonneg_right hc (outer_nonneg _)) le_rfl).trans h.reserve⟩

lemma site {a : ℚ} (hc : c + a ≤ b) :
    P.Margin (S.dec (a • P.y.sq)) K c := by
  refine ⟨h.dec (h.ycost a), ?_⟩
  rw [Shape.dec_z_marker (h.ycost a).2, le_sub_iff_add_le, add_right_comm, ← add_smul]
  exact (h.mono hc).reserve

lemma tor {a : ℚ} (hc : c + a*P.s.M^2 ≤ b) :
    P.Margin (S.dec (P.tcost a)) K c := by
  rw [tcost_eq]
  exact h.site hc

lemma pays2 (hb : 0 ≤ b) {l : ℤ} (hk : k ∈ K) (hl : l ∈ K) (hne : k ≠ l) :
    P.gcost k + P.gcost l ≤ S.marker :=
  le_trans (by
    rw [zero_smul, zero_add, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hl))
      (fun _ _ _ => P.gcost_nonneg _))
    (h.mono hb).reserve

lemma pays1 (hk : k ∈ K) : P.gcost k + b • P.y.sq ≤ S.marker := by
  rw [add_comm]
  exact (add_le_add le_rfl (Finset.single_le_sum
      (fun i _ => P.gcost_nonneg i) hk)).trans h.reserve

end Margin
end Plane
end OAI.NumberTheory.BSD.C14.Detect
