module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Tip
public import Mathlib.Data.Matrix.Mul

/-!
# Uniform meromorphic splitting

We will use one source of all the coarse bounds on lattice positions:
a meromorphic decomposition of identity with uniform pole bound.
This file gives the abstract splitting notion in terms of subspaces in jet space.
Given such a splitting, elementary contractions transfer scalar interpolation
and separation estimates to the vector case.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

open Jet Matrix

variable {k S ι : Type} [Field k] {n : ℕ}

/-- Interpolation by meromorphic vectors modulo jets of pole ≥ -K,
also preserving any given x-order. -/
def Interpolates (U : Submodule k (ι → Jet k S n)) (K : ℤ) : Prop :=
  ∀ (z : ι → Jet k S n) (r : ℕ), (∀ i, (z i).X r) →
    ∃ y ∈ U, (∀ i, (y i).X r) ∧ z - y ∈ inside (fun _ => K)

/-- Two-ended coarse scalar control. -/
structure ScalarBounds (R : Submodule k (Jet k S n)) (K : ℤ) : Prop where
  approximate (z : Jet k S n) (r : ℕ) (hz : z.X r) :
    ∃ y ∈ R, y.X r ∧ (z - y).Hor (-K)
  separated : ∀ z ∈ R, z.Hor K → z = 0

variable [Fintype ι]

/-- Product compatibilities for vector and covector subspaces. -/
structure DualPair (R : Submodule k (Jet k S n)) (U D : Submodule k (ι → Jet k S n)) : Prop where
  smul : ∀ c ∈ R, ∀ z ∈ U, c • z ∈ U
  dot : ∀ x ∈ D, ∀ z ∈ U, x ⬝ᵥ z ∈ R

variable [DecidableEq ι]

/-- A splitting via columns and rows of bounded pole. -/
structure Split (U D : Submodule k (ι → Jet k S n)) (C : ℤ) where
  τ : Type
  [finite : Fintype τ]
  A : Matrix ι τ (Jet k S n)
  B : Matrix τ ι (Jet k S n)
  mul : A * B = 1
  col_mem (j) : A.col j ∈ U
  row_mem (j) : B.row j ∈ D
  col_hor (j i) : (A.col j i).Hor (-C)
  row_hor (j i) : (B.row j i).Hor (-C)

attribute [instance] Split.finite

variable {R : Submodule k (Jet k S n)} {U D : Submodule k (ι → Jet k S n)}
  {K C : ℤ}

namespace Split
variable (s : Split U D C)

lemma expansion (z : ι → Jet k S n) :
    ∑ j, (s.B.row j ⬝ᵥ z) • s.A.col j = z := by
  calc
    _ = s.A *ᵥ (s.B *ᵥ z) := by
      funext i
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = z := by rw [mulVec_mulVec, s.mul, one_mulVec]

lemma hor_dot (j) {z : ι → Jet k S n} {m : ℤ} (hz : ∀ i, (z i).Hor m) :
    (s.B.row j ⬝ᵥ z).Hor (-C + m) :=
  Bound.sum fun i _ => (s.row_hor j i).mul (hz i)

def mono {C' : ℤ} (h : C ≤ C') : Split U D C' where
  τ := s.τ
  A := s.A
  B := s.B
  mul := s.mul
  col_mem := s.col_mem
  row_mem := s.row_mem
  col_hor j i := (s.col_hor j i).mono (by omega)
  row_hor j i := (s.row_hor j i).mono (by omega)

include s

lemma interpolates (h : DualPair R U D) (hR : ScalarBounds R K) :
    Interpolates U (K + C) := by
  intro z r hz
  choose y hy hyr he using fun j => hR.approximate (s.B.row j ⬝ᵥ z) r
    (Bound.sum fun i _ => (hz i).mul_X_left _)
  refine ⟨∑ j, y j • s.A.col j, U.sum_mem (fun j _ => h.smul _ (hy j) _ (s.col_mem j)), ?_, ?_⟩
  · intro i
    rw [Finset.sum_apply]
    exact Bound.sum fun j _ => (hyr j).mul_X_right _
  · rw [← s.expansion z, ← Finset.sum_sub_distrib]
    refine (inside _).sum_mem (fun j _ => ?_)
    rw [← sub_smul]
    intro i
    change (_ : Jet k S n).Hor (-(K + C))
    rw [neg_add]
    exact (he j).mul (s.col_hor j i)

lemma separated (h : DualPair R U D) (hR : ScalarBounds R K)
    {z : ι → Jet k S n} (hz : z ∈ U) (hi : ∀ i, (z i).Hor (K + C)) :
    z = 0 := by
  have e (j) : s.B.row j ⬝ᵥ z = 0 :=
    hR.separated _ (h.dot _ (s.row_mem j) _ hz) ((s.hor_dot j hi).mono (by omega))
  rw [← s.expansion z]
  simp [e]

/-- Thin. -/
def cutSplit {n' : ℕ} {U' D' : Submodule k (ι → Jet k S n')} (h : n' ≤ n)
    (hU : ∀ z ∈ U, cutVec h z ∈ U') (hD : ∀ z ∈ D, cutVec h z ∈ D') :
    Split U' D' C where
  τ := s.τ
  A := s.A.map (cut h)
  B := s.B.map (cut h)
  mul := by rw [← Matrix.map_mul, s.mul, Matrix.map_one] <;> simp
  col_mem j := hU _ (s.col_mem j)
  row_mem j := hD _ (s.row_mem j)
  col_hor j i := (s.col_hor j i).cut h
  row_hor j i := (s.row_hor j i).cut h

/-- Shift by a Laurent unit (e.g. for a line twist). -/
def scale {U' D' : Submodule k (ι → Jet k S n)}
    {a b : Jet k S n} (hab : a * b = 1)
    (ha : a.Hor (-K)) (hb : b.Hor (-K))
    (hU : ∀ z ∈ U, a • z ∈ U') (hD : ∀ z ∈ D, b • z ∈ D') :
    Split U' D' (K + C) where
  τ := s.τ
  A := a • s.A
  B := b • s.B
  mul := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul, s.mul]
  col_mem j := hU _ (s.col_mem j)
  row_mem j := hD _ (s.row_mem j)
  col_hor j i := by rw [neg_add]; exact ha.mul (s.col_hor j i)
  row_hor j i := by rw [neg_add]; exact hb.mul (s.row_hor j i)

end Split

lemma ScalarBounds.mono (h : ScalarBounds R K) {K' : ℤ} (hle : K ≤ K') :
    ScalarBounds R K' := by
  refine ⟨?_, fun z hz hi => h.separated z hz (hi.mono hle)⟩
  intro z r hz
  obtain ⟨y, hy, hyr, he⟩ := h.approximate z r hz
  exact ⟨y, hy, hyr, he.mono (by omega)⟩

omit [Fintype ι] [DecidableEq ι]

lemma Interpolates.approximate (h : Interpolates U K) (z : ι → Jet k S n) :
    ∃ y ∈ U, z - y ∈ inside (fun _ => K) := by
  obtain ⟨y, hy, _, e⟩ := h z 0 (fun _ => X0 _)
  exact ⟨y, hy, e⟩

lemma Interpolates.at_margins (h : Interpolates U K) {m : ι → ℤ} (hm : ∀ i, K ≤ m i)
    (z : ι → Jet k S n) :
    ∃ y ∈ U, z - y ∈ inside m := by
  obtain ⟨y, hy, e⟩ := h.approximate z
  exact ⟨y, hy, inside_mono hm e⟩

/-- Thinning after intersection. -/
lemma Interpolates.map_cut (h : Interpolates U K) {m : ι → ℤ} (hm : ∀ i, K ≤ m i)
    {n' : ℕ} (hn : n' ≤ n) :
    (U ⊓ inside m).map (cutVec hn) = U.map (cutVec hn) ⊓ inside m := by
  apply le_antisymm
  · rintro _ ⟨z, ⟨hz, hi⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, cutVec_inside hn hi⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hi⟩
    rw [← map_inside_cutVec hn] at hi
    obtain ⟨x, hx, e⟩ := hi
    obtain ⟨y, hy, hy', hiy⟩ := h (z - x) n'
      ((cutVec_eq_zero hn).mp (by rw [map_sub, e, sub_self]))
    refine ⟨z - y, ⟨U.sub_mem hz hy, ?_⟩, ?_⟩
    · rw [sub_right_comm] at hiy
      exact ((inside m).sub_mem_iff_left hx).mp (inside_mono hm hiy)
    · rw [map_sub, (cutVec_eq_zero hn).mpr hy', sub_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
