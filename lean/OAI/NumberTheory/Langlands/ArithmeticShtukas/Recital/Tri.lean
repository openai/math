module

public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.Fr.Path

import OAI.NumberTheory.Langlands.Fr.Span

/-! Algebra of triangular frames with two elementary moduli.
Points outside the good set are assigned arbitrary values. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

abbrev Ix := Fin 2
def principal (x : A) : Ideal A := Ideal.span {x}
def J (d : ℝ) (x : A) := principal x ⊔ Cyc.ideal p d

/-- The nondegenerate modulus condition. -/
abbrev OK (x : A) := IsUnit (emb x)

open Matrix Classical in
def tri (c a b : A) : Fr p Ix :=
  if h : OK a ∧ OK b then
    GeneralLinearGroup.mk'' (!![a, 0; c*a, b].map emb) (by
      simpa [det_fin_two] using h.1.mul h.2)
  else 1

variable {c c' a b a' b' : AinfC p} {d : ℝ}

theorem in_principal (x : A) : x ∈ principal x := Ideal.mem_span_singleton_self _
theorem principal_le {x : A} {I : Ideal A} : principal x ≤ I ↔ x ∈ I :=
  Ideal.span_singleton_le_iff_mem _

theorem principal_dvd : principal b ≤ principal a ↔ a ∣ b :=
  principal_le.trans Ideal.mem_span_singleton

theorem principal_mul (a b : A) : principal (a*b) = principal a * principal b :=
  (Ideal.span_singleton_mul_span_singleton ..).symm

theorem J_base : Cyc.ideal p d ≤ J d a := le_sup_right
theorem J_principal : principal a ≤ J d a := le_sup_left
theorem J_self : a ∈ J d a := J_principal (in_principal a)
theorem J_le : J d a ≤ J d b ↔ a ∈ J d b :=
  (sup_le_iff.trans (and_iff_left J_base)).trans principal_le
theorem J_dvd (h : a ∣ b) : J d b ≤ J d a :=
  sup_le_sup (principal_dvd.mpr h) le_rfl
theorem J_one : J d (1 : A) = ⊤ := by simp [J, principal]
theorem mem_J : b ∈ J d a ↔ ∃ y, b - a*y ∈ Cyc.ideal p d := by
  constructor
  · intro h
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨y, by simpa⟩
  · rintro ⟨y,hy⟩
    simpa using add_mem (J_base hy) ((J d a).mul_mem_right y J_self)

theorem ok_one : OK (1 : A) := by simp [OK]

theorem tri_val (ha : OK a) (hb : OK b) :
    (tri c a b).val = !![a, 0; c*a, b].map emb := by
  rw [tri, dite_eq_left ⟨ha,hb⟩]
  rfl

theorem tri_det (ha : OK a) (hb : OK b) :
    (tri c a b).val.det = emb (a*b) := by
  simp [tri_val ha hb, Matrix.det_fin_two]

theorem tri_top (ha : OK a) (hb : OK b) : SubAt d (tri c a b) 1 := by
  simp [SubAt, IntM, tri_val ha hb]

def col : (Ix → A) →ₗ[A] (Ix → R) := cols (1 : Matrix Ix Ix R)

theorem col_apply (x : Ix → A) (i) : col x i = emb (x i) := by
  simp [col, cols_apply]

theorem col_deep {x : Ix → A} :
    col x ∈ deep p Ix d ↔ ∀ i, x i ∈ Cyc.ideal p d := by
  simp [mem_deep, col_apply, Fr.ideal, Cyc.ideal]

open Matrix in
theorem col_mem (ha : OK a) (hb : OK b) {x : Ix → A} :
    col x ∈ span d (tri c a b) ↔
      x 0 ∈ J d a ∧ x 1 - c * x 0 ∈ J d b := by
  let g (y : Ix → A) : Ix → A := ![a*y 0,c*(a*y 0)+b*y 1]
  have cg (y : Ix → A) : cols (tri c a b).val y = col (g y) := by
    ext i
    fin_cases i <;>
      simp [tri_val ha hb, cols_apply, mulVec, dotProduct, Fin.sum_univ_two,
        col_apply, g, mul_assoc]
  have h : col x ∈ span d (tri c a b) ↔ ∃ y, col (x - g y) ∈ deep p Ix d := by
    constructor
    · intro hx
      obtain ⟨_,⟨y,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp hx
      exact ⟨y, by simpa [map_sub, ← e, cg]⟩
    · rintro ⟨y,hy⟩
      exact Submodule.mem_sup.mpr ⟨_, ⟨y,rfl⟩, _, hy, by simp [cg]⟩
  simp only [h, col_deep, mem_J]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨y 0,hy 0⟩, y 1, by
      rw [show x 1 - c*x 0 - b*y 1 = (x 1 - (g y) 1) - c*(x 0 - (g y) 0) by simp [g]; ring]
      exact sub_mem (hy 1) (Ideal.mul_mem_left _ _ (hy 0))⟩
  · rintro ⟨⟨y,h0⟩, z, h1⟩
    refine ⟨![y,z], fun i => ?_⟩
    fin_cases i
    · exact h0
    · rw [Pi.sub_apply]
      change x 1 - (c*(a*y) + b*z) ∈ _
      rw [show x 1 - (c*(a*y) + b*z) = (x 1 - c*x 0 - b*z) + c*(x 0 - a*y) by ring]
      exact add_mem h1 (Ideal.mul_mem_left _ _ h0)

theorem row_mem (hb : OK b) {x : Ix → A} :
    col x ∈ span d (tri c 1 b) ↔ x 1 - c * x 0 ∈ J d b := by
  simp [col_mem ok_one hb, J_one]

theorem diag_mem (hb : OK b) {x : Ix → A} :
    col x ∈ span d (tri 0 b b) ↔ x 0 ∈ J d b ∧ x 1 ∈ J d b := by
  simp [col_mem hb hb]

theorem row_raw (hb : OK b) (e : GL Ix ℚ_[p]) (w) :
    w ∈ raw 1 e (tri c 1 b) d ↔ ∃ x, x 1 - c * x 0 ∈ J d b ∧ dp 1 e x = w := by
  simp [raw, shape, show cols 1 = col (p := p) from rfl, row_mem hb]

theorem col_test {M N : Fr p Ix} (h : SubAt d M 1)
    (H : ∀ x, col x ∈ span d M → col x ∈ span d N) : SubAt d M N := by
  apply span_le.mp
  intro v hv
  obtain ⟨_,⟨x,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp (h.span hv)
  exact add_mem (H x (by simpa [col] using sub_mem hv (deep_le_span hw))) (deep_le_span hw)

theorem row_sub (hb : OK b) (hb' : OK b')
    (h : b ∈ J d b') (he : c - c' ∈ J d b') :
    SubAt d (tri c 1 b) (tri c' 1 b') := by
  apply col_test (tri_top ok_one hb)
  intro x hx
  rw [row_mem hb', show x 1 - c'*x 0 = x 1 - c*x 0 + (c - c')*x 0 by ring]
  exact add_mem (J_le.mpr h ((row_mem hb).mp hx)) (Ideal.mul_mem_right _ _ he)

theorem diag_row (ha : OK a) (hb : OK b) (h : a ∈ J d b) :
    SubAt d (tri 0 a a) (tri c 1 b) := by
  apply col_test (tri_top ha ha)
  intro x hx
  obtain ⟨h0,h1⟩ := (diag_mem ha).mp hx
  exact (row_mem hb).mpr (J_le.mpr h (sub_mem h1 (Ideal.mul_mem_left _ _ h0)))

theorem diag_sub (ha : OK a) (hb : OK b) (h : a ∈ J d b) :
    SubAt d (tri 0 a a) (tri 0 b b) :=
  col_test (tri_top ha ha) fun _ hx =>
    (diag_mem hb).mpr (((diag_mem ha).mp hx).imp (fun u => J_le.mpr h u) (fun u => J_le.mpr h u))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
