module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pairing
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face

/-!
# Orthogonal faces

The pairing of the two tangent spaces vanishes. Intrinsic, independent
of the chosen tangent bases, insensitive to thicknesses, hereditary to
extensions, automatic for tiny faces. See `Pair.OrthoLift` for functoriality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.DFace

open Matrix

variable {ι : Bool → Type}

def Ortho [∀ b, Finite (ι b)] (f : DFace ι) (p : DPairing ι) : Prop :=
  letI := fun b => Fintype.ofFinite (ι b)
  (f false).tangent ℝ * p * ((f true).tangent ℝ)ᵀ = 0

lemma ortho_iff [∀ b, Fintype (ι b)] {f : DFace ι} {p : DPairing ι} :
    f.Ortho p ↔ (f false).tangent ℝ * p * ((f true).tangent ℝ)ᵀ = 0 := by
  dsimp only [Ortho]
  apply eq_iff_iff.mp
  congr <;> exact Subsingleton.elim ..

section change

variable {α β : Type*}
variable {K : Type*} [Field K] [CharZero K]
variable [∀ b, Fintype (ι b)] {f : DFace ι}

private lemma change_basis [Finite α] [Finite β] {α' β' : Type*}
    {A : Matrix α (ι false) K} {B : Matrix β (ι true) K}
    {A' : Matrix α' (ι false) K} {B' : Matrix β' (ι true) K}
    {p : Matrix (ι false) (ι true) K}
    (hA : (f false).IsTangent A) (hB : (f true).IsTangent B)
    (h : A * p * Bᵀ = 0)
    (hA' : ∀ w ∈ (f false).support, A' *ᵥ w.col.vec K = 0)
    (hB' : ∀ w ∈ (f true).support, B' *ᵥ w.col.vec K = 0) :
    A' * p * B'ᵀ = 0 := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  obtain ⟨X,rfl⟩ := hA.factor_orth hA'
  obtain ⟨Y,rfl⟩ := hB.factor_orth hB'
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X, Matrix.mul_assoc X,
    h, Matrix.mul_zero, Matrix.zero_mul]

private lemma iff_tangent [Finite α] [Finite β]
    {A : Matrix α (ι false) K} {B : Matrix β (ι true) K}
    {p : Matrix (ι false) (ι true) K}
    (hA : (f false).IsTangent A) (hB : (f true).IsTangent B) :
    (f false).tangent K * p * ((f true).tangent K)ᵀ = 0 ↔
      A * p * Bᵀ = 0 := by
  have T0 := (f false).isTangent_tangent K
  have T1 := (f true).isTangent_tangent K
  exact ⟨fun h => change_basis T0 T1 h hA.orth hB.orth,
    fun h => change_basis hA hB h T0.orth T1.orth⟩

lemma Ortho.mul {p : DPairing ι} (h : f.Ortho p)
    {A : Matrix α (ι false) ℝ} {B : Matrix β (ι true) ℝ}
    (hA : ∀ w ∈ (f false).support, A *ᵥ w.col.vec ℝ = 0)
    (hB : ∀ w ∈ (f true).support, B *ᵥ w.col.vec ℝ = 0) :
    A * p * Bᵀ = 0 :=
  change_basis ((f false).isTangent_tangent _) ((f true).isTangent_tangent _) (ortho_iff.mp h) hA hB

lemma ortho_iff_tangent [Finite α] [Finite β] {p : DPairing ι}
    {A : Matrix α (ι false) ℝ} {B : Matrix β (ι true) ℝ}
    (hA : (f false).IsTangent A) (hB : (f true).IsTangent B) :
    f.Ortho p ↔ A * p * Bᵀ = 0 :=
  ortho_iff.trans (iff_tangent hA hB)

private lemma tangent_zero_map {L : Type*} [Field L] [CharZero L]
    {p : Matrix (ι false) (ι true) K} (e : K →+* L) :
    (f false).tangent K * p * ((f true).tangent K)ᵀ = 0 ↔
      (f false).tangent L * p.map e * ((f true).tangent L)ᵀ = 0 := by
  rw [← (f false).tangent_map e, ← (f true).tangent_map e, ← transpose_map,
    ← Matrix.map_mul, ← Matrix.map_mul]
  simp only [← Matrix.ext_iff, Matrix.map_apply, Matrix.zero_apply, map_eq_zero]

lemma ortho_iff_map [Finite α] [Finite β] {p : DPairing ι}
    {A : Matrix α (ι false) K} {B : Matrix β (ι true) K}
    (e : ℝ →+* K)
    (hA : (f false).IsTangent A) (hB : (f true).IsTangent B) :
    f.Ortho p ↔ A * p.map e * Bᵀ = 0 :=
  ortho_iff.trans ((tangent_zero_map e).trans (iff_tangent hA hB))

lemma ortho_rat_iff [Finite α] [Finite β] {p : Matrix (ι false) (ι true) ℚ}
    {A : Matrix α (ι false) K} {B : Matrix β (ι true) K}
    (hA : (f false).IsTangent A) (hB : (f true).IsTangent B) :
    f.Ortho (p.map (Rat.castHom ℝ)) ↔ A * p.map (Rat.castHom K) * Bᵀ = 0 :=
  ortho_iff.trans ((tangent_zero_map _).symm.trans
    ((tangent_zero_map (Rat.castHom K)).trans (iff_tangent hA hB)))

end change

variable [∀ b, Finite (ι b)] {f g : DFace ι} {p : DPairing ι}

lemma Ortho.mono_support (h : f.Ortho p) (hfg : f.support ⊆ g.support) :
    g.Ortho p := by
  let := fun b => Fintype.ofFinite (ι b)
  rw [ortho_iff]
  exact h.mul (fun w hw => ((g false).isTangent_tangent _).orth w
    (support_subset_iff.mp hfg _ hw)) (fun w hw => ((g true).isTangent_tangent _).orth w
    (support_subset_iff.mp hfg _ hw))

lemma Ortho.mono (h : f.Ortho p) (hfg : f ≤ g) : g.Ortho p :=
  h.mono_support (support_subset hfg)

lemma ortho_zero (f : DFace ι) : f.Ortho 0 := by
  let := fun b => Fintype.ofFinite (ι b)
  simp [ortho_iff]

lemma ortho_bot_iff : Ortho ⊥ p ↔ p = 0 := by
  classical
  let := fun b => Fintype.ofFinite (ι b)
  rw [ortho_iff_tangent (Face.isTangent_bot _) (Face.isTangent_bot _)]
  simp

lemma ortho_of_dim_zero (p : DPairing ι) (c : Bool) (h : (f c).dim = 0) : f.Ortho p := by
  let := fun b => Fintype.ofFinite (ι b)
  rw [ortho_iff]
  ext i j
  cases c
  · exact False.elim (by have := i.isLt; omega)
  · exact False.elim (by have := j.isLt; omega)

lemma Tiny.ortho (h : f.Tiny) (p : DPairing ι) : f.Ortho p := by
  by_cases h0 : (f false).dim = 0
  · exact ortho_of_dim_zero p false h0
  · exact ortho_of_dim_zero p true (by unfold Tiny dim at h; omega)

lemma Point.ortho (h : f.Point) (p : DPairing ι) : f.Ortho p := h.tiny.ortho p
lemma Curve.ortho (h : f.Curve) (p : DPairing ι) : f.Ortho p := h.tiny.ortho p

end OAI.NumberTheory.BSD.C05.DFace
