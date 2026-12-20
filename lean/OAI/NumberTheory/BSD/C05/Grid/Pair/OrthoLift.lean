module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Ortho
public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift

/-!
# Transport orthogonality

A face is orthogonal iff its lift is orthogonal for the lifted pairing;
joining faces with a split pairing takes orthogonality to conjunction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

open Matrix

private lemma ann_lift_iff {I J α : Type} [Fintype I] [Fintype J]
    (f : Face I ℝ) (e : QEmb I J) (A : Matrix α J ℝ) :
    (∀ w ∈ (f.lift e).support, A *ᵥ w.col.vec ℝ = 0) ↔
      ∀ w ∈ f.support, (A * e.M ℝ) *ᵥ w.col.vec ℝ = 0 := by
  have h (w : Wall I) : (A * e.M ℝ) *ᵥ w.col.vec ℝ = 0 ↔
      A *ᵥ (w.push e).col.vec ℝ = 0 := by
    rw [← mulVec_mulVec, Col.M_mulVec_vec, mulVec_smul, smul_eq_zero_iff_right
      (Rat.cast_ne_zero.mpr (w.col.factor_pos e).ne')]
    rcases w.col_push_parallel e with hp|hp <;> simp [hp, mulVec_neg]
  constructor
  · exact fun ha w hw => (h w).mpr (ha _ ((Face.push_mem_support_lift ..).mpr hw))
  · intro ha w hw
    obtain ⟨u,hu,rfl⟩ := Face.mem_support_lift.mp hw
    exact (h u).mp (ha u hu)

private lemma exists_test {I J α : Type} [Fintype I] [Fintype J]
    (e : QEmb I J) (A : Matrix α I ℝ) :
    ∃ B, B * e.M ℝ = A := by
  classical
  obtain ⟨L,hL⟩ := e.exists_left
  refine ⟨A * L.map (Rat.castHom ℝ), ?_⟩
  rw [Matrix.mul_assoc, QEmb.M, ← Matrix.map_mul, hL]
  simp

variable {ι κ σ : Bool → Type}

private lemma test_lift [∀ b, Fintype (ι b)] [∀ b, Fintype (κ b)]
    (p : DPairing ι) (e : DEmb ι κ) {α β : Type}
    (A : Matrix α (κ false) ℝ) (B : Matrix β (κ true) ℝ) :
    A * p.lift e * Bᵀ =
    (A * (e false).M ℝ) * p * (B * (e true).M ℝ)ᵀ := by
  simp [DPairing.lift_eq, Matrix.mul_assoc]

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

namespace DFace

lemma ortho_lift_iff (f : DFace ι) (p : DPairing ι) (e : DEmb ι κ) :
    (f.lift e).Ortho (p.lift e) ↔ f.Ortho p := by
  let := fun b => Fintype.ofFinite (ι b)
  let := fun b => Fintype.ofFinite (κ b)
  constructor
  · intro h
    obtain ⟨A,hA⟩ := exists_test (e false) ((f false).tangent ℝ)
    obtain ⟨B,hB⟩ := exists_test (e true) ((f true).tangent ℝ)
    rw [ortho_iff, ← hA, ← hB, ← test_lift]
    apply h.mul
    · rw [lift_apply, ann_lift_iff, hA]
      exact ((f false).isTangent_tangent _).orth
    · rw [lift_apply, ann_lift_iff, hB]
      exact ((f true).isTangent_tangent _).orth
  · intro h
    rw [ortho_iff, test_lift]
    exact h.mul ((ann_lift_iff ..).mp ((f.lift e false).isTangent_tangent _).orth)
      ((ann_lift_iff ..).mp ((f.lift e true).isTangent_tangent _).orth)

lemma Ortho.lift {f : DFace ι} {p : DPairing ι} (h : f.Ortho p) (e : DEmb ι κ) :
    (f.lift e).Ortho (p.lift e) := (ortho_lift_iff ..).mpr h

lemma ortho_pad_iff (f : DFace ι) (p : DPairing ι) (e : DInc ι κ) :
    (f.pad e).Ortho (p.pad e) ↔ f.Ortho p := ortho_lift_iff ..

lemma Ortho.add {f : DFace ι} {p q : DPairing ι} (hp : f.Ortho p) (hq : f.Ortho q) :
    f.Ortho (p + q) := by
  let := fun b => Fintype.ofFinite (ι b)
  rw [ortho_iff, Matrix.mul_add, Matrix.add_mul, ortho_iff.mp hp, ortho_iff.mp hq, _root_.add_zero]

end DFace

private lemma test_join {I J K α : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : Face I ℝ) (g : Face J ℝ) (e : QEmb (I ⊕ J) K)
    (A : Matrix α I ℝ) (B : Matrix α J ℝ)
    (ha : ∀ w ∈ f.support, A *ᵥ w.col.vec ℝ = 0)
    (hb : ∀ w ∈ g.support, B *ᵥ w.col.vec ℝ = 0) :
    ∃ T, T * e.left.M ℝ = A ∧ T * e.right.M ℝ = B ∧
      ∀ w ∈ (e.joinFace f g).support, T *ᵥ w.col.vec ℝ = 0 := by
  obtain ⟨T,ht⟩ := exists_test e (.of fun i => Sum.elim (A i) (B i))
  have hl : T * e.left.M ℝ = A := by
    ext i j
    simpa [Matrix.mul_apply, QEmb.M_left_apply] using congrFun (congrFun ht i) (.inl j)
  have hr : T * e.right.M ℝ = B := by
    ext i j
    simpa [Matrix.mul_apply, QEmb.M_right_apply] using congrFun (congrFun ht i) (.inr j)
  refine ⟨T,hl,hr,?_⟩
  rw [← hl, ← ann_lift_iff] at ha
  rw [← hr, ← ann_lift_iff] at hb
  intro w hw
  rw [QEmb.joinFace, Face.mem_support_union] at hw
  exact hw.elim (ha w) (hb w)

namespace DIso

open DFace

lemma ortho_joinFace_iff (s : DSplit ι κ σ) (f : DFace ι) (g : DFace κ)
    (p : DPairing ι) (q : DPairing κ) :
    (s.joinFace f g).Ortho (s.joinPair p q) ↔ f.Ortho p ∧ g.Ortho q := by
  constructor
  · let := fun b => Fintype.ofFinite (ι b)
    let := fun b => Fintype.ofFinite (κ b)
    let := fun b => Fintype.ofFinite (σ b)
    intro h
    have aux (α β : Type)
        (A : Matrix α (ι false) ℝ) (B : Matrix β (ι true) ℝ)
        (C : Matrix α (κ false) ℝ) (D : Matrix β (κ true) ℝ)
        (ha : ∀ w ∈ (f false).support, A *ᵥ w.col.vec ℝ = 0)
        (hb : ∀ w ∈ (f true).support, B *ᵥ w.col.vec ℝ = 0)
        (hc : ∀ w ∈ (g false).support, C *ᵥ w.col.vec ℝ = 0)
        (hd : ∀ w ∈ (g true).support, D *ᵥ w.col.vec ℝ = 0) :
        A * p * Bᵀ + C * q * Dᵀ = 0 := by
      obtain ⟨T,rfl,rfl,hT⟩ := test_join _ _ (s false).toQEmb _ _ ha hc
      obtain ⟨U,rfl,rfl,hU⟩ := test_join _ _ (s true).toQEmb _ _ hb hd
      have hh := h.mul hT hU
      rw [joinPair, Matrix.mul_add, Matrix.add_mul, test_lift, test_lift] at hh
      exact hh
    rw [ortho_iff, ortho_iff]
    constructor
    · simpa using aux _ _ _ _ 0 0
        ((f false).isTangent_tangent _).orth ((f true).isTangent_tangent _).orth
        (by simp) (by simp)
    · simpa using aux _ _ 0 0 _ _ (by simp) (by simp)
        ((g false).isTangent_tangent _).orth ((g true).isTangent_tangent _).orth
  · rintro ⟨hf,hg⟩
    exact ((hf.lift s.left).mono (s.subset_joinFace_left f g).le).add
      ((hg.lift s.right).mono (s.subset_joinFace_right f g).le)

end DIso

lemma DFace.ortho_block_iff (f : DFace ι) (g : DFace κ) (p : DPairing ι) (q : DPairing κ) :
    (f.block g).Ortho (p.block q) ↔ f.Ortho p ∧ g.Ortho q := by
  rw [← DIso.id_joinFace, ← DIso.id_joinPair]
  exact DIso.ortho_joinFace_iff ..

end OAI.NumberTheory.BSD.C05
