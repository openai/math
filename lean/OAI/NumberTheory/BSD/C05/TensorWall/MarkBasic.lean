module
public import OAI.NumberTheory.BSD.C05.TensorWall.Basic
public import OAI.NumberTheory.BSD.C05.TensorWall.Mark
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# Binary marker API

Parallel to the wall naturality identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.TensorWall.Mark

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C : Stage} [C.Tensor]

variable {W : TensorWall R C} {M : MarkAlg} {K : C.Scalars Kalg} (m : W.Mark M K)
variable {ι κ : Type} [Finite ι] [Finite κ]
variable {A A' : Herm ι R} {B B' : Herm κ R}

theorem reindex_nat' (e : ι ≃ κ) (a : M.Lbl ι)
    (h : A.reindex e = B) (h' : A'.reindex e = B') :
    (W.reindex e h').hom ∘ₒ (m.act a).run A A' =
      (m.act (a.pad e.toEmbedding)).run B B' ∘ₒ (W.reindex e h).hom := by
  apply W.reindex_op
  · simp only [MarkerAct.deg, MarkAlg.Lbl.wt_pad, Herm.castAdd_apply, Herm.cast_pad]
  · simpa only [MarkerAct.deg, Herm.castAdd_apply] using m.reindex_nat e a h h'

section

variable {S S' : Herm (ι ⊕ κ) R}

theorem split_nat' (a : M.Lbl ι) (b : M.Lbl κ)
    (h : A.block B = S) (h' : A'.block B' = S') :
    (W.split h').hom ∘ₒ (m.act (a.pad .inl * b.pad .inr)).run S S' =
      (m.act a).run A A' ⊗ₕ (m.act b).run B B' ∘ₒ (W.split h).hom := by
  apply W.split_op
  · simp only [MarkerAct.deg, MarkAlg.Lbl.wt_mul, MarkAlg.Lbl.wt_pad,
      ← Herm.block_eq_pad_add_pad, Herm.castAdd_apply, Herm.cast_block]
  · simpa only [MarkerAct.deg, Herm.castAdd_apply] using m.split_nat a b h h'

theorem split_left (a : M.Lbl ι) (h : A.block B = S) (h' : A'.block B = S') :
    (W.split h').hom ∘ₒ (m.act (a.pad .inl)).run S S' =
      (m.act a).run A A' ⊗ₕ (W.obj B).id ∘ₒ (W.split h).hom := by
  simpa only [MarkAlg.Lbl.one_pad, mul_one, MarkerAct.one, GOp.run_one] using
    m.split_nat' a 1 h h'

theorem split_right (b : M.Lbl κ) (h : A.block B = S) (h' : A.block B' = S') :
    (W.split h').hom ∘ₒ (m.act (b.pad .inr)).run S S' =
      (W.obj A).id ⊗ₕ (m.act b).run B B' ∘ₒ (W.split h).hom := by
  simpa only [MarkAlg.Lbl.one_pad, one_mul, MarkerAct.one, GOp.run_one] using
    m.split_nat' 1 b h h'

theorem join_nat (a : M.Lbl ι) (b : M.Lbl κ)
    (h : A.block B = S) (h' : A'.block B' = S') :
    (m.act (a.pad .inl * b.pad .inr)).run S S' ∘ₒ (W.join h).hom =
      (W.join h').hom ∘ₒ (m.act a).run A A' ⊗ₕ (m.act b).run B B' :=
  (invertSquare ..).mp (m.split_nat' a b h h')

end

open Function
variable {σ : Type} [Finite σ] {S S' : Herm σ R} (e : ι ⊕ κ ≃ σ)

theorem splitEquiv_nat (a : M.Lbl ι) (b : M.Lbl κ)
    (h : (A.block B).reindex e = S) (h' : (A'.block B').reindex e = S') :
    (W.splitEquiv e h').hom ∘ₒ
        (m.act (a.pad (Embedding.inl.trans e.toEmbedding) *
                b.pad (Embedding.inr.trans e.toEmbedding))).run S S' =
      (m.act a).run A A' ⊗ₕ (m.act b).run B B' ∘ₒ (W.splitEquiv e h).hom := by
  apply W.splitEquiv_natural e e h h'
    ((m.act (a.pad .inl * b.pad .inr)).run (A.block B) (A'.block B'))
  · rw [← MarkAlg.Lbl.pad_pad, ← MarkAlg.Lbl.pad_pad, ← MarkAlg.Lbl.mul_pad]
    exact m.reindex_nat' e _ h h'
  · exact m.split_nat' a b rfl rfl

theorem splitEquiv_left (a : M.Lbl ι)
    (h : (A.block B).reindex e = S) (h' : (A'.block B).reindex e = S') :
    (W.splitEquiv e h').hom ∘ₒ
        (m.act (a.pad (Embedding.inl.trans e.toEmbedding))).run S S' =
      (m.act a).run A A' ⊗ₕ (W.obj B).id ∘ₒ (W.splitEquiv e h).hom := by
  simpa only [MarkAlg.Lbl.one_pad, mul_one, MarkerAct.one, GOp.run_one] using
    m.splitEquiv_nat e a 1 h h'

theorem splitEquiv_right (b : M.Lbl κ)
    (h : (A.block B).reindex e = S) (h' : (A.block B').reindex e = S') :
    (W.splitEquiv e h').hom ∘ₒ
        (m.act (b.pad (Embedding.inr.trans e.toEmbedding))).run S S' =
      (W.obj A).id ⊗ₕ (m.act b).run B B' ∘ₒ (W.splitEquiv e h).hom := by
  simpa only [MarkAlg.Lbl.one_pad, one_mul, MarkerAct.one, GOp.run_one] using
    m.splitEquiv_nat e 1 b h h'

end OAI.NumberTheory.BSD.TensorWall.Mark
