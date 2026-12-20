module
public import OAI.NumberTheory.BSD.C10.Query.Fresh
public import OAI.NumberTheory.BSD.C10.Query.Matrix

set_option autoImplicit false
open Function
open scoped Quaternion Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.PConfig

variable (p : PConfig) (A B : Idx)

/-- Embed `p + (A+B)` into `(p+A)+B`. -/
def firstDouble : (p.grow (A.sum B)).Emb ((p.grow A).grow B) :=
  let e := p.toGrow A
  let f := (p.grow A).toGrow B
  (e.trans f).growEmb (A.sum B) (Embedding.inr.sumMap (.refl _)) <|
    .pair ((p.fresh_toGrow A).post f) (((p.grow A).fresh_toGrow B).pre e)

/-- Embed `p + (A+B)` into `(p+B)+A`. -/
def secondDouble : (p.grow (A.sum B)).Emb ((p.grow B).grow A) :=
  let e := p.toGrow B
  let f := (p.grow B).toGrow A
  (e.trans f).growEmb (A.sum B)
    ((Equiv.sumComm A B).toEmbedding.trans (Embedding.inr.sumMap (.refl _))) <|
    .pair (((p.grow B).fresh_toGrow A).pre e) ((p.fresh_toGrow B).post f)

theorem trans_firstDouble :
    (p.toGrow (A.sum B)).trans (p.firstDouble A B) =
      (p.toGrow A).trans ((p.grow A).toGrow B) := rfl

theorem trans_secondDouble :
    (p.toGrow (A.sum B)).trans (p.secondDouble A B) =
      (p.toGrow B).trans ((p.grow B).toGrow A) := rfl

variable {A B} (X : QHerm p.A) (Y : QHerm A) (Z : QHerm B)

theorem submatrix_firstDouble (C : Matrix p.A A ℍ) :
    ((X.block C Y).block 0 Z).submatrix (p.firstDouble A B).anc =
      X.block (Matrix.fromCols C 0) (Y.block 0 Z) := by
  ext (i|i) (j|j) : 2
  · rfl
  · cases j <;> rfl
  · cases i <;> rfl
  · cases i <;> cases j <;> rfl

theorem submatrix_secondDouble (D : Matrix p.A B ℍ) :
    ((X.block D Z).block 0 Y).submatrix (p.secondDouble A B).anc =
      X.block (Matrix.fromCols 0 D) (Y.block 0 Z) := by
  ext (i|i) (j|j) : 2
  · rfl
  · cases j <;> rfl
  · cases i <;> rfl
  · rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact star_zero _
    · exact (star_zero _).symm
    · rfl

variable (s t : Shot)

private theorem atom_old (i : p.A) :
    (s.place (A := (p.grow s.supp).A) .inr).atom (.inl i) = 0 := by
  apply Shot.At.atom_of_notMem
  rintro ⟨_,h⟩
  exact Sum.inr_ne_inl h

theorem firstDouble_agree (i : (p.grow s.supp).A) :
    (((s.sum t).place .inr).push (p.firstDouble s.supp t.supp).anc).atom (.inl i) =
      (s.place .inr).atom i := by
  let f := p.firstDouble s.supp t.supp
  let q := (s.sum t).place (A := (p.grow (s.sum t).supp).A) .inr
  rcases i with i | i
  · exact (q.atom_push f.anc (.inl i)).trans
      ((p.atom_old (s.sum t) i).trans (p.atom_old s i).symm)
  · exact ((q.push f.anc).atom_emb (.inl i)).trans
      ((s.place (A := (p.grow s.supp).A) .inr).atom_emb i).symm

theorem secondDouble_agree (i : (p.grow t.supp).A) :
    (((s.sum t).place .inr).push (p.secondDouble s.supp t.supp).anc).atom (.inl i) =
      (t.place .inr).atom i := by
  let f := p.secondDouble s.supp t.supp
  let q := (s.sum t).place (A := (p.grow (s.sum t).supp).A) .inr
  rcases i with i | i
  · exact (q.atom_push f.anc (.inl i)).trans
      ((p.atom_old (s.sum t) i).trans (p.atom_old t i).symm)
  · exact ((q.push f.anc).atom_emb (.inr i)).trans
      ((t.place (A := (p.grow t.supp).A) .inr).atom_emb i).symm

end OAI.NumberTheory.BSD.C10.PConfig
