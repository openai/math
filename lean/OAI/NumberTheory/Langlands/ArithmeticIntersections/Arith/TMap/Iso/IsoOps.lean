module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareOps
public import OAI.NumberTheory.Langlands.TransformationBasic

/-! Operations on isomorphisms of arithmetic tensor functors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso

open scoped Ac

variable {R S T : Arith} {m n p q : TMap R S}

theorem square (i : Iso m n) :
    m.Square n.toAddMap i.c.toAI.hom i.g.toAI.hom :=
  i.fiber

@[ext] theorem ext {i j : Iso m n}
    (hc : ∀ X, (i.c.app X).hom = (j.c.app X).hom)
    (hg : ∀ X, (i.g.app X).hom = (j.g.app X).hom) : i = j := by
  cases i; cases j
  exact Iso.mk.injEq .. |>.mpr ⟨TI.ext hc, TI.ext hg⟩

theorem ext_g [SquareAPI] {i j : Iso m n}
    (hg : ∀ X, (i.g.app X).hom = (j.g.app X).hom) : i = j := by
  refine ext ?_ hg
  have hc := SquareAPI.unique i.square (by rw [TI.ext hg]; exact j.square)
  intro X
  exact congrArg (·.app X) hc

/-- Identity. -/
@[instance_reducible] def refl (m : TMap R S) : Iso m m :=
  ⟨.refl _, .refl _, AddMap.Square.id _⟩

/-- Inverse. -/
@[instance_reducible] def symm (i : Iso m n) : Iso n m :=
  ⟨i.c.symm, i.g.symm, i.square.symm⟩

/-- Composition. -/
@[instance_reducible] def trans (i : Iso m n) (j : Iso n p) : Iso m p :=
  ⟨i.c.trans j.c, i.g.trans j.g, i.square.seq j.square⟩

/-- Left whiskering. -/
@[instance_reducible] def pre (r : TMap T R) (i : Iso m n) : Iso (r.seq m) (r.seq n) :=
  ⟨i.c.pre r.cT, i.g.pre r.gT, i.square.pre _⟩

/-- Right whiskering. -/
@[instance_reducible] def post (i : Iso m n) (r : TMap S T) : Iso (m.seq r) (n.seq r) :=
  ⟨i.c.post r.cT, i.g.post r.gT, i.square.post _⟩

@[simp] theorem refl_c (m : TMap R S) :
    (refl m).c = TI.refl _ := rfl

@[simp] theorem refl_g (m : TMap R S) :
    (refl m).g = TI.refl _ := rfl

@[simp] theorem symm_c (i : Iso m n) :
    (symm i).c = i.c.symm := rfl

@[simp] theorem symm_g (i : Iso m n) :
    (symm i).g = i.g.symm := rfl

@[simp] theorem trans_c (i : Iso m n) (j : Iso n p) :
    (trans i j).c = i.c.trans j.c := rfl

@[simp] theorem trans_g (i : Iso m n) (j : Iso n p) :
    (trans i j).g = i.g.trans j.g := rfl

@[simp] theorem pre_c (r : TMap T R) (i : Iso m n) :
    (pre r i).c = i.c.pre r.cT := rfl

@[simp] theorem pre_g (r : TMap T R) (i : Iso m n) :
    (pre r i).g = i.g.pre r.gT := rfl

@[simp] theorem post_c (i : Iso m n) (r : TMap S T) :
    (post i r).c = i.c.post r.cT := rfl

@[simp] theorem post_g (i : Iso m n) (r : TMap S T) :
    (post i r).g = i.g.post r.gT := rfl

variable (i : Iso m n) (j : Iso n p)

@[simp] theorem trans_refl : i.trans (refl n) = i := by ext <;> simp

@[simp] theorem refl_trans : (refl m).trans i = i := by ext <;> simp

@[simp] theorem trans_assoc (k : Iso p q) :
    (i.trans j).trans k = i.trans (j.trans k) := by ext <;> simp

@[simp] theorem trans_symm : i.trans i.symm = refl m := by ext <;> simp

@[simp] theorem symm_trans : i.symm.trans i = refl n := by ext <;> simp

@[simp] theorem trans_symm_trans (k : Iso m p) : i.trans (i.symm.trans k) = k := by
  rw [← trans_assoc, trans_symm, refl_trans]

@[simp] theorem symm_trans_trans : i.symm.trans (i.trans j) = j := by
  rw [← trans_assoc, symm_trans, refl_trans]

@[simp] theorem pre_trans (r : TMap T R) :
    (i.trans j).pre r = (i.pre r).trans (j.pre r) := rfl

@[simp] theorem post_trans (r : TMap S T) :
    (i.trans j).post r = (i.post r).trans (j.post r) := by ext <;> simp

@[simp] theorem pre_refl (m : TMap R S) (r : TMap T R) :
    (refl m).pre r = refl (r.seq m) := rfl

@[simp] theorem post_refl (m : TMap R S) (r : TMap S T) :
    (refl m).post r = refl (m.seq r) := by ext <;> simp <;> rfl

theorem exchange {r s : TMap S T} (k : Iso r s) :
    (i.post r).trans (k.pre n) = (k.pre m).trans (i.post s) :=
  ext (fun _ => k.c.natural _) (fun _ => k.g.natural _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso
