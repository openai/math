module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps

/-! Operations on based isomorphisms. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.Iso

open scoped Ac

variable {C : Ac} [Tensor C] {R S T : Arith} {F : TFun C R.B} {G : TFun C S.B} {H : TFun C T.B}
  {m n p : BasedTMap F G}

@[ext] theorem ext {i j : Iso m n} (h : i.toIso = j.toIso) : i = j := by
  cases i; cases j; cases h; rfl

/-- Identity. -/
@[instance_reducible] def refl (m : BasedTMap F G) : Iso m m :=
  ⟨.refl _, fun _ => Mor.aid_seq _⟩

/-- Inverse. -/
@[instance_reducible] def symm (i : Iso m n) : Iso n m :=
  ⟨i.toIso.symm, fun X => by rw [← i.fits]; exact IsoA.inv_hom_seq _ _⟩

/-- Composition. -/
@[instance_reducible] def trans (i : Iso m n) (j : Iso n p) : Iso m p :=
  ⟨i.toIso.trans j.toIso, fun X => by simp [i.fits, j.fits]⟩

/-- Left whiskering. -/
@[instance_reducible] def pre (r : BasedTMap H F) (i : Iso m n) :
    Iso (r.seq m) (r.seq n) :=
  ⟨i.toIso.pre r.toTMap, fun X => by
    change (i.c.app _).hom ≫ₐ n.c.map (r.ciso X).hom ≫ₐ (n.ciso X).hom =
      m.c.map (r.ciso X).hom ≫ₐ (m.ciso X).hom
    erw [← raₐ% i.c.natural, i.fits]
    rfl⟩

/-- Right whiskering. -/
@[instance_reducible] def post (i : Iso m n) (r : BasedTMap G H) :
    Iso (m.seq r) (n.seq r) :=
  ⟨i.toIso.post r.toTMap, fun X => by
    change r.c.map (i.c.app _).hom ≫ₐ r.c.map (n.ciso X).hom ≫ₐ (r.ciso X).hom =
      r.c.map (m.ciso X).hom ≫ₐ (r.ciso X).hom
    erw [← Mor.seq_assoc, ← r.c.map_seq, i.fits]⟩

/-- Change endpoints, e.g. along associativity. -/
@[instance_reducible] def copyEnds {m' n' : BasedTMap F G} (i : Iso m n)
    (h : m = m') (k : n = n') : Iso m' n' :=
  ⟨i.toIso.copyEnds (congrArg _ h) (congrArg _ k),
   by cases h; cases k; exact i.fits⟩

/-- Restrict wires. -/
@[instance_reducible] def restrict {D : Ac} [Tensor D] (i : Iso m n) (f : TFun D C) :
    Iso (m.restrict f) (n.restrict f) :=
  ⟨i.toIso, fun X => i.fits (f X)⟩

@[simp] theorem refl_toIso (m : BasedTMap F G) : (refl m).toIso = .refl _ := rfl

variable (i : Iso m n)

@[simp] theorem symm_toIso : i.symm.toIso = i.toIso.symm := rfl

@[simp] theorem trans_toIso (j : Iso n p) : (i.trans j).toIso = i.toIso.trans j.toIso := rfl

-- Not simp: endpoints not syntactically equal.
theorem pre_toIso (r : BasedTMap H F) : (i.pre r).toIso = i.toIso.pre r.toTMap := rfl

theorem post_toIso (r : BasedTMap G H) : (i.post r).toIso = i.toIso.post r.toTMap := rfl

theorem restrict_toIso {D : Ac} [Tensor D] (f : TFun D C) :
    (i.restrict f).toIso = i.toIso := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.Iso
