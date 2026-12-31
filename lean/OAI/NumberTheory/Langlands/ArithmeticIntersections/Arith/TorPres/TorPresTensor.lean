module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare

/-!
# Tensoring presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres

open scoped Ac

variable {R : Arith}

variable {X Y : R.C} (P : TorPres X) (Q : TorPres Y)
  (a : IsoA P.A.obj Q.A.obj) (b : IsoA P.B.obj Q.B.obj)
  (e : P.i ≫ₐ b.hom = a.hom ≫ₐ Q.i)

/-- Induced iso on quotients. -/
def iso : IsoA X Y :=
  P.short.exact.cokIso Q.short.exact P.short.epic Q.short.epic a b e

theorem comm_iso : P.Comm Q a.hom b.hom (P.iso Q a b e).hom :=
  ⟨e, ExactA.cokIso_hom ..⟩

variable (C D : R.Bundle)

@[instance_reducible] def left : TorPres (C.obj ⊗ₒ X) where
  A := C.tensor P.A
  B := C.tensor P.B
  i := C.obj ◁ₐ P.i
  p := C.obj ◁ₐ P.p
  short := R.exact_left C.obj P.short
  isTorsion := letI := P.isTorsion; inferInstance

@[instance_reducible] def right : TorPres (X ⊗ₒ C.obj) where
  A := P.A.tensor C
  B := P.B.tensor C
  i := P.i ▷ₐ C.obj
  p := P.p ▷ₐ C.obj
  short := R.exact_right C.obj P.short
  isTorsion := letI := P.isTorsion; inferInstance

section
variable {P Q a b}

theorem Comm.inv {f : IsoA X Y} (h : P.Comm Q a.hom b.hom f.hom) :
    Q.Comm P a.inv b.inv f.inv :=
  ⟨IsoA.inv_natural h.left, IsoA.inv_natural h.right⟩

theorem Comm.eq {a₁ a₂ b₁ b₂ f g} (h : P.Comm Q a₁ b₁ f)
    (k : P.Comm Q a₂ b₂ g) (e : b₁ = b₂) : f = g :=
  P.short.epic.cancel.mp (by rw [h.right, k.right, e])

theorem Comm.tensor_left {a b f} (h : P.Comm Q a b f) (g : Mor C.obj D.obj) :
    (P.left C).Comm (Q.left D) (g ⊗ₐ a) (g ⊗ₐ b) (g ⊗ₐ f) := by
  constructor
  · simp only [TorPres.left, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, h.left]
  · simp only [TorPres.left, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, h.right]

theorem Comm.tensor_right {a b f} (h : P.Comm Q a b f) (g : Mor C.obj D.obj) :
    (P.right C).Comm (Q.right D) (a ⊗ₐ g) (b ⊗ₐ g) (f ⊗ₐ g) := by
  constructor
  · simp only [TorPres.right, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, h.left]
  · simp only [TorPres.right, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, h.right]

end

theorem comm_assoc_left :
    (P.left (C.tensor D)).Comm ((P.left D).left C)
      (tAssoc C.obj D.obj P.A.obj).hom (tAssoc C.obj D.obj P.B.obj).hom
      (tAssoc C.obj D.obj X).hom := by
  constructor
  · simpa only [tMap_aid] using! tAssoc_nat (aid C.obj) (aid D.obj) P.i
  · simpa only [tMap_aid] using! tAssoc_nat (aid C.obj) (aid D.obj) P.p

theorem comm_assoc_right :
    ((P.right C).right D).Comm (P.right (C.tensor D))
      (tAssoc P.A.obj C.obj D.obj).hom (tAssoc P.B.obj C.obj D.obj).hom
      (tAssoc X C.obj D.obj).hom := by
  constructor
  · simpa only [tMap_aid] using! tAssoc_nat P.i (aid C.obj) (aid D.obj)
  · simpa only [tMap_aid] using! tAssoc_nat P.p (aid C.obj) (aid D.obj)

theorem comm_assoc_mix :
    ((P.left C).right D).Comm ((P.right D).left C)
      (tAssoc C.obj P.A.obj D.obj).hom (tAssoc C.obj P.B.obj D.obj).hom
      (tAssoc C.obj X D.obj).hom :=
  ⟨tAssoc_nat (aid C.obj) P.i (aid D.obj), tAssoc_nat (aid C.obj) P.p (aid D.obj)⟩

theorem comm_lunit :
    (P.left R.unit).Comm P
      (tLUnit P.A.obj).hom (tLUnit P.B.obj).hom
      (tLUnit X).hom :=
  ⟨tLUnit_nat P.i, tLUnit_nat P.p⟩

theorem comm_runit :
    (P.right R.unit).Comm P
      (tRUnit P.A.obj).hom (tRUnit P.B.obj).hom
      (tRUnit X).hom :=
  ⟨tRUnit_nat P.i, tRUnit_nat P.p⟩

theorem comm_braid_left :
    (P.left C).Comm (P.right C)
      (tBraid C.obj P.A.obj).hom (tBraid C.obj P.B.obj).hom
      (tBraid C.obj X).hom :=
  ⟨tBraid_nat (aid C.obj) P.i, tBraid_nat (aid C.obj) P.p⟩

theorem comm_braid_right :
    (P.right C).Comm (P.left C)
      (tBraid P.A.obj C.obj).hom (tBraid P.B.obj C.obj).hom
      (tBraid X C.obj).hom :=
  ⟨tBraid_nat P.i (aid C.obj), tBraid_nat P.p (aid C.obj)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres
