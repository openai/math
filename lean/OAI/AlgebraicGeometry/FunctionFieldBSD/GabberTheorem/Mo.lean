module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sum

/-!
# Monoid of twisted-bundle isoclasses
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

structure Obj (X : Scheme.{0}) where
  idx : Type
  [fin : Fintype idx]
  [dec : DecidableEq idx]
  bundle : X.TB idx

attribute [instance] Obj.fin Obj.dec

instance : Setoid (Obj X) where
  r a b := a.bundle.Isomorphic b.bundle
  iseqv := ⟨fun _ => .refl _,fun h => h.symm,fun h k => h.trans k⟩

def Mo (X : Scheme.{0}) := Quotient (inferInstance : Setoid (Obj X))

def obj (A : X.TB i) : Obj X := ⟨_,A⟩

def mo (A : X.TB i) : Mo X := Quotient.mk' (obj A)

lemma mo_eq {A : X.TB i} {B : X.TB j} :
    mo A = mo B ↔ A.Isomorphic B := Quotient.eq

instance : Mul (Mo X) :=
  ⟨Quotient.map₂ (fun a b => obj (a.bundle.tensor b.bundle))
    (fun _ _ h _ _ k => Isomorphic.tensor h k)⟩

lemma mo_tensor (A : X.TB i) (B : X.TB j) :
    mo (A.tensor B) = mo A * mo B := rfl

instance : One (Mo X) := ⟨mo (1 : X.TB Unit)⟩

instance : CommMonoid (Mo X) where
  one_mul := Quotient.ind' fun a => mo_eq.mpr (one_tensor (j := Unit) a.bundle)
  mul_one := Quotient.ind' fun a => mo_eq.mpr (tensor_one (j := Unit) a.bundle)
  mul_assoc := (Quotient.inductionOn₃ · · · (fun a b c => mo_eq.mpr (tensor_assoc a.bundle b.bundle c.bundle)))
  mul_comm := (Quotient.inductionOn₂ · · (fun a b => mo_eq.mpr (tensor_comm a.bundle b.bundle)))

abbrev free (X : Scheme.{0}) (i : Type) [Fintype i] [DecidableEq i] :=
  mo (1 : X.TB i)

lemma mo_reindex (A : X.TB i) (e : i ≃ j) :
    mo (A.reindex e) = mo A := mo_eq.mpr (isomorphic_reindex A e).symm

lemma free_congr (e : i ≃ j) : free X i = free X j :=
  (mo_reindex _ e).symm.trans (congrArg mo (reindex_one e))

lemma free_prod :
    free X (i × j) = free X i * free X j := congrArg mo tensor_one_one.symm

lemma mo_copies (A : X.TB i) :
    mo (A.copies j) = free X j * mo A := mo_tensor ..

lemma mo_dsum_const (A : X.TB i) :
    mo (dsum (fun _ : j => A)) = free X j * mo A := by
  rw [← mo_copies,copies_eq,mo_reindex]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
