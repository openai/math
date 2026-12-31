module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale

/-!
# Functions on a space

Ring of functions `(unit X).Sec`, a priori large.

As usual with modules over a varying base `k`, prefer working over a variable
ring, not specializing definitions to e.g. `ℤ` (which would have competing
scalar action instances).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Sec

variable {k : Type} [CommRing k] {X Y : Space k}
  {A B : CommAlgCat.{0} k}

lemma naturality_unit (s : (unit X).Sec) {x : X A} {y : X B}
    (φ : A ⟶ B) (h : X.map φ x = y) :
    φ (s.eval x) = s.eval y := s.naturality φ h

instance : One (unit X).Sec where
  one := {
    eval _ := 1
    naturality φ _ := map_one φ.hom
  }

instance : Mul (unit X).Sec where
  mul s t := {
    eval {A} x := (s.eval x : A) * t.eval x
    naturality φ h := (map_mul φ.hom _ _).trans
      (congrArg₂ _ (naturality_unit s φ h) (naturality_unit t φ h))
  }

instance : NatCast (unit X).Sec where
  natCast n := {
    eval {A} _ := (n : A)
    naturality φ _ := map_natCast φ.hom n
  }

@[simp] lemma eval_one (x : X A) : (1 : (unit X).Sec).eval x = (1 : A) := rfl

@[simp] lemma eval_mul (s t : (unit X).Sec) (x : X A) :
    (s * t).eval x = (s.eval x : A) * t.eval x := rfl

instance : CommRing (unit X).Sec where
  __ := (inferInstance : AddCommGroup (unit X).Sec)
  __ := (inferInstance : NatCast (unit X).Sec)
  natCast_zero := ext fun A _ => Nat.cast_zero (R := A)
  natCast_succ n := ext fun A _ => Nat.cast_succ (R := A) n
  mul_assoc s t u := ext fun A x => mul_assoc (s.eval x : A) (t.eval x) (u.eval x)
  one_mul s := ext fun A x => one_mul (s.eval x : A)
  mul_one s := ext fun A x => mul_one (s.eval x : A)
  zero_mul s := ext fun A x => zero_mul (s.eval x : A)
  mul_zero s := ext fun A x => mul_zero (s.eval x : A)
  left_distrib s t u := ext fun A x => mul_add (s.eval x : A) (t.eval x) (u.eval x)
  right_distrib s t u := ext fun A x => add_mul (s.eval x : A) (t.eval x) (u.eval x)
  mul_comm s t := ext fun A x => mul_comm (s.eval x : A) (t.eval x)

instance : Algebra k (unit X).Sec where
  algebraMap := {
    toFun r := {
      eval {A} _ := algebraMap k A r
      naturality φ _ := φ.hom.commutes r
    }
    map_one' := ext fun A _ => map_one (algebraMap k A)
    map_mul' r s := ext fun A _ => map_mul (algebraMap k A) r s
    map_zero' := ext fun A _ => map_zero (algebraMap k A)
    map_add' r s := ext fun A _ => map_add (algebraMap k A) r s
  }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

@[simp] lemma eval_algebraMap (r : k) (x : X A) :
    (algebraMap k (unit X).Sec r).eval x = algebraMap k A r := rfl

/-- Evaluation of functions at a point. -/
def evalAlgHom (x : X A) : (unit X).Sec →ₐ[k] A where
  toFun s := s.eval x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma evalAlgHom_apply (x : X A) (s : (unit X).Sec) :
    evalAlgHom x s = s.eval x := rfl

lemma evalAlgHom_naturality {x : X A} {y : X B} (φ : A ⟶ B)
    (h : X.map φ x = y) :
    φ.hom.comp (evalAlgHom x) = evalAlgHom y :=
  AlgHom.ext fun s => naturality_unit s φ h

@[simp] lemma eval_pow (s : (unit X).Sec) (n : ℕ) (x : X A) :
    (s ^ n).eval x = (s.eval x : A) ^ n :=
  map_pow (evalAlgHom x) s n

@[simp] lemma eval_natCast (n : ℕ) (x : X A) :
    (n : (unit X).Sec).eval x = (n : A) := rfl

@[simp] lemma eval_ofNat (n : ℕ) [n.AtLeastTwo] (x : X A) :
    (ofNat(n) : (unit X).Sec).eval x = (ofNat(n) : A) := rfl

@[simp] lemma eval_intCast (n : ℤ) (x : X A) :
    (n : (unit X).Sec).eval x = (n : A) :=
  map_intCast (evalAlgHom x) n

/-- Pullback of functions. -/
def pullAlgHom (f : X ⟶ Y) : (unit Y).Sec →ₐ[k] (unit X).Sec where
  toFun s := s.pullUnit f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma pullAlgHom_apply (f : X ⟶ Y) (s : (unit Y).Sec) :
    pullAlgHom f s = s.pullUnit f := rfl

lemma evalAlgHom_pullAlgHom (f : X ⟶ Y) (x : X A) :
    (evalAlgHom x).comp (pullAlgHom f) = evalAlgHom (f.app x) := rfl

lemma pullAlgHom_id (X : Space k) : pullAlgHom (𝟙 X) = AlgHom.id _ _ := rfl

lemma pullAlgHom_comp {Z : Space k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullAlgHom (f ≫ g) = (pullAlgHom f).comp (pullAlgHom g) := rfl

end QC.Sec
end OAI.NumberTheory.Langlands.AG
