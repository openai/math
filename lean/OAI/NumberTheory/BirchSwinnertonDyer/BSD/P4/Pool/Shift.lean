module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Route


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Log Proj.Hom

open scoped ComplexConjugate _root_.Matrix

variable {C : Context} (P Q R : Pool C) (X : Primary)

lemma existsD :
    ∃ f : (P.D X).rational ⟶ (Q.D X).rational,
      (∀ p x, (P.jetD X p).col x ≫ f.toFinite p = (Q.jetD X p).col x) ∧
      ∀ x : X.obj.ι → ℂ, X.obj.conj.castInt ℂ *ᵥ x = (fun i => conj (x i)) →
        P.cCol X x ≫ f.toReal = Q.cCol X x := by
  obtain ⟨f,_,g⟩ := Double.route X (fun _ : Unit => P) (fun _ => Q)
  exact ⟨_, (g ()).jet, (g ()).period⟩

def changeD := (P.existsD Q X).choose

@[reassoc]
lemma col_changeD (p : Nat.Primes) (x) :
    (P.jetD X p).col x ≫ (P.changeD Q X).toFinite p = (Q.jetD X p).col x :=
  (P.existsD Q X).choose_spec.1 p x

def changeF := (P.incF X).rational ≫ P.changeD Q X ≫ (Q.projF X).rational
def changeJ := (P.incJ X).rational ≫ P.changeD Q X ≫ (Q.projJ X).rational

@[reassoc]
lemma col_changeF (p : Nat.Primes) (x) :
    (P.jetF X p).col x ≫ (P.changeF Q X).toFinite p = (Q.jetF X p).col x := by
  rw [changeF,toFinite_comp,toFinite_comp,rational_toFinite,rational_toFinite,
    jetF_incF_assoc,col_changeD_assoc,← jetF_incF,Category.assoc,
    ← finite_comp,incF_projF,finite_id,Category.comp_id]

@[reassoc]
lemma changeF_incF :
    P.changeF Q X ≫ (Q.incF X).rational = (P.incF X).rational ≫ P.changeD Q X := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  clear_value p
  apply toFinite_inj p
  rw [toFinite_comp,toFinite_comp,rational_toFinite,rational_toFinite]
  exact (P.jetF X p).col_ext fun x => by
    rw [col_changeF_assoc,jetF_incF,jetF_incF_assoc,col_changeD]

@[reassoc]
lemma projJ_changeJ :
    (P.projJ X).rational ≫ P.changeJ Q X = P.changeD Q X ≫ (Q.projJ X).rational := by
  have e := congrArg Proj.Hom.rational (P.total X)
  rw [rational_add,rational_comp,rational_comp,rational_id] at e
  have t := e =≫ (P.changeD Q X ≫ (Q.projJ X).rational)
  rw [Preadditive.add_comp,Category.assoc,← changeF_incF_assoc,
    ← rational_comp,incF_projJ,rational_zero,Limits.comp_zero,Limits.comp_zero,
    zero_add,Category.assoc, Category.id_comp] at t
  exact t

@[reassoc]
lemma col_changeJ (p : Nat.Primes) (x) :
    (P.jetJ X p).col x ≫ (P.changeJ Q X).toFinite p = (Q.jetJ X p).col x := by
  obtain ⟨y,rfl⟩ := X.tan_surjective p x
  rw [← jetD_projJ,Category.assoc,← rational_toFinite,← toFinite_comp,
    projJ_changeJ,toFinite_comp,col_changeD_assoc,rational_toFinite,jetD_projJ]

lemma changeD_unique (p : Nat.Primes) (f : (P.D X).rational ⟶ (Q.D X).rational)
    (h : ∀ x, (P.jetD X p).col x ≫ f.toFinite p = (Q.jetD X p).col x) :
    f = P.changeD Q X :=
  toFinite_inj p ((P.jetD X p).col_ext fun x => by rw [h,col_changeD])

lemma changeD_comp :
    P.changeD Q X ≫ Q.changeD R X = P.changeD R X :=
  changeD_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_comp,col_changeD_assoc,col_changeD])

lemma changeD_self : P.changeD P X = 𝟙 _ :=
  (changeD_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_id,Category.comp_id])).symm

def shiftD : (P.D X).rational ≅ (Q.D X).rational where
  hom := P.changeD Q X
  inv := Q.changeD P X
  hom_inv_id := by rw [changeD_comp,changeD_self]
  inv_hom_id := by rw [changeD_comp,changeD_self]

@[reassoc]
lemma jetD_shiftD (p : Nat.Primes) (x) :
    (P.jetD X p).col x ≫ (P.shiftD Q X).hom.toFinite p = (Q.jetD X p).col x :=
  P.col_changeD ..

lemma symm_shiftD : (P.shiftD Q X).symm = Q.shiftD P X := rfl

lemma changeF_unique (p : Nat.Primes) (f : (P.F X).rational ⟶ (Q.F X).rational)
    (h : ∀ x, (P.jetF X p).col x ≫ f.toFinite p = (Q.jetF X p).col x) :
    f = P.changeF Q X :=
  toFinite_inj p ((P.jetF X p).col_ext fun x => by rw [h,col_changeF])

lemma changeF_comp :
    P.changeF Q X ≫ Q.changeF R X = P.changeF R X :=
  changeF_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_comp,col_changeF_assoc,col_changeF])

lemma changeF_self : P.changeF P X = 𝟙 _ :=
  (changeF_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_id,Category.comp_id])).symm

def shiftF : (P.F X).rational ≅ (Q.F X).rational where
  hom := P.changeF Q X
  inv := Q.changeF P X
  hom_inv_id := by rw [changeF_comp,changeF_self]
  inv_hom_id := by rw [changeF_comp,changeF_self]

@[reassoc]
lemma jetF_shiftF (p : Nat.Primes) (x) :
    (P.jetF X p).col x ≫ (P.shiftF Q X).hom.toFinite p = (Q.jetF X p).col x :=
  P.col_changeF ..

lemma symm_shiftF : (P.shiftF Q X).symm = Q.shiftF P X := rfl

lemma changeJ_unique (p : Nat.Primes) (f : (P.J X).rational ⟶ (Q.J X).rational)
    (h : ∀ x, (P.jetJ X p).col x ≫ f.toFinite p = (Q.jetJ X p).col x) :
    f = P.changeJ Q X :=
  toFinite_inj p ((P.jetJ X p).col_ext fun x => by rw [h,col_changeJ])

lemma changeJ_comp :
    P.changeJ Q X ≫ Q.changeJ R X = P.changeJ R X :=
  changeJ_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_comp,col_changeJ_assoc,col_changeJ])

lemma changeJ_self : P.changeJ P X = 𝟙 _ :=
  (changeJ_unique _ _ _ ⟨2,Nat.prime_two⟩ _ (fun x => by rw [toFinite_id,Category.comp_id])).symm

def shiftJ : (P.J X).rational ≅ (Q.J X).rational where
  hom := P.changeJ Q X
  inv := Q.changeJ P X
  hom_inv_id := by rw [changeJ_comp,changeJ_self]
  inv_hom_id := by rw [changeJ_comp,changeJ_self]

@[reassoc]
lemma jetJ_shiftJ (p : Nat.Primes) (x) :
    (P.jetJ X p).col x ≫ (P.shiftJ Q X).hom.toFinite p = (Q.jetJ X p).col x :=
  P.col_changeJ ..

lemma symm_shiftJ : (P.shiftJ Q X).symm = Q.shiftJ P X := rfl

@[reassoc]
lemma incF_shiftD :
    (P.incF X).rational ≫ (P.shiftD Q X).hom = (P.shiftF Q X).hom ≫ (Q.incF X).rational :=
  (P.changeF_incF Q X).symm

@[reassoc]
lemma projJ_shiftJ :
    (P.projJ X).rational ≫ (P.shiftJ Q X).hom = (P.shiftD Q X).hom ≫ (Q.projJ X).rational :=
  P.projJ_changeJ Q X

@[reassoc]
lemma cCol_shiftD (x : X.obj.ι → ℂ)
    (hx : X.obj.conj.castInt ℂ *ᵥ x = fun i => conj (x i)) :
    P.cCol X x ≫ (P.shiftD Q X).hom.toReal = Q.cCol X x :=
  (P.existsD Q X).choose_spec.2 x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
