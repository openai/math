import OAI.CategoryTheory.TwistedComplex.Generation
import OAI.Geometry.Skein.SignedDisk.WebSector.GradedQuotient
import OAI.Geometry.Skein.SignedDisk.WebSector.Model

/-!
Composition and the two web products descend to graded hom spaces and commute with specialization.
-/

/-! Realize the two fibers on the web objects. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

open Lee.ModFour in
lemma inDegree_one {A B : Type} [Fintype A] [Finite B] (M : Matching A B) :
    IsPolynomialAt 0 (1 : M.StateMatrix M) :=
  (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).2
    ⟨Matching.identity_filtered, by rw [ModFour.Homogeneous, quarterTurn_one, phase_zero, one_smul]⟩

inductive Base
| formal
| special

variable (S : WebModel) (b : Base) (x y : S.Obj)

def matrixSpace (q : ℤ) : Submodule ℂ (S.matrices x y) :=
  polynomialSpace (S.diagram x) (S.diagram y) q

def relations (q : ℤ) : Submodule ℂ (matrixSpace S x y q) :=
  match b with
  | .formal => ⊥
  | .special => (matrixSpace S x y (q-4)).comap (matrixSpace S x y q).subtype

def gradedQuotient :=
  GradedQuotient.quotientSum (fun q => matrixSpace S x y q) (WebSector.relations S b x y)

def gradedHom := (gradedQuotient S b x y).complex

variable {S x y}

def ofDegree (q : ℤ) : matrixSpace S x y q →ₗ[ℂ] gradedHom S b x y :=
  (gradedQuotient S b x y).includeDegree q

def homClass {q : ℤ} {f : S.matrices x y} (hf : IsPolynomialAt q f) : gradedHom S b x y :=
  ofDegree b q ⟨f, hf⟩

variable {p q : ℤ} {d : Degree} {f g : S.matrices x y}

lemma loc_homClass (hf : IsPolynomialAt q f) :
    CategoryTheory.TwistedComplex.Homogeneous (qDegree q) (homClass b hf) :=
  (gradedQuotient ..).homogeneous ..

lemma homClass_congr (hf : IsPolynomialAt p f) (hg : IsPolynomialAt q g) (e : p = q) (e' : f = g) :
    homClass b hf = homClass b hg := by subst q g; rfl

lemma homClass_zero (q : ℤ) :
    homClass (S := S) (x := x) (y := y) b (isPolynomialAt_zero _ _ q) = 0 :=
  map_zero (ofDegree b q)

lemma homClass_add (hf : IsPolynomialAt q f) (hg : IsPolynomialAt q g) :
    homClass (S := S) (x := x) (y := y) b (hf.add hg) = homClass b hf + homClass b hg :=
  map_add (ofDegree (x := x) (y := y) b q) ⟨f, hf⟩ ⟨g, hg⟩

lemma homClass_smul (c : ℂ) (hf : IsPolynomialAt q f) :
    homClass (S := S) (x := x) (y := y) b (hf.smul c) = c • homClass b hf :=
  map_smul (ofDegree (x := x) (y := y) b q) c ⟨f, hf⟩

lemma homClass_special (hf : IsPolynomialAt q f) :
    homClass .special hf = 0 ↔ IsPolynomialAt (q-4) f :=
  (gradedQuotient ..).kernel ..

lemma homClass_sum {I : Type*} [Fintype I] (f : I → S.matrices x y)
    (h : ∀ i, IsPolynomialAt q (f i))
    {g} (hg : IsPolynomialAt q g) (sum : ∑ i, f i = g) :
    ∑ i, homClass b (h i) = homClass (S := S) (x := x) (y := y) b hg := by
  unfold homClass
  rw [← map_sum]
  apply congrArg
  exact Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact sum)

variable {b}

lemma d_eq_zero (u : gradedHom S b x y) : ∂₀ u = 0 := (gradedQuotient ..).d_eq_zero _

lemma homClass_ind {P : gradedHom S b x y → Prop} (u : gradedHom S b x y)
    (polynomialClass : ∀ q (f : S.matrices x y) (hf : IsPolynomialAt q f), P (homClass b hf))
    (add : ∀ u v, P u → P v → P (u+v)) : P u :=
  (gradedQuotient ..).induction (fun q f => polynomialClass q f.1 f.2) add u

lemma exists_homClass {u : gradedHom S b x y} (hu : CategoryTheory.TwistedComplex.Homogeneous d u) :
    u = 0 ∨ ∃ (q : ℤ) (f : S.matrices x y) (hf : IsPolynomialAt q f), d = qDegree q ∧
      homClass b hf = u := by
  rcases (gradedQuotient S b x y).spans hu with h | ⟨q,⟨f,hf⟩,e,e'⟩
  · exact .inl h
  · exact .inr ⟨q, f, hf, e, e'⟩

lemma homClass_of_qDegree {u : gradedHom S b x y} (hu : CategoryTheory.TwistedComplex.Homogeneous
      (qDegree q) u) :
    ∃ f : S.matrices x y, ∃ hf : IsPolynomialAt q f, homClass b hf = u := by
  rcases exists_homClass hu with rfl | ⟨p,f,hf,e,e'⟩
  · exact ⟨_, _, homClass_zero ..⟩
  · cases show q = p from congrArg Prod.snd e
    exact ⟨f, hf, e'⟩

def unroll {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : ∀ q, matrixSpace S x y q →ₗ[ℂ] V) :
    gradedHom S .formal x y →ₗ[ℂ] V :=
  (gradedQuotient ..).lift F (fun q a ha => by
    have : a = 0 := ha
    rw [this, map_zero])

lemma unroll_homClass {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : ∀ q, matrixSpace S x y q →ₗ[ℂ] V) (hf : IsPolynomialAt q f) :
    unroll F (homClass .formal hf) = F q ⟨f, hf⟩ :=
  (gradedQuotient ..).lift_ofDegree ..

/-- Evaluate at T=1. -/
def evalMatrix : gradedHom S .formal x y →ₗ[ℂ] S.matrices x y :=
  unroll fun _ => (matrixSpace ..).subtype

lemma evalMatrix_homClass (hf : IsPolynomialAt q f) : evalMatrix (homClass .formal hf) = f :=
  unroll_homClass _ _

lemma evalMatrix_weighted (u : gradedHom S .formal x y) :
    evalMatrix u ∈ Matching.supportedMaps _ _ := by
  induction u using homClass_ind with
  | polynomialClass _ _ hf => rw [evalMatrix_homClass]; exact hf.1
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j

def reduceAtZero : gradedHom S .formal x y →ₗ[ℂ] gradedHom S .special x y :=
  unroll (ofDegree .special)

lemma reduceAtZero_homClass (hf : IsPolynomialAt q f) :
    reduceAtZero (homClass .formal hf) = homClass .special hf :=
  unroll_homClass _ _

lemma reduceAtZero_loc {u : gradedHom S .formal x y}
    (hu : CategoryTheory.TwistedComplex.Homogeneous d u) :
    CategoryTheory.TwistedComplex.Homogeneous d (reduceAtZero u) := by
  rcases exists_homClass hu with rfl | ⟨q,f,hf,rfl,rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · rw [reduceAtZero_homClass]; exact loc_homClass _ _

lemma reduceAtZero_surj : Function.Surjective (reduceAtZero (x := x) (y := y)) := by
  intro u
  induction u using homClass_ind with
  | polynomialClass => exact ⟨_,reduceAtZero_homClass _⟩
  | add _ _ i j =>
    obtain ⟨u, rfl⟩ := i
    obtain ⟨v, rfl⟩ := j
    exact ⟨_, map_add ..⟩

def Admissible (d : Degree) (f : S.matrices x y) :=
  (d.1 ≠ 0 → f = 0) ∧ IsPolynomialAt d.2 f

lemma evalMatrix_admissible {u : gradedHom S .formal x y}
    (hu : CategoryTheory.TwistedComplex.Homogeneous d u) :
    Admissible d (evalMatrix u) := by
  rcases exists_homClass hu with rfl | ⟨q,f,hf,rfl,rfl⟩
  · rw [map_zero]; exact ⟨fun _ => rfl, isPolynomialAt_zero ..⟩
  · rw [evalMatrix_homClass]; exact ⟨fun h => (h rfl).elim, hf⟩

lemma evalMatrix_surj (hp : Admissible d f) :
    ∃ u : gradedHom S .formal x y, CategoryTheory.TwistedComplex.Homogeneous d u ∧ evalMatrix u =
      f := by
  by_cases h : d.1 = 0
  · exact ⟨homClass .formal hp.2, by
      have := loc_homClass .formal hp.2
      rwa [show qDegree d.2 = d from Prod.ext h.symm rfl] at this,
      evalMatrix_homClass _⟩
  · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (hp.1 h).symm⟩

lemma evalMatrix_zero {u : gradedHom S .formal x y}
    (hu : CategoryTheory.TwistedComplex.Homogeneous d u) (e : evalMatrix u = 0) :
    u = 0 := by
  rcases exists_homClass hu with h | ⟨q,f,hf,rfl,rfl⟩
  · exact h
  · rw [evalMatrix_homClass] at e
    subst f
    exact homClass_zero ..

lemma evalMatrix_inj {u v : gradedHom S .formal x y}
    (hu : CategoryTheory.TwistedComplex.Homogeneous d u)
    (hv : CategoryTheory.TwistedComplex.Homogeneous d v)
    (e : evalMatrix u = evalMatrix v) : u = v :=
  sub_eq_zero.mp (evalMatrix_zero (Submodule.sub_mem _ hu hv) (by rw [map_sub, e, sub_self]))

lemma reduceAtZero_zero_iff {u : gradedHom S .formal x y}
    (hu : CategoryTheory.TwistedComplex.Homogeneous d u) :
    reduceAtZero u = 0 ↔ Admissible (d - qDegree 4) (evalMatrix u) := by
  rcases exists_homClass hu with rfl | ⟨q,f,hf,rfl,rfl⟩
  · rw [map_zero, map_zero]
    exact ⟨fun _ => ⟨fun _ => rfl, isPolynomialAt_zero ..⟩, fun _ => rfl⟩
  · rw [reduceAtZero_homClass, homClass_special, evalMatrix_homClass]
    exact ⟨fun h => ⟨fun k => (k rfl).elim, h⟩, And.right⟩

end

end OAI.Geometry.Skein.SignedDisk.WebSector

/-! Lift bilinear maps. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

variable {S T U : WebModel}

structure BilinearOp (x x' : S.Obj) (y y' : T.Obj) (z z' : U.Obj) where
  matrixMap : ℤ → ℤ → S.matrices x x' →ₗ[ℂ] T.matrices y y' →ₗ[ℂ] U.matrices z z'
  inDegree : ∀ {p q} {f : S.matrices x x'} {g : T.matrices y y'},
    IsPolynomialAt p f → IsPolynomialAt q g → IsPolynomialAt (p+q) (matrixMap p q f g)
  degreeBound : ∀ {p q} {f : S.matrices x x'} {g : T.matrices y y'},
    IsPolynomialAt p f → IsPolynomialAt q g →
    matrixMap (p+4) q f g = matrixMap p q f g ∧ matrixMap p (q+4) f g = matrixMap p q f g

namespace BilinearOp
variable {x x' : S.Obj} {y y' : T.Obj} {z z' : U.Obj}
variable (R : BilinearOp x x' y y' z z') (b : Base)

private def onDegrees (p q : ℤ) :
    matrixSpace S x x' p →ₗ[ℂ] matrixSpace T y y' q →ₗ[ℂ] matrixSpace U z z' (p+q) where
  toFun f :=
    ((R.matrixMap p q f.val).comp (matrixSpace ..).subtype).codRestrict _
      (fun g => R.inDegree f.2 g.2)
  map_add' f f' := LinearMap.ext fun g =>
    Subtype.ext (congrArg (fun h => h g.val) (map_add (R.matrixMap p q) f.val f'.val))
  map_smul' c f := LinearMap.ext fun g =>
    Subtype.ext (congrArg (fun h => h g.val) (map_smul (R.matrixMap p q) c f.val))

private def toQuotient (p q : ℤ) :
    matrixSpace S x x' p →ₗ[ℂ] matrixSpace T y y' q →ₗ[ℂ] gradedHom U b z z' :=
  (R.onDegrees p q).compr₂ (ofDegree b _)

private lemma factors :
    ∃ F : gradedHom S b x x' →ₗ[ℂ] gradedHom T b y y' →ₗ[ℂ] gradedHom U b z z',
      ∀ p q f g, F (ofDegree b p f) (ofDegree b q g) = R.toQuotient b p q f g := by
  apply (gradedQuotient ..).descend₂ (gradedQuotient ..)
  · intro p q f hf g
    cases b with
    | formal =>
      have : f = 0 := hf
      simp [this]
    | special =>
      change IsPolynomialAt (p-4) f.val at hf
      exact (homClass_special (S := U) (x := z) (y := z') (R.inDegree f.2 g.2)).2 (by
        have e := (R.degreeBound hf g.2).1
        rw [sub_add_cancel] at e
        rw [e, show p+q-4 = p-4+q by omega]
        exact R.inDegree hf g.2)
  · intro p q f g hg
    cases b with
    | formal =>
      have : g = 0 := hg
      simp [this]
    | special =>
      change IsPolynomialAt (q-4) g.val at hg
      exact (homClass_special (S := U) (x := z) (y := z') (R.inDegree f.2 g.2)).2 (by
        have e := (R.degreeBound f.2 hg).2
        rw [sub_add_cancel] at e
        rw [e, add_sub_assoc]
        exact R.inDegree f.2 hg)

def bilinear : gradedHom S b x x' →ₗ[ℂ] gradedHom T b y y' →ₗ[ℂ] gradedHom U b z z' :=
  (R.factors b).choose

lemma op_homClass {p q} {f : S.matrices x x'} {g : T.matrices y y'} (hf : IsPolynomialAt p f)
    (hg : IsPolynomialAt q g) :
    R.bilinear b (homClass b hf) (homClass b hg) =
      homClass (S := U) (x := z) (y := z') b (R.inDegree hf hg) :=
  (R.factors b).choose_spec p q ⟨f, hf⟩ ⟨g, hg⟩

def pair : Pairing (gradedHom S b x x') (gradedHom T b y y') (gradedHom U b z z') where
  e := R.bilinear b
  deg := by
    intro i j u v hu hv
    rcases exists_homClass hu with rfl | ⟨p,f,hf,rfl,rfl⟩
    · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    rcases exists_homClass hv with rfl | ⟨q,g,hg,rfl,rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    rw [op_homClass, ← qDegree_add]
    exact loc_homClass _ _
  diff := by
    have h {S : WebModel} {x y : S.Obj} (u : gradedHom S b x y) : (gradedHom ..).d u = 0 :=
      d_eq_zero u
    intros
    rw [h, h, h]
    simp

lemma reduceAtZero_op (u : gradedHom S .formal x x') (v : gradedHom T .formal y y') :
    reduceAtZero (R.bilinear .formal u v) = R.bilinear .special (reduceAtZero u)
      (reduceAtZero v) := by
  induction u using homClass_ind with
  | add => simp [*]
  | polynomialClass =>
    induction v using homClass_ind with
    | add => simp [*]
    | polynomialClass => rw [op_homClass,reduceAtZero_homClass,reduceAtZero_homClass,reduceAtZero_homClass,op_homClass]

lemma colorMap_op
    (F : S.matrices x x' →ₗ[ℂ] T.matrices y y' →ₗ[ℂ] U.matrices z z')
    (e : ∀ p q f g, IsPolynomialAt p f → IsPolynomialAt q g → R.matrixMap p q f g = F f g)
    (u : gradedHom S .formal x x') (v : gradedHom T .formal y y') :
    evalMatrix (R.bilinear .formal u v) = F (evalMatrix u) (evalMatrix v) := by
  induction u using homClass_ind with
  | add => simp [*]
  | polynomialClass _ _ hf =>
    induction v using homClass_ind with
    | add => simp [*]
    | polynomialClass _ _ hg =>
      rw [op_homClass, evalMatrix_homClass, evalMatrix_homClass, evalMatrix_homClass,
          e _ _ _ _ hf hg]

end BilinearOp

end

end OAI.Geometry.Skein.SignedDisk.WebSector

/-! Web-generator dg categories and reduction. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

variable {S : WebModel} {x y z w : S.Obj} {b : Base}

def composition (x y z : S.Obj) : BilinearOp y z x y x z where
  matrixMap _ _ := {
    toFun f := {
      toFun := fun g => f * g
      map_add' := fun _ _ => Matrix.mul_add ..
      map_smul' := fun _ _ => Matrix.mul_smul ..
    }
    map_add' := fun _ _ => LinearMap.ext fun _ => Matrix.add_mul ..
    map_smul' := fun _ _ => LinearMap.ext fun _ => Matrix.smul_mul ..
  }
  inDegree hf hg := hg.mul hf
  degreeBound _ _ := ⟨rfl, rfl⟩

private def compose : gradedHom S b y z →ₗ[ℂ] gradedHom S b x y →ₗ[ℂ] gradedHom S b x z :=
  (composition x y z).bilinear b

private lemma compose_homClass {p q} {f : S.matrices y z} {g : S.matrices x y}
    (hf : IsPolynomialAt p f) (hg : IsPolynomialAt q g) :
    compose (homClass b hf) (homClass b hg) =
      homClass (S := S) (x := x) (y := z) b (hg.mul hf) :=
  (composition x y z).op_homClass b hf hg

private lemma compose_assoc
    (u : gradedHom S b z w) (v : gradedHom S b y z) (t : gradedHom S b x y) :
    compose u (compose v t) = compose (compose u v) t := by
  induction u using homClass_ind with
  | add => simp [*]
  | polynomialClass =>
    induction v using homClass_ind with
    | add => simp [*]
    | polynomialClass =>
      induction t using homClass_ind with
      | add => simp [*]
      | polynomialClass =>
        rw [compose_homClass, compose_homClass, compose_homClass, compose_homClass]
        exact homClass_congr _ _ _ (add_assoc ..).symm (Matrix.mul_assoc ..).symm

/-- Web-only dg category. -/
def WebModel.category (S : WebModel) (b : Base) : Morita.BundledCategory where
  Obj := S.Obj
  underlying := {
    homComplex := gradedHom S b
    compPair := fun x y z => (composition x y z).pair b
    assoc := compose_assoc
    id := fun x => homClass (S := S) (x := x) (y := x) b (inDegree_one _)
    id_degree := fun _ => loc_homClass _ _
    id_closed := fun _ => d_eq_zero _
    id_comp := by
      intro x y u
      change compose _ _ = _
      induction u using homClass_ind with
      | add => simp [*]
      | polynomialClass =>
        rw [compose_homClass]
        exact homClass_congr _ _ _ (zero_add _) (Matrix.one_mul _)
    comp_id := by
      intro x y u
      change compose _ _ = _
      induction u using homClass_ind with
      | add => simp [*]
      | polynomialClass =>
        rw [compose_homClass]
        exact homClass_congr _ _ _ (add_zero _) (Matrix.mul_one _)
  }

/-- `homClass` with categorical endpoints. -/
def ofMatrix (b : Base) {q} {f : S.matrices x y} (hf : IsPolynomialAt q f) :
    (S.category b).homComplex x y :=
  homClass b hf

def evaluate : (S.category .formal).homComplex x y →ₗ[ℂ] S.matrices x y := evalMatrix

lemma evaluate_ofMatrix {q} {f : S.matrices x y} (hf : IsPolynomialAt q f) :
    evaluate (ofMatrix .formal hf) = f := evalMatrix_homClass hf

lemma loc_ofMatrix {q} {f : S.matrices x y} (hf : IsPolynomialAt q f) :
    Homogeneous (qDegree q) (ofMatrix b hf) := loc_homClass b hf

lemma ofMatrix_mul {p q} {f : S.matrices y z} {g : S.matrices x y}
    (hf : IsPolynomialAt p f) (hg : IsPolynomialAt q g) :
    ofMatrix b hf ⊚₀ ofMatrix b hg = ofMatrix b (hg.mul hf) :=
  compose_homClass hf hg

lemma e_ofMatrix : unit (S.category b) x = ofMatrix b (inDegree_one _) := rfl

lemma evaluate_e : evaluate (unit (S.category .formal) x) = 1 := by
  rw [e_ofMatrix, evaluate_ofMatrix]

lemma ofMatrix_congr {p q} {f g : S.matrices x y}
    (hf : IsPolynomialAt p f) (hg : IsPolynomialAt q g) (e : p = q) (e' : f = g) :
    ofMatrix b hf = ofMatrix b hg := homClass_congr b hf hg e e'

lemma ofMatrix_ind {P : (S.category b).homComplex x y → Prop} (u : (S.category b).homComplex x y)
    (tag : ∀ q (f : S.matrices x y) (hf : IsPolynomialAt q f), P (ofMatrix b hf))
    (add : ∀ u v, P u → P v → P (u+v)) : P u :=
  homClass_ind u tag add

lemma evaluate_mul (u : (S.category .formal).homComplex y z)
    (v : (S.category .formal).homComplex x y) :
    evaluate (u ⊚₀ v) = evaluate u * evaluate v :=
  (composition x y z).colorMap_op ((composition x y z).matrixMap 0 0) (by intros; rfl) u v

lemma evaluate_loc {u : (S.category .formal).homComplex x y} {d} (h : Homogeneous d u) :
    Admissible d (evaluate u) := evalMatrix_admissible h

lemma evaluate_inj {u v : (S.category .formal).homComplex x y} {d}
    (h : Homogeneous d u) (h' : Homogeneous d v) (e : evaluate u = evaluate v) : u = v :=
  evalMatrix_inj h h' e

lemma evaluate_surj {d} {f : S.matrices x y} (h : Admissible d f) :
    ∃ u : (S.category .formal).homComplex x y, Homogeneous d u ∧ evaluate u = f :=
  evalMatrix_surj h

lemma d_gradedCategory (u : (S.category b).homComplex x y) : ∂₀ u = 0 := d_eq_zero _

def specialize :
    (S.category .formal).homComplex x y →ₗ[ℂ] (S.category .special).homComplex x y := reduceAtZero

lemma specialize_surj : Function.Surjective (specialize (x := x) (y := y)) := reduceAtZero_surj

lemma specialize_ofMatrix {q} {f : S.matrices x y} (hf : IsPolynomialAt q f) :
    specialize (ofMatrix .formal hf) = ofMatrix .special hf := reduceAtZero_homClass hf

lemma specialize_zero_iff {d} {u : (S.category .formal).homComplex x y} (h : Homogeneous d u) :
    specialize u = 0 ↔ Admissible (d-qDegree 4) (evaluate u) :=
  reduceAtZero_zero_iff h

/-- Reduction at T=0. -/
def WebModel.reduction (S : WebModel) : S.category .formal ⥤₀ S.category .special where
  obj x := x
  map x y := {
    map := specialize
    preservesDegree := fun _ _ h => reduceAtZero_loc h
    comm := fun u => by
      change specialize (∂₀ u) = ∂₀ (specialize u)
      erw [d_gradedCategory, map_zero, d_gradedCategory]
  }
  map_comp := fun {x y z} u v => (composition x y z).reduceAtZero_op u v
  map_unit := fun _ => specialize_ofMatrix _

end

end OAI.Geometry.Skein.SignedDisk.WebSector

/-! Binary operations lift to strict dg functors in both fibers. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

variable {S T U : WebModel} {b : Base}
variable {x x' x'' : S.Obj} {y y' y'' : T.Obj}

lemma interchange_qDegree (p q) : koszulSign (qDegree p) (qDegree q) = 1 := by
  simp [koszulSign, qDegree]

lemma web_pair_ind
    {P : ((S.category b).tensorProduct (T.category b)).homComplex (x, y) (x', y') → Prop}
    (u : ((S.category b).tensorProduct (T.category b)).homComplex (x, y) (x', y'))
    (zero : P 0)
    (tag : ∀ p q (f : S.matrices x x') (g : T.matrices y y') (hf : IsPolynomialAt p f)
        (hg : IsPolynomialAt q g),
      P (ofMatrix b hf ⊗₀ ofMatrix b hg))
    (add : ∀ u v, P u → P v → P (u+v)) : P u := by
  change CategoryTheory.BigradedDG.tensor ((S.category b).homComplex x x')
    ((T.category b).homComplex y y') at u
  induction u using Tensor.induction with
  | _zero => exact zero
  | _add => apply add <;> assumption
  | _prod v w =>
    change P (v ⊗₀ w)
    induction v using ofMatrix_ind with
    | add => rw [map_add,LinearMap.add_apply]; apply add <;> assumption
    | tag =>
      induction w using ofMatrix_ind with
      | add => rw [map_add]; apply add <;> assumption
      | tag => apply tag

namespace BinaryOp
variable (B : BinaryOp S T U)

def bilinearOp (x x' : S.Obj) (y y' : T.Obj) :
    BilinearOp x x' y y' (B.obj x y) (B.obj x' y') where
  matrixMap := B.matrixMap
  inDegree := B.inDegree
  degreeBound := B.degree_sum

def on :=
  Tensor.lift ((B.bilinearOp x x' y y').pair b)

def onHom :
    ((S.category b).tensorProduct (T.category b)).homComplex (x, y) (x', y') →ₗ[ℂ]
    (U.category b).homComplex (B.obj x y) (B.obj x' y') :=
  B.on.map

lemma onHom_ofMatrix {p q} {f : S.matrices x x'} {g : T.matrices y y'}
    (hf : IsPolynomialAt p f) (hg : IsPolynomialAt q g) :
    B.onHom (ofMatrix b hf ⊗₀ ofMatrix b hg) = ofMatrix b (B.inDegree hf hg) :=
  (B.bilinearOp ..).op_homClass b hf hg

lemma onHom_mul
    (u : ((S.category b).tensorProduct (T.category b)).homComplex (x', y') (x'', y''))
    (v : ((S.category b).tensorProduct (T.category b)).homComplex (x, y) (x', y')) :
    B.onHom (u ⊚₀ v) = B.onHom u ⊚₀ B.onHom v := by
  induction u using web_pair_ind with
  | zero => simp
  | add => simp [*]
  | tag p' q' f' g' hf' hg' =>
    induction v using web_pair_ind with
    | zero => simp
    | add => simp [*]
    | tag p q f g hf hg =>
      erw [mul_tensor (loc_ofMatrix hg') (loc_ofMatrix hf), interchange_qDegree, one_smul,
        ofMatrix_mul, ofMatrix_mul, onHom_ofMatrix, onHom_ofMatrix, onHom_ofMatrix, ofMatrix_mul]
      exact ofMatrix_congr _ _ (by omega) (B.map_mul hf hg hf' hg')

lemma onHom_e :
    B.onHom (unit ((S.category b).tensorProduct (T.category b)) (x, y)) = unit _ _ := by
  erw [← tensor_unit, e_ofMatrix, e_ofMatrix, e_ofMatrix, onHom_ofMatrix]
  exact ofMatrix_congr _ _ rfl (B.map_id ..)

/-- The strict dg functor. -/
def gradedCategory (b : Base) : (S.category b).tensorProduct (T.category b) ⥤₀ U.category b where
  obj v := B.obj v.1 v.2
  map _ _ := B.on
  map_comp u v := B.onHom_mul u v
  map_unit _ := B.onHom_e

end BinaryOp

end

end OAI.Geometry.Skein.SignedDisk.WebSector

/-! Pass to twisted complexes. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

open OAI.CategoryTheory.TwistedComplex TangleMovie.Foam

abbrev WebModel.complexes (S : WebModel) (b : Base) := twisted (S.category b)

abbrev WebModel.web (S : WebModel) (b : Base) : S.Obj → S.complexes b :=
  singleton (S := S.category b)

variable {S T U : WebModel} {b : Base} {x y z : S.Obj}

abbrev BinaryOp.onComplexes (B : BinaryOp S T U) (b : Base) :
    (S.complexes b).tensorProduct (T.complexes b) ⥤₀ U.complexes b :=
  extendFunctor₂ (B.gradedCategory b)

abbrev reduce (S : WebModel) :
    S.complexes .formal ⥤₀ S.complexes .special := extendFunctor S.reduction

def baseChangeIso (x : S.Obj) :
    ChainIso (S.complexes .special) ((reduce S).obj (S.web .formal x)) (S.web .special x) :=
  (componentIso S.reduction x).symm

lemma d_web (f : (S.complexes b).homComplex (S.web b x) (S.web b y)) : ∂₀ f = 0 := by
  obtain ⟨f, rfl⟩ := inclusionMap_bij.2 f
  erw [d_inclusionMap, d_gradedCategory, map_zero]

def toHomology :
    (S.category b).homComplex x y →ₗ[ℂ] (S.complexes b).cohomology (S.web b x) (S.web b y) where
  toFun f := ((S.complexes b).homComplex ..).cl (inclusionMap f) (d_web _)
  map_add' := by
    intros
    erw [← Cochain.cl_add]
    exact Cochain.cl_congr _ (map_add ..)
  map_smul' := by
    intros
    erw [← Cochain.cl_smul]
    exact Cochain.cl_congr _ (map_smul ..)

lemma toHomology_bij :
    Function.Bijective (toHomology (S := S) (b := b) (x := x) (y := y)) := by
  let C := (S.complexes b).homComplex (S.web b x) (S.web b y)
  constructor
  · intro f g h
    obtain ⟨u, e⟩ := (C.cl_eq (d_web (inclusionMap f)) (d_web (inclusionMap g))).1 h
    exact inclusionMap_bij.1 (sub_eq_zero.mp (e.symm.trans (d_web u)))
  · intro f
    obtain ⟨u, hu, rfl⟩ := C.surj f
    obtain ⟨u, rfl⟩ := inclusionMap_bij.2 u
    exact ⟨u, rfl⟩

def homologyEquiv :
    (S.category b).homComplex x y ≃ₗ[ℂ] (S.complexes b).cohomology (S.web b x) (S.web b y) :=
  LinearEquiv.ofBijective _ toHomology_bij

lemma gr_homologyEquiv {f : (S.category b).homComplex x y} {d} (h : Homogeneous d f) :
    Morita.Homogeneous d (homologyEquiv f) :=
  ((S.complexes b).homComplex ..).cl_G _ (homogeneous_inclusionMap h)

lemma homologyEquiv_mul (f : (S.category b).homComplex y z) (g : (S.category b).homComplex x y) :
    homologyEquiv (f ⊚₀ g) = homologyEquiv f ⋄ homologyEquiv g :=
  (Cochain.cl_congr _ (inclusionMap_mul ..)).trans
    (Pairing.H_cl _ _ _).symm

lemma homologyEquiv_e (b : Base) (x : S.Obj) :
    homologyEquiv (unit (S.category b) x) = (S.complexes b).one _ :=
  Cochain.cl_congr _ (inclusionMap_unit ..)

lemma reduction_give (f : (S.category .formal).homComplex x y) :
    (baseChangeIso y).val ⊚₀ map (reduce S) (inclusionMap f) ⊚₀ (baseChangeIso x).inv =
      inclusionMap (specialize f) := by
  have e : (baseChangeIso y).inv ⊚₀ inclusionMap (specialize f) =
      map (reduce S) (inclusionMap f) ⊚₀ (baseChangeIso x).inv :=
    componentIso_map S.reduction f
  rw [← e, ChainIso.val_inv_assoc]

private lemma layout_act {P Q : Morita.BundledCategory} (F : P ⥤₀ Q)
    {i j : P} {k l : Q} (p : ChainIso Q (F.obj i) k) (q : ChainIso Q (F.obj j) l)
    {u : P.homComplex i j} (du : ∂₀ u = 0) {v : Q.homComplex k l} (dv : ∂₀ v = 0)
    (e : q.val ⊚₀ map F u ⊚₀ p.inv = v) :
    q.iso.val ⋄ (Morita.BundledCategory.StrictFunctor.mapCohomology F
        ((P.homComplex i j).cl u du)) ⋄ p.iso.inv = (Q.homComplex k l).cl v dv := by
  change (Q.homComplex ..).cl q.val q.closed ⋄
    (mapH (F.map i j) _) ⋄ (Q.homComplex ..).cl p.inv p.closedInv = _
  erw [mapH_cl, Morita.IndexedCategory.mul, Morita.IndexedCategory.mul, Pairing.H_cl]
  exact Cochain.cl_congr _ e

lemma reduction_homologyEquiv (f : (S.category .formal).homComplex x y) :
    (baseChangeIso y).iso.val ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology (reduce S)
      (homologyEquiv f) ⋄ (baseChangeIso x).iso.inv =
      homologyEquiv (specialize f) :=
  layout_act (reduce S) (baseChangeIso x) (baseChangeIso y) (d_web _) (d_web _) (reduction_give f)

variable {I : Type} (pl : I → S.Obj)

lemma decomposition_fill (E : Decomposition pl y) (M : Morita.RightModule
      (S.complexes b).underlying)
    (h : ∀ i, Acyclic (M.c () (S.web b (pl i)))) :
    Acyclic (M.c () (S.web b y)) := by
  choose q hi hp using E.degree
  refine acyclic_split (fun i => S.web b (pl (E.summand i)))
    (fun i => inclusionMap (ofMatrix b (hi i)))
    (fun i => inclusionMap (ofMatrix b (hp i)))
    (fun _ => d_web _) (fun _ => d_web _)
    ?_ (fun i => h _)
  conv_lhs => enter [2, i]; erw [← inclusionMap_mul, ofMatrix_mul]
  erw [← map_sum, ← inclusionMap_unit, e_ofMatrix]
  apply congrArg
  have ov (i) : IsPolynomialAt 0 (E.inclusion i * E.projection i) :=
    add_neg_cancel (q i) ▸ (hp i).mul (hi i)
  refine Eq.trans ?_ (homClass_sum b _ ov (inDegree_one _) E.total)
  exact Finset.sum_congr rfl fun i _ =>
    ofMatrix_congr _ _ (add_neg_cancel (q i)) rfl

lemma decomposition_generates (split : ∀ y, Nonempty (Decomposition pl y)) (b : Base) :
    (S.complexes b).Generates (fun i => S.web b (pl i)) := by
  intro M h
  exact generates (S.category b) M fun y => (acyclic_iff _).1
    (decomposition_fill pl (split y).some M (fun i => (acyclic_iff _).2 (h i)))

end

end OAI.Geometry.Skein.SignedDisk.WebSector
