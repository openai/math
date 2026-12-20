module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Entries
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Tensor
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverX

/-!
# Integral matrices on boxes and arcs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space QMat CategoryTheory Curve
open scoped Quaternion

variable {ι κ μ : Type} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def ints (A : QMat ι κ) : Matrix ι κ ℤ :=
  Matrix.of fun i j => gaussRe (A i j)

variable {A B : QMat ι κ}

lemma ints_cast (h : A.EntriesIn qInt) (i j) : (ints A i j : ℍ) = A i j := by
  obtain ⟨z,e⟩ := mem_qInt.mp (h i j)
  simp [ints, gaussRe, ←e]

lemma ints_of_eq {A : QMat ι κ} {i j} {z : ℤ} (e : A i j = z) : ints A i j = z := by
  simp [ints, gaussRe, e]

variable [Fintype κ]

def act (A : QMat ι κ) : (κ → G) →+ (ι → G) where
  toFun x i := ∑ j, ints A i j • x j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add, Finset.sum_add_distrib]

lemma act_apply (A : QMat ι κ) (x : κ → G) (i) :
    act A x i = ∑ j, ints A i j • x j := rfl

lemma act_mul [Fintype μ] {B : QMat κ μ} (h : A.EntriesIn qInt) (k : B.EntriesIn qInt)
    (x : μ → G) :
    act (A*B) x = act A (act B x) := by
  have e (i j) : ints (A*B) i j = ∑ z, ints A i z * ints B z j :=
    ints_of_eq (by simp [ints_cast h, ints_cast k, QMat.mul_apply, finsum_eq_sum_of_fintype])
  ext i
  simp only [act_apply, e, Finset.sum_smul, mul_smul (_ : ℤ) _ (_ : G), Finset.smul_sum]
  rw [Finset.sum_comm]

lemma act_add (h : A.EntriesIn qInt) (k : B.EntriesIn qInt) (x : κ → G) :
    act (A+B) x = act A x + act B x := by
  have e (i j) : ints (A+B) i j = ints A i j + ints B i j :=
    ints_of_eq (by simp [ints_cast h, ints_cast k])
  ext i; simp [act_apply, e, add_smul, Finset.sum_add_distrib]

lemma act_zsmul (h : A.EntriesIn qInt) (z : ℤ) (x : κ → G) :
    act (z • A) x = z • act A x := by
  have e (i j) : ints (z • A) i j = z * ints A i j :=
    ints_of_eq (by simp [ints_cast h, zsmul_eq_mul])
  ext i; simp [act_apply, e, mul_smul (_ : ℤ) _ (_ : G), Finset.smul_sum]

lemma act_neg (h : A.EntriesIn qInt) (x : κ → G) :
    act (-A) x = - act A x := by simpa using act_zsmul h (-1) x

lemma act_sub (h : A.EntriesIn qInt) (k : B.EntriesIn qInt) (x : κ → G) :
    act (A-B) x = act A x - act B x := by
  rw [sub_eq_add_neg, act_add h k.neg, act_neg k, sub_eq_add_neg]

@[simp] lemma act_one (x : κ → G) : act 1 x = x := by
  classical
  have e (i j : κ) : ints 1 i j = if i = j then 1 else 0 :=
    ints_of_eq (by simp [QMat.one_apply])
  ext; simp [act_apply, e, ite_smul]

lemma map_act (A : QMat ι κ) (f : G →+ H) (x : κ → G) (i) :
    f (act A x i) = act A (fun j => f (x j)) i := by simp [act_apply]

lemma mem_act (A : QMat ι κ) {S : AddSubgroup G} {x : κ → G} (hx : ∀ i, x i ∈ S) (i) :
    act A x i ∈ S :=
  sum_mem fun j _ => zsmul_mem (hx j) _

@[simp] lemma act_select [Finite ι] (f : ι → κ) (x : κ → G) (i) :
    act (select f) x i = x (f i) := by
  classical
  have e (j) : ints (select f) i j = if f i = j then 1 else 0 :=
    ints_of_eq (by simp [select_apply, eq_comm])
  simp [act_apply, e, ite_smul]

@[simp] lemma act_unit (i : κ) (x : κ → G) :
    act (unitRow i) x () = x i := by
  classical
  rw [show unitRow i = select (fun _ => i) by
    apply QMat.ext; rintro ⟨⟩ _; simp [unitRow_apply, select_apply, eq_comm]]
  exact act_select ..

abbrev pureE {ι : Type} : ι → Color := fun _ => .E

omit [Fintype κ] in
lemma int_mat (h : A.EntriesIn qInt) {g : Prop} : A.Integral g pureE pureE :=
  ⟨fun _ _ _ => rfl,h⟩

variable (E : Curve)

def beam (A : QMat ι κ) : Box E κ ⟶ Box E ι :=
  E.lin .none pureE pureE A

def scan (v : QRow κ) : Box E κ ⟶ E.X KB :=
  E.row .none .E pureE v

private lemma scalar_aux {X : Space KB} (f : X ⟶ (Color.E.curve E).X KB) (a : ℍ) :
    f ≫ E.scalar .none .E .E a = gaussRe a • f := by
  rw [Curve.scalar, colorId_self, colorI_E, Category.id_comp,
    smul_zero, add_zero, Hom.comp_zsmul, Category.comp_id]

lemma scan_def (v : QRow κ) :
    scan E v = ∑ i, ints v () i • coord E i := by
  rw [scan, row_eq, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact scalar_aux E (coord E i) (v () i)

lemma beam_coord (A : QMat ι κ) (i : ι) :
    beam E A ≫ coord E i = ∑ j, ints A i j • coord E j := by
  change E.lin .none pureE pureE A ≫ E.axis KB pureE i = _
  rw [lin_axis_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact scalar_aux E (coord E j) (A i j)

lemma beam_apply (A : QMat ι κ) {R} (x : Box E κ R) :
    beam E A x = act A x := by
  funext i
  change (beam E A ≫ coord E i) x = _
  rw [beam_coord, Hom.sum_apply]; rfl

lemma scan_apply (v : QRow κ) {R} (x : Box E κ R) :
    scan E v x = act v x () := by
  rw [scan_def, Hom.sum_apply]; rfl

omit [Fintype κ] in
lemma beam_add (A : QMat ι κ) : (beam E A).Additive :=
  E.lin_additive ..

omit [Fintype κ] in
lemma scan_add (v : QRow κ) : (scan E v).Additive :=
  E.row_additive ..

variable {F : NF}

private lemma over_int_sum (z : κ → ℤ) : (∑ i, z i • coord E i).Over F := by
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact ((Hom.Over.proj i).zsmul _).add ih

lemma over_scan (v : QRow κ) : (scan E v).Over F := by
  rw [scan_def]
  exact over_int_sum E (ints v ())

lemma over_beam (A : QMat ι κ) : (beam E A).Over F := by
  apply Hom.Over.of_proj
  intro i
  change (beam E A ≫ coord E i).Over F
  rw [beam_coord]
  exact over_int_sum E (ints A i)

lemma rd_comap (A : QMat ι κ) (s : (Box E ι).Fn) (x : κ → Path E) :
    rd x ((beam E A).comap s) = rd (act A x) s := by
  rw [←beam_apply (R := RA)]; rfl

end OAI.NumberTheory.BSD.RADCOM.Sand
