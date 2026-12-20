module
public import OAI.NumberTheory.HeckeWeil.G.Frame
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Wires on a single register

A wire here is a matrix with coefficients in the rational group algebra
of the endogates. Multiplication has diagrammatic second factor on the
left (target row).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil.G

variable {F : Frame} {A B : F} {ι κ τ υ : Type}

namespace Wire

@[ext]
structure Endo (A : F) where
  val : A ⟶ᵍ A

instance : Group (Endo A) where
  one := ⟨F.id A⟩
  mul x y := ⟨y.val ≫ᵍ x.val⟩
  inv x := ⟨x.val⁻¹ᵍ⟩
  mul_one x := Endo.ext (F.id_seq x.val)
  one_mul x := Endo.ext (F.seq_id x.val)
  mul_assoc x y z := Endo.ext (F.seq_seq z.val y.val x.val).symm
  inv_mul_cancel x := Endo.ext (F.seq_inv x.val)

abbrev Entry (A : F) := MonoidAlgebra ℚ (Endo A)

def bead (g : A ⟶ᵍ A) : Entry A := MonoidAlgebra.of _ _ ⟨g⟩

@[simp] lemma bead_id (A : F) : bead (F.id A) = 1 :=
  map_one (MonoidAlgebra.of ℚ (Endo A))

lemma bead_seq (g h : A ⟶ᵍ A) : bead (g ≫ᵍ h) = bead h * bead g :=
  map_mul (MonoidAlgebra.of ℚ (Endo A)) ⟨h⟩ ⟨g⟩

@[elab_as_elim]
lemma induction {p : Entry A → Prop} (x : Entry A)
    (gate : ∀ g, p (bead g))
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (q : ℚ) x, p x → p (q • x)) : p x :=
  MonoidAlgebra.induction_on x (fun g => gate g.val) add smul

section
variable {R : Type*} [Semiring R] [Algebra ℚ R]
  (f : (A ⟶ᵍ A) → R) (one : f (F.id A) = 1)
  (seq : ∀ g h, f (g ≫ᵍ h) = f h * f g)
include one seq

def lift : Entry A →ₐ[ℚ] R :=
  MonoidAlgebra.lift ℚ R _ { toFun g := f g.val, map_one' := one, map_mul' _ _ := seq _ _ }

@[simp] lemma lift_bead (g : A ⟶ᵍ A) : lift f one seq (bead g) = f g :=
  MonoidAlgebra.lift_of _ _

end
end Wire

abbrev Wire (A : F) (ι κ : Type) := Matrix κ ι (Wire.Entry A)

namespace Wire

def rat (A : F) (x : Matrix κ ι ℚ) : Wire A ι κ :=
  x.map (algebraMap ℚ (Entry A))

@[simp] lemma rat_apply (x : Matrix κ ι ℚ) (j i) :
    rat A x j i = algebraMap ℚ _ (x j i) := rfl

open scoped Classical in
/-- Column-finite wiring of gates with a target slot chosen per input slot. -/
def line (e : ι → κ) (g : ι → (A ⟶ᵍ A)) : Wire A ι κ :=
  Matrix.of fun j i => if j = e i then bead (g i) else 0

def beads (g : ι → (A ⟶ᵍ A)) : Wire A ι ι := line id g

def fwd (A : F) (e : ι → κ) : Wire A ι κ := line e fun _ => F.id A

def back (A : F) (e : ι → κ) : Wire A κ ι := (fwd A e).transpose

lemma line_apply [d : DecidableEq κ] (e : ι → κ) (g : ι → (A ⟶ᵍ A)) (j i) :
    line e g j i = if j = e i then bead (g i) else 0 := by
  cases Subsingleton.elim d (Classical.typeDecidableEq κ)
  rfl

lemma beads_apply [DecidableEq ι] (g : ι → (A ⟶ᵍ A)) (i j) :
    beads g i j = if i = j then bead (g j) else 0 := line_apply id g i j

lemma fwd_apply [DecidableEq κ] (e : ι → κ) (j i) :
    fwd A e j i = if j = e i then 1 else 0 := by rw [fwd, line_apply, bead_id]

lemma back_apply [DecidableEq κ] (e : ι → κ) (i j) :
    back A e i j = if j = e i then 1 else 0 := fwd_apply e j i

lemma fwd_id [DecidableEq ι] : fwd A (id : ι → ι) = 1 := by
  ext i j : 1
  rw [fwd_apply, Matrix.one_apply, id_eq]

@[simp] lemma mul_line [Fintype κ] (x : Wire A κ τ) (e : ι → κ) (g : ι → (A ⟶ᵍ A)) (k i) :
    (x * line e g) k i = x k (e i) * bead (g i) := by
  classical
  simp [Matrix.mul_apply, line_apply, mul_ite]

@[simp] lemma mul_fwd [Fintype κ] (x : Wire A κ τ) (e : ι → κ) (k i) :
    (x * fwd A e) k i = x k (e i) := by simp [fwd]

@[simp] lemma back_mul [Fintype κ] (e : ι → κ) (x : Wire A τ κ) (i k) :
    (back A e * x) i k = x (e i) k := by
  classical
  simp [Matrix.mul_apply, back_apply, ite_mul]

lemma line_mul [Fintype ι] (e : ι → κ) (h : Function.Injective e)
    (g : ι → (A ⟶ᵍ A)) (x : Wire A τ ι) (i k) :
    (line e g * x) (e i) k = bead (g i) * x i k := by
  classical
  simp [Matrix.mul_apply, line_apply, ite_mul, h.eq_iff]

lemma beads_mul [Fintype ι] (g : ι → (A ⟶ᵍ A)) (x : Wire A κ ι) (i j) :
    (beads g * x) i j = bead (g i) * x i j :=
  line_mul id Function.injective_id g x i j

lemma line_comp [Fintype κ] (e : ι → κ) (g : ι → (A ⟶ᵍ A))
    (f : κ → τ) (h : κ → (A ⟶ᵍ A)) :
    line f h * line e g = line (fun i => f (e i)) (fun i => g i ≫ᵍ h (e i)) := by
  classical
  ext k i : 1
  rw [mul_line, line_apply, line_apply, bead_seq, ite_mul, zero_mul]

lemma fwd_comp [Fintype κ] (e : ι → κ) (f : κ → τ) :
    fwd A f * fwd A e = fwd A (fun i => f (e i)) := by
  classical
  ext k i : 1
  rw [mul_fwd, fwd_apply, fwd_apply]

lemma back_comp [Fintype κ] (e : ι → κ) (f : κ → τ) :
    back A e * back A f = back A (fun i => f (e i)) := by
  classical
  ext i k : 1
  rw [back_mul, back_apply, back_apply]

lemma line_eq [Fintype ι] (e : ι → κ) (g : ι → (A ⟶ᵍ A)) :
    line e g = fwd A e * beads g := by
  simp [fwd, beads, line_comp]

lemma back_fwd [DecidableEq ι] [Fintype κ] (e : ι → κ) (h : Function.Injective e) :
    back A e * fwd A e = 1 := by
  classical
  ext i j : 1
  simp only [back_mul, fwd_apply, h.eq_iff, Matrix.one_apply]

@[simp] lemma map_rat (x : Matrix κ ι ℚ) (f : Entry A →ₐ[ℚ] Entry B) :
    (rat A x).map f = rat B x := by
  ext j i : 1
  simp only [Matrix.map_apply, rat_apply, f.commutes]

lemma map_beads (g : ι → (A ⟶ᵍ A)) (h : ι → (B ⟶ᵍ B))
    (f : Entry A →ₐ[ℚ] Entry B) (e : ∀ i, f (bead (g i)) = bead (h i)) :
    (beads g).map f = beads h := by
  classical
  ext i j : 1
  simp only [Matrix.map_apply, beads_apply, apply_ite f, map_zero, e]

/-! ### Three-step factorization -/

lemma single_bead (g : Endo A) (q : ℚ) :
    MonoidAlgebra.single g q = algebraMap ℚ _ q * bead g.val := by
  simp [bead]

lemma expand_coeff (x : Entry A) (s : Finset (Endo A)) (h : x.coeff.support ⊆ s)
    [Fintype τ] (e : τ ≃ s) :
    x = ∑ t, algebraMap ℚ _ (x.coeff (e t).val) * bead (e t).val.val := by
  conv => lhs; rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum_of_support_subset _ h _ (by simp), ← Finset.sum_attach]
  change ∑ g : s, _ = _
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun _ _ => single_bead ..

theorem factor [Nonempty ι] [Fintype ι] [Fintype κ] (x : Wire A ι κ) :
    ∃ (τ : Type) (_ : Fintype τ) (_ : Nonempty τ)
      (l : Matrix κ τ ℚ) (g : τ → (A ⟶ᵍ A)) (r : Matrix τ ι ℚ),
      x = rat A l * (beads g * rat A r) := by
  classical
  let s := insert 1 (Finset.univ.biUnion
    (fun p : κ × ι => (x p.1 p.2).coeff.support))
  let K := Fin (Fintype.card s)
  let e : K ≃ s := (Fintype.equivFin s).symm
  have : Nonempty K := ⟨e.symm ⟨1, Finset.mem_insert_self ..⟩⟩
  refine ⟨K × ι, inferInstance, inferInstance,
    Matrix.of (fun j k => (x j k.2).coeff (e k.1).val),
    fun k => (e k.1).val.val, Matrix.of (fun k i => if k.2 = i then 1 else 0), ?_⟩
  ext j i : 1
  have h : (x j i).coeff.support ⊆ s := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_univ _, ha⟩)
  apply (expand_coeff _ s h e).trans
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [beads_mul, mul_ite]

/-! ### Tensoring entries and wires -/

variable {C : F} (z : A ▣ B ⟶ᵍ C)

def parallel (g : A ⟶ᵍ A) (h : B ⟶ᵍ B) : C ⟶ᵍ C :=
  z⁻¹ᵍ ≫ᵍ g ⊠ᵍ h ≫ᵍ z

@[simp] lemma parallel_id : parallel z (F.id A) (F.id B) = F.id C := by simp [parallel]

lemma parallel_seq (g g' : A ⟶ᵍ A) (h h' : B ⟶ᵍ B) :
    parallel z g h ≫ᵍ parallel z g' h' =
      parallel z (g ≫ᵍ g') (h ≫ᵍ h') := by
  simp only [parallel, Frame.par_seq, Frame.seq_seq]
  rw [← F.seq_seq z, F.seq_inv, F.id_seq]

def left : Entry A →ₐ[ℚ] Entry C :=
  lift (fun g => bead (parallel z g (F.id B))) (by simp)
    (fun _ _ => by rw [← bead_seq, parallel_seq, F.id_seq])

def right : Entry B →ₐ[ℚ] Entry C :=
  lift (fun h => bead (parallel z (F.id A) h)) (by simp)
    (fun _ _ => by rw [← bead_seq, parallel_seq, F.id_seq])

@[simp] lemma left_bead (g : A ⟶ᵍ A) :
    left z (bead g) = bead (parallel z g (F.id B)) := by simp [left]

@[simp] lemma right_bead (h : B ⟶ᵍ B) :
    right z (bead h) = bead (parallel z (F.id A) h) := by simp [right]

lemma commute (x : Entry A) (y : Entry B) : Commute (left z x) (right z y) := by
  induction x using Wire.induction with
  | add _ _ h k => rw [map_add]; exact h.add_left k
  | smul q _ h => rw [map_smul]; exact h.smul_left q
  | gate g =>
    induction y using Wire.induction with
    | add _ _ h k => rw [map_add]; exact h.add_right k
    | smul q _ h => rw [map_smul]; exact h.smul_right q
    | gate h =>
      rw [left_bead, right_bead]
      unfold Commute SemiconjBy
      simp [← bead_seq, parallel_seq]

def pair : Entry A →ₗ[ℚ] Entry B →ₗ[ℚ] Entry C :=
  LinearMap.mk₂ ℚ (fun x y => left z x * right z y)
    (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp)

lemma pair_eq (x y) : pair z x y = left z x * right z y := rfl

@[simp] lemma pair_one (x) : pair z x 1 = left z x := by simp [pair_eq]

@[simp] lemma one_pair (y) : pair z 1 y = right z y := by simp [pair_eq]

@[simp] lemma pair_bead (g : A ⟶ᵍ A) (h : B ⟶ᵍ B) :
    pair z (bead g) (bead h) = bead (parallel z g h) := by
  simp [pair_eq, ← bead_seq, parallel_seq]

lemma pair_mul (x x' y y') :
    pair z (x * x') (y * y') = pair z x y * pair z x' y' := by
  simp only [pair_eq, map_mul, mul_assoc]
  rw [(commute z x' y).left_comm]

def tensor (x : Wire A ι τ) (y : Wire B κ υ) : Wire C (ι × κ) (τ × υ) :=
  Matrix.of fun p q => pair z (x p.1 q.1) (y p.2 q.2)

lemma tensor_apply (x : Wire A ι τ) (y : Wire B κ υ) (p q) :
    tensor z x y p q = pair z (x p.1 q.1) (y p.2 q.2) := rfl

lemma tensor_mul {ι' κ' : Type} [Fintype ι] [Fintype κ]
    (x : Wire A ι τ) (x' : Wire A ι' ι) (y : Wire B κ υ) (y' : Wire B κ' κ) :
    tensor z (x * x') (y * y') = tensor z x y * tensor z x' y' := by
  ext p q : 1
  simp only [Matrix.mul_apply, tensor_apply, Fintype.sum_prod_type]
  rw [map_sum (pair z), LinearMap.sum_apply]
  simp only [map_sum, pair_mul]

lemma tensor_id [DecidableEq ι] [DecidableEq κ] :
    tensor z (1 : Wire A ι ι) (1 : Wire B κ κ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [tensor_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = k <;> by_cases h' : j = l <;> simp [h, h']

lemma tensor_line (e : ι → τ) (g : ι → (A ⟶ᵍ A))
    (f : κ → υ) (h : κ → (B ⟶ᵍ B)) :
    tensor z (line e g) (line f h) =
      line (fun p => (e p.1, f p.2)) (fun p => parallel z (g p.1) (h p.2)) := by
  classical
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [tensor_apply, line_apply, Prod.mk.injEq]
  by_cases h₁ : i = e k <;> by_cases h₂ : j = f l <;> simp [h₁, h₂]

end Wire
end OAI.NumberTheory.BSD.RADCOM.C02
