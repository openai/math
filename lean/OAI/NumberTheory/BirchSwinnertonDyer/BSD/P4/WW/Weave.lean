module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

/-! # Weaving words: reorderings of coordinates from one word to another

`WW.Weave` includes the unitors, swap, associator, changes by equality,
and arbitrary reshapes of scalar parts. Gives a permutation-matrix
`Uniform`. (The latter also permits noninvertible matrices.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

open scoped _root_.Matrix Kronecker

variable {L M : Type}

/-- A coordinate reordering from one word to another, with the same atoms
and respecting per-letter actions. -/
@[ext] structure Weave (x y : WW L) where
  e : x.ι ≃ y.ι
  perm : x.atoms.Perm y.atoms
  act {R : Type} [CommRing R] (D : (a : Letter) → L → Matrix a.ι a.ι R) (i j : x.ι) :
    y.act D (e i) (e j) = x.act D i j

namespace Weave

variable {x y z x' y' : WW L}

/-- Corresponding permutation matrix. -/
def mat (w : Weave x y) : Matrix y.ι x.ι ℤ := (MIso.perm ℤ w.e.symm).val

lemma mat_apply (w : Weave x y) (i : y.ι) (j : x.ι) :
    w.mat i j = if i = w.e j then 1 else 0 := by
  rw [mat, MIso.val_perm, Matrix.submatrix_apply, Matrix.one_apply]
  simp only [id_eq, Equiv.symm_apply_eq]

lemma abs_mat_le (w : Weave x y) (i : y.ι) (j : x.ι) :
    |w.mat i j| ≤ 1 := by
  rw [mat_apply]
  split <;> simp

lemma mat_mul (w : Weave x y) {k : Type*} (M : Matrix x.ι k ℤ) :
    w.mat * M = M.submatrix w.e.symm id := MIso.val_perm_mul ..

lemma mul_mat (w : Weave x y) {k : Type*} (M : Matrix k y.ι ℤ) :
    M * w.mat = M.submatrix id w.e := by
  rw [mat, ← MIso.symm_perm, MIso.val_symm, MIso.mul_inv_perm]

lemma map_mat (w : Weave x y) (R : Type*) [Ring R] :
    w.mat.map (Int.castRingHom R) = (MIso.perm R w.e.symm).val := by
  rw [mat, ← MIso.val_map, MIso.map_perm]

theorem uniform (w : Weave x y) : Uniform x y w.mat where
  perm := w.perm
  act D := by
    rw [map_mat, MIso.val_perm_mul, ← MIso.symm_perm, MIso.val_symm, MIso.mul_inv_perm]
    ext i j
    simpa using (w.act D (w.e.symm i) j).symm

def refl (x : WW L) : Weave x x where
  e := .refl _
  perm := .refl _
  act _ _ _ := rfl

@[simp] lemma e_refl (x : WW L) : (refl x).e = .refl _ := rfl

@[simp] lemma mat_refl (x : WW L) : (refl x).mat = 1 := rfl

def symm (w : Weave x y) : Weave y x where
  e := w.e.symm
  perm := w.perm.symm
  act D i j := by simpa using (w.act D (w.e.symm i) (w.e.symm j)).symm

@[simp] lemma e_symm (w : Weave x y) : w.symm.e = w.e.symm := rfl

@[simp] lemma symm_symm (w : Weave x y) : w.symm.symm = w := rfl

lemma mat_symm (w : Weave x y) : w.symm.mat = w.matᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, mat_apply, e_symm, Equiv.eq_symm_apply, eq_comm (a := j)]

def trans (w : Weave x y) (w' : Weave y z) : Weave x z where
  e := w.e.trans w'.e
  perm := w.perm.trans w'.perm
  act D i j := (w'.act D _ _).trans (w.act D i j)

@[simp] lemma e_trans (w : Weave x y) (w' : Weave y z) :
    (w.trans w').e = w.e.trans w'.e := rfl

lemma mat_trans (w : Weave x y) (w' : Weave y z) :
    (w.trans w').mat = w'.mat * w.mat := by
  rw [mul_mat]
  ext i j
  rw [Matrix.submatrix_apply, mat_apply, mat_apply]
  rfl

@[simp] lemma trans_refl (w : Weave x y) : w.trans (refl _) = w := rfl

@[simp] lemma refl_trans (w : Weave x y) : (refl _).trans w = w := rfl

@[simp] lemma trans_symm (w : Weave x y) : w.trans w.symm = refl _ := by ext; simp

@[simp] lemma symm_trans_self (w : Weave x y) : w.symm.trans w = refl _ := by ext; simp

lemma symm_trans (w : Weave x y) (w' : Weave y z) :
    (w.trans w').symm = w'.symm.trans w.symm := rfl

lemma trans_assoc (w : Weave x y) (w' : Weave y z) (w'' : Weave z x') :
    (w.trans w').trans w'' = w.trans (w'.trans w'') := rfl

@[simp] lemma mat_mul_symm (w : Weave x y) : w.mat * w.symm.mat = 1 := by
  rw [← mat_trans, symm_trans_self, mat_refl]

@[simp] lemma symm_mul_mat (w : Weave x y) : w.symm.mat * w.mat = 1 := by
  rw [← mat_trans, trans_symm, mat_refl]

def ofEq (h : x = y) : Weave x y where
  e := Equiv.cast (congrArg (fun w => w.ι.Carrier) h)
  perm := by subst h; rfl
  act _ _ _ := by subst h; rfl

@[simp] lemma ofEq_rfl : ofEq rfl = refl x := rfl

lemma e_ofEq (h : x = y) :
    (ofEq h).e = Equiv.cast (congrArg (fun w => w.ι.Carrier) h) := rfl


def scalar (hx : x.length = 0) (hy : y.length = 0)
    (e : x.ι ≃ y.ι) : Weave x y where
  e := e
  perm := (Uniform.scalar hx hy 0).perm
  act _ _ _ := by
    simp only [act_of_length_eq_zero _ hx, act_of_length_eq_zero _ hy,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

def base (s t : Shape) (e : s ≃ t) :
    Weave (L := L) (.base s) (.base t) :=
  scalar rfl rfl e

def prod (w : Weave x y) (w' : Weave x' y') :
    Weave (x * x') (y * y') where
  e := Equiv.prodCongr w.e w'.e
  perm := w.perm.append w'.perm
  act D i j := congrArg₂ (· * ·) (w.act D i.1 j.1) (w'.act D i.2 j.2)

lemma e_prod (w : Weave x y) (w' : Weave x' y') :
    (w.prod w').e = Equiv.prodCongr w.e w'.e := rfl

lemma mat_prod (w : Weave x y) (w' : Weave x' y') :
    (w.prod w').mat = w.mat ⊗ₖ w'.mat := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  rw [mat_apply]
  change (if (i,i') = (w.e j, w'.e j') then 1 else 0) = w.mat i j * w'.mat i' j'
  simp only [Prod.mk.injEq, mat_apply]
  simp [← ite_and, and_comm]

def assoc (x y z : WW L) : Weave (x * y * z) (x * (y * z)) where
  e := Equiv.prodAssoc _ _ _
  perm := by simp [List.append_assoc]
  act D i j := (mul_assoc (x.act D i.1.1 j.1.1) (y.act D i.1.2 j.1.2)
    (z.act D i.2 j.2)).symm

def swap (x y : WW L) : Weave (x * y) (y * x) where
  e := Equiv.prodComm _ _
  perm := List.perm_append_comm
  act D i j := (mul_comm (x.act D i.1 j.1) (y.act D i.2 j.2)).symm

def rUnit (x : WW L) : Weave (x * 1) x where
  e := Equiv.prodPUnit _
  perm := by simp
  act D i j := by
    change x.act D i.1 j.1 = x.act D i.1 j.1 * (1 : Matrix Unit Unit _) i.2 j.2
    rw [Matrix.one_apply, _root_.ite_eq_left (by rfl), mul_one]

def lUnit (x : WW L) : Weave (1 * x) x := (swap _ _).trans (rUnit _)

lemma e_assoc (x y z : WW L) :
    (assoc x y z).e = Equiv.prodAssoc _ _ _ := rfl

lemma e_swap (x y : WW L) :
    (swap x y).e = Equiv.prodComm _ _ := rfl

lemma e_rUnit (x : WW L) :
    (rUnit x).e = Equiv.prodPUnit _ := rfl

lemma e_lUnit (x : WW L) :
    (lUnit x).e = Equiv.punitProd _ := rfl

def leftSwap (x y z : WW L) : Weave (x * (y * z)) (y * (x * z)) :=
  ((assoc x y z).symm.trans ((swap x y).prod (refl z))).trans (assoc y x z)

def rightSwap (x y z : WW L) : Weave (x * y * z) (x * z * y) :=
  ((assoc x y z).trans ((refl x).prod (swap y z))).trans (assoc x z y).symm

def interchange (x y z w : WW L) :
    Weave ((x * y) * (z * w)) ((x * z) * (y * w)) :=
  ((assoc _ _ _).trans ((refl _).prod (leftSwap _ _ _))).trans (assoc _ _ _).symm

def dual (w : Weave x y) : Weave x.dual y.dual where
  e := w.e
  perm := w.uniform.dual.perm
  act _ _ _ := by rw [act_dual, act_dual]; exact w.act ..

def map (w : Weave x y) (f : L → M) :
    Weave (x.map f) (y.map f) where
  e := w.e
  perm := (w.uniform.map f).perm
  act _ _ _ := by rw [act_map, act_map]; exact w.act ..

def erase (w : Weave x y) (p : Letter → L → Prop) :
    Weave (x.erase p) (y.erase p) where
  e := w.e
  perm := (w.uniform.erase p).perm
  act _ _ _ := by rw [act_erase, act_erase]; exact w.act ..

theorem length_eq (w : Weave x y) : x.length = y.length :=
  w.perm.length_eq

theorem all_iff (w : Weave x y) (p : Letter → L → Prop) :
    x.All p ↔ y.All p := w.uniform.all_iff p

def bare (w : Weave x y) : Weave x.bare y.bare := w.map _

variable {I J : Type}

def focus (w : Weave x y) (i : I) (c : ℝ) :
    Weave (x.focus i c) (y.focus i c) := w.map _

variable {x y : Wrd I}

def reaxis (w : Weave x y) (f : I → J) :
    Weave (x.reaxis f) (y.reaxis f) := w.map _

def bleach (w : Weave x y) (i : I) (c : ℝ) :
    Weave (x.bleach i c) (y.bleach i c) := w.erase _

end Weave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
