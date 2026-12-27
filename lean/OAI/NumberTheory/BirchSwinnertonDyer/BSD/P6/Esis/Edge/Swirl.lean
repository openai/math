module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus

/-!
# The signed permutation and translation group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open Matrix

/-- The affine group using signed permutations and marked translations. -/
@[ext] structure Swirl (D t : ℕ) where
  rot : Signed t
  shift : Fin t → Row (ZMod D)

variable {D t : ℕ}

namespace Swirl

instance [NeZero D] : Fintype (Swirl D t) := Fintype.ofInjective
  (fun g => (g.rot,g.shift))
  (fun _ _ h => Swirl.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

instance : One (Swirl D t) where
  one := ⟨1,0⟩

instance : Mul (Swirl D t) where
  mul g h := ⟨g.rot * h.rot, g.rot.on h.shift + g.shift⟩

instance : Inv (Swirl D t) where
  inv g := ⟨g.rot⁻¹,-(g.rot⁻¹.on g.shift)⟩

variable (g h : Swirl D t)

@[simp] lemma rot_one : (1 : Swirl D t).rot = 1 := rfl
@[simp] lemma shift_one : (1 : Swirl D t).shift = 0 := rfl
@[simp] lemma rot_mul : (g*h).rot = g.rot * h.rot := rfl
@[simp] lemma shift_mul : (g*h).shift = g.rot.on h.shift + g.shift := rfl
@[simp] lemma rot_inv : g⁻¹.rot = g.rot⁻¹ := rfl
@[simp] lemma shift_inv : g⁻¹.shift = -(g.rot⁻¹.on g.shift) := rfl

instance : Group (Swirl D t) where
  one_mul g := Swirl.ext (by simp) (by simp)
  mul_one g := Swirl.ext (by simp) (by simp)
  mul_assoc g h k := Swirl.ext (by simp [mul_assoc]) (by simp [Signed.on_mul, add_assoc])
  inv_mul_cancel _ := Swirl.ext (by simp) (by simp)

def sign : Swirl D t →* ℤˣ where
  toFun s := Signed.sign s.rot
  map_one' := by simp
  map_mul' _ _ := by simp

variable [NeZero D]

/-- Torus action in a marking. -/
def apply (M : Label D) (x : Fin t → Tor) : Fin t → Tor :=
  g.rot.on x + fun j => spot M (g.shift j)

lemma at_apply (M : Label D) (x : Fin t → Tor) (i) :
    g.apply M x i = (g.rot.sgn i : ℤ) • x (g.rot.perm i) + spot M (g.shift i) := rfl

@[simp] lemma apply_one (M : Label D) (x : Fin t → Tor) :
    (1 : Swirl D t).apply M x = x := by funext i; simp [at_apply]

lemma apply_mul (M : Label D) (x : Fin t → Tor) :
    (g*h).apply M x = g.apply M (h.apply M x) := by
  unfold apply
  rw [rot_mul,Signed.on_mul,map_add,add_assoc]
  congr 1
  funext i; rw [Pi.add_apply,shift_mul,Pi.add_apply,Signed.on_apply,Signed.on_apply,map_add,map_zsmul]

lemma apply_conj (M : Label D) (x : Fin t → Tor) :
    g.apply M x = x →
    (h * g * h⁻¹).apply M (h.apply M x) = h.apply M x := by
  intro k; rw [← apply_mul, mul_assoc, inv_mul_cancel, mul_one, apply_mul, k]

end Swirl

namespace Signed

/-- Embed rotations into the affine group. -/
def embed (D) : Signed t →* Swirl D t where
  toFun s := ⟨s,0⟩
  map_one' := rfl
  map_mul' _ _ := Swirl.ext rfl (by simp)


@[simp] lemma rot_embed (s : Signed t) : (embed D s).rot = s := rfl
@[simp] lemma shift_embed (s : Signed t) : (embed D s).shift = 0 := rfl
@[simp] lemma sign_embed (s : Signed t) : Swirl.sign (embed D s) = sign s := rfl

lemma emb_apply [NeZero D] (s : Signed t) (M : Label D) (x : Fiber t) :
    (embed D s).apply M (positions x) = positions (s.turn x) := by
  funext i
  simp only [Swirl.at_apply,positions_apply,row_turn,rot_embed,shift_embed,Pi.zero_apply,
    map_zero,map_zsmul,add_zero]


variable (s : Signed t)

/-- Signed permutation matrix. -/
def mat : Matrix (Fin t) (Fin t) ℤ :=
  of fun i j => (s.sgn i : ℤ) * (1 : Matrix (Fin t) (Fin t) ℤ).submatrix s.perm id i j

lemma mat_apply (i j) : s.mat i j = if s.perm i = j then (s.sgn i : ℤ) else 0 := by
  simp [mat, Matrix.one_apply]

lemma on_mat {A : Type*} [AddCommGroup A] (x : Fin t → A) (i) :
    s.on x i = ∑ j, s.mat i j • x j := by
  simp [mat_apply,ite_smul,on_apply]

lemma mat_det : s.mat.det = sign s := by
  unfold mat
  rw [Matrix.det_mul_column (fun i => (s.sgn i : ℤ)), det_permute, sign_apply]
  simp [mul_comm]

end Signed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
