module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-! # Equivariant stamp products and powers up to isomorphism -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EStamp

open QC

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

def one (G : GD X) : EStamp G where
  L := .one _
  e := 𝟙 _

@[simp] lemma one_L : (one G).L = .one _ := rfl

@[simp] lemma one_stamp : (one G).stamp = .one _ := rfl

@[simp] lemma one_ideal : (one G).ideal = ⊤ := QIdeal.Stamp.ideal_one

@[simp] lemma pull_one {f : Y ⟶ X} (m : H.Map G f) : (one G).pull m = one H := rfl

def powMap (s : EStamp G) : (n : ℕ) → ((s.L.pow n).sheaf ⟶ EQC.unit G)
  | 0 => 𝟙 _
  | 1 => s.e
  | n+2 => EQC.tensorHom (powMap s (n+1)) s.e ≫ (EQC.tensorLid _).hom

/-- Powers as for ELine (at power one we use the stamp itself,
unlike the non-equivariant `QIdeal.Stamp.pow`). -/
def pow (s : EStamp G) (n : ℕ) : EStamp G := ⟨_, powMap s n⟩

variable (s t u : EStamp G)

@[simp] lemma pow_L (n : ℕ) : (s.pow n).L = s.L.pow n := rfl
@[simp] lemma pow_zero : s.pow 0 = one G := rfl
@[simp] lemma pow_one : s.pow 1 = s := rfl
lemma pow_succ_succ (n : ℕ) : s.pow (n+2) = (s.pow (n+1)).mul s := rfl

@[simp] lemma pull_pow {f : Y ⟶ X} (m : H.Map G f) (n : ℕ) :
    (s.pow n).pull m = (s.pull m).pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n
    · rfl
    · rw [pow_succ_succ, pow_succ_succ, pull_mul, ih]

variable {s t} in
lemma Same.cls (h : s.Same t) : s.L.cls = t.L.cls := ELine.cls_eq h.choose

variable {s t} in
lemma Same.mul {s' t' : EStamp G} (h : s.Same s') (g : t.Same t') :
    (s.mul t).Same (s'.mul t') := by
  obtain ⟨i, e⟩ := h
  obtain ⟨j, d⟩ := g
  refine ⟨EQC.tensorIso i j, EQC.hom_ext (tensor_hom_ext fun A x a b => ?_)⟩
  exact congrArg₂ (· * · : A → A → A)
    (congrArg (fun v => (EQC.Hom.hom v).app x a) e)
    (congrArg (fun v => (EQC.Hom.hom v).app x b) d)

lemma mul_comm : (s.mul t).Same (t.mul s) :=
  ⟨EQC.tensorComm _ _, EQC.hom_ext (tensor_hom_ext fun A x a b =>
    _root_.mul_comm (t.e.hom.app x b : A) (s.e.hom.app x a))⟩

lemma one_mul : ((one G).mul s).Same s :=
  ⟨EQC.tensorLid _, EQC.hom_ext (tensor_hom_ext fun _ x a b =>
    s.e.hom.app_smul x a b)⟩

lemma mul_one : (s.mul (one G)).Same s := (mul_comm ..).trans s.one_mul

lemma mul_assoc : ((s.mul t).mul u).Same (s.mul (t.mul u)) := by
  refine ⟨EQC.tensorAssoc _ _ _, EQC.hom_ext (tensor_hom_ext fun A x a b => ?_)⟩
  induction a using tensor_induction with
  | zero => erw [TensorProduct.zero_tmul, Hom.app_zero]
  | add _ _ h g => erw [TensorProduct.add_tmul, Hom.app_add, Hom.app_add, h, g]
  | tmul m n =>
    exact (_root_.mul_assoc (s.e.hom.app x m : A) (t.e.hom.app x n) (u.e.hom.app x b)).symm

lemma pow_succ (n : ℕ) : (s.pow (n+1)).Same ((s.pow n).mul s) := by
  cases n
  · exact s.one_mul.symm
  · exact .refl _

@[simp] lemma pow_ideal (n : ℕ) : (s.pow n).ideal = s.ideal ^ n := by
  induction n with
  | zero => rw [pow_zero, one_ideal, _root_.pow_zero]; rfl
  | succ n ih => rw [(s.pow_succ n).ideal, mul_ideal, ih, _root_.pow_succ]

variable {s t} in
lemma Same.pow (h : s.Same t) (n : ℕ) : (s.pow n).Same (t.pow n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (s.pow_succ n).trans ((ih.mul h).trans (t.pow_succ n).symm)

lemma pow_add (a b : ℕ) : (s.pow (a+b)).Same ((s.pow a).mul (s.pow b)) := by
  induction b with
  | zero => exact (mul_one _).symm
  | succ b ih =>
    exact (s.pow_succ (a+b)).trans <| (ih.mul (.refl s)).trans <|
      (mul_assoc ..).trans (.mul (.refl _) (s.pow_succ b).symm)

lemma pow_mul (a b : ℕ) : (s.pow (a*b)).Same ((s.pow a).pow b) := by
  induction b with
  | zero => exact .refl _
  | succ b ih =>
    rw [Nat.mul_succ]
    exact (pow_add ..).trans <| (ih.mul (.refl _)).trans (pow_succ ..).symm

lemma mul_left_comm : (s.mul (t.mul u)).Same (t.mul (s.mul u)) :=
  (s.mul_assoc t u).symm.trans <| ((s.mul_comm t).mul (.refl u)).trans (mul_assoc ..)

lemma mul_mul_mul_comm (v : EStamp G) :
    ((s.mul t).mul (u.mul v)).Same ((s.mul u).mul (t.mul v)) :=
  (mul_assoc ..).trans <| (Same.mul (.refl s) (t.mul_left_comm u v)).trans (mul_assoc ..).symm

lemma mul_pow (a : ℕ) : ((s.mul t).pow a).Same ((s.pow a).mul (t.pow a)) := by
  induction a with
  | zero => exact (mul_one _).symm
  | succ a ih =>
    exact (pow_succ ..).trans <| (ih.mul (.refl _)).trans <|
      (mul_mul_mul_comm ..).trans (.mul (s.pow_succ a).symm (t.pow_succ a).symm)

end OAI.NumberTheory.Langlands.AG.EStamp
