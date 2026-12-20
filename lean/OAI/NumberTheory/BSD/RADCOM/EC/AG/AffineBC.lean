module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.H.IsBC
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Base change of sections on affines -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

open Space Function

namespace IsBC

variable {A B M N P Q : Type*} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
  {φ : A →+* B} {f : M →ₛₗ[φ] N}

lemma retract (h : IsBC f) {g : P →ₛₗ[φ] Q}
    (i : P →ₗ[A] M) (r : M →ₗ[A] P)
    (j : Q →ₗ[B] N) (s : N →ₗ[B] Q)
    (ri : ∀ x, r (i x) = x) (sj : ∀ y, s (j y) = y)
    (hi : ∀ x, j (g x) = f (i x)) (hr : ∀ x, s (f x) = g (r x)) :
    IsBC g := by
  let := φ.toAlgebra
  let t := tensor A B P
  let u := h.lift (t.comp r)
  have e (x) : linearize g (t x) = g x := by simp [t]
  have l : (linearize g).comp u = s := by
    apply h.ext
    intro x
    simp only [u, LinearMap.comp_apply, lift_apply, e, hr]
  have k : (u.comp j).comp (linearize g) = LinearMap.id := by
    apply (tensor_isBC (A := A) (B := B) (M := P)).ext
    intro x
    rw [LinearMap.comp_apply, e, LinearMap.comp_apply, hi, lift_apply,
      LinearMap.comp_apply, ri, LinearMap.id_apply]
  apply iff_linearize.mpr
  exact ⟨LeftInverse.injective (g := u.comp j) (DFunLike.congr_fun k),
    fun x => ⟨u (j x), (DFunLike.congr_fun l (j x)).trans (sj x)⟩⟩

lemma surjective (h : IsBC f) (k : Surjective φ) : Surjective f := by
  intro y
  induction y using h.induction with
  | gen b x =>
    obtain ⟨a,rfl⟩ := k b
    exact ⟨a • x,map_smulₛₗ f a x⟩
  | add u v hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact ⟨_,map_add f x y⟩

lemma ringHom (φ : A →+* B) : IsBC φ.toSemilinearMap := by
  let := φ.toAlgebra
  apply of_equiv (TensorProduct.AlgebraTensorModule.rid A B B)
  intro x
  change x • (1 : B) = φ x
  rw [Algebra.smul_def, mul_one]
  rfl

variable {ι : Type*} {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module B (V i)]

def piMap (g : ∀ i, U i →ₛₗ[φ] V i) : (∀ i, U i) →ₛₗ[φ] ∀ i, V i where
  toFun x i := g i (x i)
  map_add' _ _ := funext fun i => map_add (g i) _ _
  map_smul' _ _ := funext fun i => map_smulₛₗ (g i) _ _

lemma pi [Finite ι] {g : ∀ i, U i →ₛₗ[φ] V i} (h : ∀ i, IsBC (g i)) : IsBC (piMap g) := by
  let := φ.toAlgebra
  let := Fintype.ofFinite ι
  classical
  apply of_equiv ((TensorProduct.piRight A B B U).trans (.piCongrRight fun i => (h i).equiv))
  intro x
  funext i
  rw [LinearEquiv.trans_apply, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  exact (equiv_tmul (h i) 1 (x i)).trans (one_smul _ _)

lemma of_eqv {g : P →ₛₗ[φ] Q} (h : IsBC g)
    (u : M ≃ₗ[A] P) (v : N ≃ₗ[B] Q) (k : ∀ x, v (f x) = g (u x)) : IsBC f :=
  h.square u.symm.toLinearMap v.symm.toLinearMap (fun x => by
    change v.symm (g x) = f (u.symm x)
    apply v.injective
    rw [k, v.apply_symm_apply, u.apply_symm_apply])
    u.symm.bijective v.symm.bijective

lemma of_pi [Finite ι] {g : ∀ i, U i →ₛₗ[φ] V i} (h : ∀ i, IsBC (g i))
    (u : M ≃ₗ[A] ∀ i, U i) (v : N ≃ₗ[B] ∀ i, V i)
    (k : ∀ x i, v (f x) i = g i (u x i)) : IsBC f :=
  (pi h).of_eqv u v (fun x => funext (k x))

end IsBC

variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} {m : Type} [Fintype m] [DecidableEq m]

namespace Bundle

def freeSectReg (X : Space A) (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).sects ≃ₗ[X.Reg] (m → X.Reg) where
  toFun s i := ⟨_,mem_free_free.mp s.property i ()⟩
  invFun v := ⟨Matrix.of fun i _ => (v i).val, mem_free_free.mpr fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freeSect (X : Space A) (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).sects ≃ₗ[A] (m → X.Reg) :=
  (freeSectReg X m).restrictScalars A

def ΓmapReg {n : Type} [Fintype n] [DecidableEq n]
    {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}
    (hf : f ∈ V.hom W) : V.sects →ₗ[X.Reg] W.sects := mulLeft hf (free X Unit)

lemma Γmap_left_inverse {n : Type} [Fintype n] [DecidableEq n]
    {V : Bundle X m} {W : Bundle X n} {f : Matrix m n X.Fn} {g : Matrix n m X.Fn}
    (hf : f ∈ W.hom V) (hg : g ∈ V.hom W) (e : f*g=1) (x) :
    Γmap hf (Γmap hg x) = x :=
  Subtype.ext (by rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc,e,Matrix.one_mul])

variable (V : Bundle X m)

lemma finite_sects_reg (a : X.IsAffine) : Module.Finite X.Reg V.sects := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have := Module.Finite.equiv (freeSectReg X (Fin n)).symm
  exact Module.Finite.of_surjective (ΓmapReg hf) (fun x => ⟨_,Γmap_left_inverse hf hg e x⟩)

lemma projective_sects_reg (a : X.IsAffine) : Module.Projective X.Reg V.sects := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have := Module.Projective.of_equiv (freeSectReg X (Fin n)).symm
  exact Module.Projective.of_split (ΓmapReg hg) (ΓmapReg hf)
    (LinearMap.ext (Γmap_left_inverse hf hg e))

lemma finite_sects_affine (a : X.IsAffine) [Module.Finite A X.Reg] :
    Module.Finite A V.sects :=
  let _ := V.finite_sects_reg a
  Module.Finite.trans X.Reg _

lemma projective_sects_affine (a : X.IsAffine) [Module.Projective A X.Reg] :
    Module.Projective A V.sects :=
  by
    obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
    have : Module.Projective A (Fin n → X.Reg) :=
      Module.Projective.of_equiv' DFinsupp.linearEquivFunOnFintype
    have := Module.Projective.of_equiv' (freeSect X (Fin n)).symm
    exact Module.Projective.of_split (Γmap hg) (Γmap hf)
      (LinearMap.ext (Γmap_left_inverse hf hg e))

def ΓpullReg (u : Y ⟶ X) :
    V.sects →ₛₗ[u.reg.toRingHom] (V.pull u).sects where
  toFun := V.Γpull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓpullReg (a : X.IsAffine) (u : Y ⟶ X) : IsBC (V.ΓpullReg u) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have freeBC : IsBC ((free X (Fin n)).ΓpullReg u) :=
    IsBC.of_pi (fun _ => IsBC.ringHom u.reg.toRingHom)
      (freeSectReg X (Fin n)) (freeSectReg Y (Fin n)) (fun _ _ => rfl)
  refine freeBC.retract (ΓmapReg hg) (ΓmapReg hf)
    (ΓmapReg (comap_mem u hg)) (ΓmapReg (comap_mem u hf))
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · exact Γmap_left_inverse (comap_mem u hf) (comap_mem u hg)
      (by rw [← Matrix.map_mul,e,Mat.map_one])
  · exact fun x => Subtype.ext (Matrix.map_mul (L := g) (M := x.val) (f := u.comap)).symm
  · exact fun x => Subtype.ext (Matrix.map_mul (L := f) (M := x.val) (f := u.comap)).symm

lemma Γpull_surjective (a : X.IsAffine) (u : Y ⟶ X) (h : Surjective u.reg) :
    Surjective (V.Γpull u) := (V.isBC_ΓpullReg a u).surjective h

def ΓevalReg {R} (x : X R) :
    V.sects →ₛₗ[(evalReg x).toRingHom] Matrix m Unit R where
  toFun := V.Γeval x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓevalReg (a : X.IsAffine) {R} (x : X R) : IsBC (V.ΓevalReg x) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  let u : Matrix (Fin n) Unit R ≃ₗ[R] (Fin n → R) :=
    { toFun := fun v i => v i ()
      invFun := fun v => Matrix.of fun i _ => v i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have freeBC : IsBC ((free X (Fin n)).ΓevalReg x) :=
    IsBC.of_pi (fun _ => IsBC.ringHom (evalReg x).toRingHom)
      (freeSectReg X (Fin n)) u (fun _ _ => rfl)
  let L {i j : Type} [Fintype j] (b : Matrix i j X.Fn) :
      Matrix j Unit R →ₗ[R] Matrix i Unit R := {
    toFun := (b.map (Fn.eval x) * ·)
    map_add' := Matrix.mul_add _
    map_smul' := fun _ _ => Matrix.mul_smul ..
  }
  refine freeBC.retract (ΓmapReg hg) (ΓmapReg hf) (L g) (L f)
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · intro y
    change f.map _ * (g.map _ * y) = y
    rw [← Matrix.mul_assoc, ← Matrix.map_mul,e,Mat.map_one,Matrix.one_mul]
  · exact fun s => (Matrix.map_mul (L := g) (M := s.val) (f := Fn.eval x)).symm
  · exact fun s => (Matrix.map_mul (L := f) (M := s.val) (f := Fn.eval x)).symm

end Bundle

namespace Space

def extendRegSL (X : Space A) (φ : A →+* B) :
    X.Reg →ₛₗ[φ] (X.base φ).Reg where
  toFun := X.extendReg φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma IsAffine.isBC_extendRegSL (a : X.IsAffine) (φ : A →+* B) :
    IsBC (X.extendRegSL φ) := by
  let := φ.toAlgebra
  apply IsBC.of_equiv
    (LinearEquiv.ofBijective (X.baseReg B).toLinearMap (a.baseReg_bijective B))
  intro x
  exact one_smul B (X.extendRegSL φ x)

end Space

namespace Bundle

variable (V : Bundle X m)

lemma isBC_Γbase (a : X.IsAffine) (φ : A →+* B) : IsBC (V.Γbase φ) := by
  obtain ⟨n,f,hf,g,hg,e⟩ := V.retract a
  have freeBC : IsBC ((free X (Fin n)).Γbase φ) :=
    IsBC.of_pi (fun _ => a.isBC_extendRegSL φ)
      (freeSect X (Fin n)) (freeSect (X.base φ) (Fin n)) (fun _ _ => rfl)
  refine freeBC.retract (Γmap hg) (Γmap hf)
    (Γmap (extend_mem φ hg)) (Γmap (extend_mem φ hf))
    (Γmap_left_inverse hf hg e) ?_ ?_ ?_
  · exact Γmap_left_inverse (extend_mem φ hf) (extend_mem φ hg)
      (by rw [← Matrix.map_mul,e,Mat.map_one])
  · exact fun x => Subtype.ext (Matrix.map_mul (L := g) (M := x.val) (f := X.extend φ)).symm
  · exact fun x => Subtype.ext (Matrix.map_mul (L := f) (M := x.val) (f := X.extend φ)).symm

end Bundle

namespace Space

lemma finite_pt_reg : Module.Finite A (pt A).Reg :=
  Module.Finite.of_surjective (Algebra.linearMap A (pt A).Reg) (pt_reg_bijective A).2

lemma projective_pt_reg : Module.Projective A (pt A).Reg :=
  Module.Projective.of_equiv'
    (LinearEquiv.ofBijective (Algebra.linearMap A (pt A).Reg) (pt_reg_bijective A))

end Space

namespace Bundle

lemma finite_pt (V : Bundle (pt A) m) : Module.Finite A V.sects :=
  let _ := finite_pt_reg (A := A)
  V.finite_sects_affine (.pt _)

lemma projective_pt (V : Bundle (pt A) m) : Module.Projective A V.sects :=
  let _ := projective_pt_reg (A := A)
  V.projective_sects_affine (.pt _)

end Bundle

namespace Line

variable (L : Line X)

lemma finite_sects_reg (a : X.IsAffine) : Module.Finite X.Reg L.sects :=
  let _ := L.bundle.finite_sects_reg a
  Module.Finite.equiv L.sectsEquivReg.symm

lemma projective_sects_reg (a : X.IsAffine) : Module.Projective X.Reg L.sects :=
  let _ := L.bundle.projective_sects_reg a
  Module.Projective.of_equiv' L.sectsEquivReg.symm

lemma finite_pt (L : Line (pt A)) : Module.Finite A L.sects :=
  let _ := L.bundle.finite_pt
  Module.Finite.equiv L.sectsEquiv.symm

lemma projective_pt (L : Line (pt A)) : Module.Projective A L.sects :=
  let _ := L.bundle.projective_pt
  Module.Projective.of_equiv' L.sectsEquiv.symm

lemma isBC_Γbase (a : X.IsAffine) (φ : A →+* B) : IsBC (L.Γbase φ) :=
  (L.bundle.isBC_Γbase a φ).of_eqv L.sectsEquiv (L.base φ).sectsEquiv (fun _ => rfl)

def ΓpullReg (u : Y ⟶ X) :
    L.sects →ₛₗ[u.reg.toRingHom] (L.pull u).sects where
  toFun := L.Γpull u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isBC_ΓpullReg (a : X.IsAffine) (u : Y ⟶ X) : IsBC (L.ΓpullReg u) :=
  (L.bundle.isBC_ΓpullReg a u).of_eqv L.sectsEquivReg (L.pull u).sectsEquivReg (fun _ => rfl)

lemma Γpull_surjective (a : X.IsAffine) (u : Y ⟶ X) (h : Surjective u.reg) :
    Surjective (L.Γpull u) := (L.isBC_ΓpullReg a u).surjective h

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
