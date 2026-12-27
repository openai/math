module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.PhiExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap

/-!
# Crystalline Frobenius
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Hodge

variable {p : Nat.Primes}

namespace BDR

/-- Frobenius — use only on B_st. Extended arbitrarily linearly to B_dR. -/
@[no_expose] def phi : BDR p →ₗ[ℚ_[p]] BDR p :=
  (phi_exists p).choose

lemma phi_spec (p : Nat.Primes) : IsPhi p phi :=
  (phi_exists p).choose_spec

@[simp] lemma phi_one : phi (1 : BDR p) = 1 :=
  (phi_spec p).map_one

lemma phi_mul {x y : BDR p} (hx : x ∈ st p) (hy : y ∈ st p) :
    phi (x * y) = phi x * phi y :=
  (phi_spec p).map_mul hx hy

lemma phi_smul (g : Gp p) {x : BDR p} (hx : x ∈ st p) :
    phi (g • x) = g • phi x :=
  (phi_spec p).map_smul g hx

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ _ x) = algebraMap _ (BDR p) (AInf.phi x) :=
  (phi_spec p).map_ainf x

lemma phi_mem_acris {x : BDR p} (hx : x ∈ acris p) : phi x ∈ acris p :=
  (phi_spec p).mem_acris hx

lemma phi_mem_crisPlus {x : BDR p} (hx : x ∈ crisPlus p) : phi x ∈ crisPlus p :=
  (phi_spec p).mem_crisPlus hx

lemma phi_mem_cris {x : BDR p} (hx : x ∈ cris p) : phi x ∈ cris p :=
  (phi_spec p).mem_cris hx

lemma phi_mem_st {x : BDR p} (hx : x ∈ st p) : phi x ∈ st p :=
  (phi_spec p).mem_st hx

lemma phi_t (p : Nat.Primes) : phi (t p) = (p : BDR p) * t p :=
  (phi_spec p).map_t

lemma phi_lambda (p : Nat.Primes) : phi (lambda p) = (p : BDR p) * lambda p :=
  (phi_spec p).map_lambda

lemma phi_padic (x : ℚ_[p]) :
    phi (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  simpa only [phi_one, Algebra.smul_def, mul_one] using map_smul phi x (1 : BDR p)

lemma phi_padicInt (x : ℤ_[p]) :
    phi (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], phi_padic]

section Restrict

variable {R : Type*} [CommRing R] [Algebra R (BDR p)]
    (hR : ∀ x : R, phi (algebraMap _ (BDR p) x) = algebraMap _ _ x)
    (X : InRing (BDR p)) [Algebra R X.R] [IsScalarTower R X.R (BDR p)]
    (hm : ∀ x : X.R, algebraMap _ _ x ∈ st p)
    (hs : ∀ x : X.R, phi (algebraMap _ _ x) ∈ X.range)

@[no_expose] def phiRestrict : X.R →ₐ[R] X.R where
  __ := X.lift {
    toFun := fun x => phi (algebraMap _ _ x)
    map_zero' := by rw [map_zero, map_zero]
    map_one' := by rw [map_one, phi_one]
    map_add' _ _ := by rw [map_add, map_add]
    map_mul' x y := by rw [map_mul, phi_mul (hm x) (hm y)]
  } hs
  commutes' x := by
    apply X.inj
    refine Eq.trans (X.algebraMap_lift _ _ _) ?_
    change phi (algebraMap X.R _ (algebraMap _ _ x)) = _
    rw [← IsScalarTower.algebraMap_apply, hR]

lemma algebraMap_phiRestrict (x : X.R) :
    algebraMap _ (BDR p) (phiRestrict hR X hm hs x) =
      phi (algebraMap _ _ x) :=
  X.algebraMap_lift _ _ _

end Restrict
end BDR

namespace ACris

def phi : ACris p →ₐ[ℤ_[p]] ACris p :=
  BDR.phiRestrict BDR.phi_padicInt (acrisRing p)
    (fun x => BDR.acris_st p (mem p x))
    (fun x => by rw [acrisRing_range]; exact BDR.phi_mem_acris (mem p x))

lemma algebraMap_phi (x : ACris p) :
    algebraMap _ (BDR p) (phi x) = BDR.phi (algebraMap _ _ x) :=
  BDR.algebraMap_phiRestrict ..

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ _ x) = algebraMap _ (ACris p) (AInf.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BDR.phi_ainf]

end ACris

namespace BCrisPlus

def phi : BCrisPlus p →ₐ[ℚ_[p]] BCrisPlus p :=
  BDR.phiRestrict BDR.phi_padic (crisPlusRing p)
    (fun x => BDR.crisPlus_le_st p (mem p x))
    (fun x => by rw [crisPlusRing_range]; exact BDR.phi_mem_crisPlus (mem p x))

lemma algebraMap_phi (x : BCrisPlus p) :
    algebraMap _ (BDR p) (phi x) = BDR.phi (algebraMap _ _ x) :=
  BDR.algebraMap_phiRestrict ..

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ _ x) = algebraMap _ (BCrisPlus p) (AInf.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BDR.phi_ainf]

lemma phi_acris (x : ACris p) :
    phi (algebraMap _ _ x) = algebraMap _ (BCrisPlus p) (ACris.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ACris.algebraMap_phi]

end BCrisPlus

namespace BCris

def phi : BCris p →ₐ[ℚ_[p]] BCris p :=
  BDR.phiRestrict BDR.phi_padic (crisRing p)
    (fun x => BDR.cris_le_st p (mem p x))
    (fun x => by rw [crisRing_range]; exact BDR.phi_mem_cris (mem p x))

lemma algebraMap_phi (x : BCris p) :
    algebraMap _ (BDR p) (phi x) = BDR.phi (algebraMap _ _ x) :=
  BDR.algebraMap_phiRestrict ..

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ _ x) = algebraMap _ (BCris p) (AInf.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BDR.phi_ainf]

lemma phi_acris (x : ACris p) :
    phi (algebraMap _ _ x) = algebraMap _ (BCris p) (ACris.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ACris.algebraMap_phi]

lemma phi_crisPlus (x : BCrisPlus p) :
    phi (algebraMap _ _ x) = algebraMap _ (BCris p) (BCrisPlus.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BCrisPlus.algebraMap_phi]

end BCris

namespace BST

def phi : BST p →ₐ[ℚ_[p]] BST p :=
  BDR.phiRestrict BDR.phi_padic (stRing p)
    (mem p)
    (fun x => by rw [stRing_range]; exact BDR.phi_mem_st (mem p x))

lemma algebraMap_phi (x : BST p) :
    algebraMap _ (BDR p) (phi x) = BDR.phi (algebraMap _ _ x) :=
  BDR.algebraMap_phiRestrict ..

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ _ x) = algebraMap _ (BST p) (AInf.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BDR.phi_ainf]

lemma phi_acris (x : ACris p) :
    phi (algebraMap _ _ x) = algebraMap _ (BST p) (ACris.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ACris.algebraMap_phi]

lemma phi_crisPlus (x : BCrisPlus p) :
    phi (algebraMap _ _ x) = algebraMap _ (BST p) (BCrisPlus.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BCrisPlus.algebraMap_phi]

lemma phi_cris (x : BCris p) :
    phi (algebraMap _ _ x) = algebraMap _ (BST p) (BCris.phi x) := by
  apply inj
  rw [algebraMap_phi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    BCris.algebraMap_phi]

end BST

variable (p) in
/-- Frobenius on coefficients; like `BDR.phi`, meant for use inside B_st only. -/
def Periods.phi (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] :
    Periods p V →ₗ[ℚ_[p]] Periods p V where
  toFun x := ofLinearMap (BDR.phi.comp x.toLinearMap)
  map_add' _ _ := Periods.ext (fun _ => map_add BDR.phi _ _)
  map_smul' _ _ := Periods.ext (fun _ => map_smul BDR.phi _ _)

lemma Periods.phi_apply {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (x : Periods p V) (l) : phi p V x l = BDR.phi (x l) :=
  rfl

variable (K : Base p) (V : CRep ℚ_[p] (GalAbs K))

lemma Periods.gal_phi (g : GalAbs K) (x : Periods p V)
    (hx : ∀ l, x l ∈ BDR.st p) :
    gal K V g (phi p V x) = phi p V (gal K V g x) :=
  Periods.ext (fun _ => (BDR.phi_smul _ (hx _)).symm)

lemma Periods.phi_mem_ST {x : Periods p V} (hx : x ∈ ST.space K V) :
    phi p V x ∈ ST.space K V :=
  ⟨fun g => by rw [gal_phi K V _ _ hx.2, hx.1],
    fun l => BDR.phi_mem_st (hx.2 l)⟩

lemma Periods.phi_mem_Cris {x : Periods p V} (hx : x ∈ Cris.space K V) :
    phi p V x ∈ Cris.space K V :=
  ⟨(phi_mem_ST K V (Cris_le_ST K V hx)).1, fun l => BDR.phi_mem_cris (hx.2 l)⟩

namespace ST

/-- Frobenius. -/
def phi : ST K V →ₗ[ℚ_[p]] ST K V where
  toFun x := ⟨Periods.phi p V x.val, Periods.phi_mem_ST K V x.property⟩
  map_add' _ _ := D.ext (map_add _ _ _)
  map_smul' _ _ := D.ext (map_smul _ _ _)

lemma val_phi (x : ST K V) :
    (phi K V x).val = Periods.phi p V x.val :=
  rfl

variable {V} in
lemma phi_map {W : CRep ℚ_[p] (GalAbs K)} (f : V ⟶ W) (x : ST K V) :
    phi K W (map K f x) = map K f (phi K V x) :=
  rfl

end ST

namespace Cris

/-- Frobenius. -/
def phi : Cris K V →ₗ[ℚ_[p]] Cris K V where
  toFun x := ⟨Periods.phi p V x.val, Periods.phi_mem_Cris K V x.property⟩
  map_add' _ _ := D.ext (map_add _ _ _)
  map_smul' _ _ := D.ext (map_smul _ _ _)

lemma val_phi (x : Cris K V) :
    (phi K V x).val = Periods.phi p V x.val :=
  rfl

variable {V} in
lemma phi_map {W : CRep ℚ_[p] (GalAbs K)} (f : V ⟶ W) (x : Cris K V) :
    phi K W (map K f x) = map K f (phi K V x) :=
  rfl

end Cris

lemma Cris.toST_phi (x : Cris K V) :
    toST K V (phi K V x) = ST.phi K V (toST K V x) :=
  rfl

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
