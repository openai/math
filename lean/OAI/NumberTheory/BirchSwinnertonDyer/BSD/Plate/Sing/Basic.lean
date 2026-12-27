module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing


/-- Cubical singular cohomology. -/
abbrev Betti (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :=
  (Co X M).H

theorem Betti_GE (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    (Betti X M).GE 0 :=
  (Co_GE X M).H

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev bPull (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (Betti Y M).Hom (Betti X M) :=
  (pull hf M).H

abbrev bRes (v : Set X) (M : Type) [AddCommGroup M] :
    (Betti X M).Hom (Betti v M) :=
  bPull continuous_subtype_val M

abbrev bCoeff (X : Type) [TopologicalSpace X] (u : M →+ N) :
    (Betti X M).Hom (Betti X N) :=
  (coeff X u).H

abbrev bCupWith (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) :
    DG.Pair (Betti X M) (Betti X N) (Betti X L) :=
  (cupWith X p).H

def bCnst (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    M →+ Betti X M where
  toFun m := (Co X M).cl (cnst X M m) (cycle_cnst ..)
  map_zero' := by simp
  map_add' a b := by rw [← DG.cl_add]; exact DG.cl_congr (map_add ..)

theorem cl_cnst (X : Type) [TopologicalSpace X] (m : M) :
    (Co X M).cl (cnst X M m) (cycle_cnst ..) = bCnst X M m := rfl

/-! Functoriality, products, constants. -/

@[simp] theorem bPull_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    bPull continuous_id M = (Betti X M).id := by simp [bPull,pull_id]

theorem bPull_bPull (hf : Continuous f) (hg : Continuous g) (a : Betti Z M) :
    bPull hf M (bPull hg M a) = bPull (hg.comp hf) M a := by
  induction a using DG.H_induction
  simp [pull_pull]

theorem bPull_comp (hg : Continuous g) (hf : Continuous f) (M : Type) [AddCommGroup M] :
    bPull (hg.comp hf) M = (bPull hf M).comp (bPull hg M) := by simp [bPull,pull_comp hg hf]

theorem bPull_congr {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (M : Type) [AddCommGroup M] (e : ∀ x, f x = f' x) :
    bPull hf M = bPull hf' M := by cases funext e; rfl

theorem bPull_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (bPull hf M).Linear R :=
  (pull_linear hf M R).H

@[simp] theorem bCoeff_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    bCoeff X (.id M) = (Betti X M).id := by simp [bCoeff,coeff_id]

theorem bCoeff_bCoeff (u : N →+ L) (v : M →+ N) (a : Betti X M) :
    bCoeff X u (bCoeff X v a) = bCoeff X (u.comp v) a := by
  induction a using DG.H_induction
  simp [coeff_coeff]

@[simp] theorem bCoeff_zero (X : Type) [TopologicalSpace X] :
    bCoeff X (0 : M →+ N) = 0 := by simp [bCoeff,coeff_zero]

theorem bCoeff_add (X : Type) [TopologicalSpace X] (u v : M →+ N) :
    bCoeff X (u+v) = bCoeff X u + bCoeff X v := by simp [bCoeff,coeff_add]

theorem bCoeff_scale [Module R M] (r : R) (a : Betti X M) :
    bCoeff X (AddMonoidHom.smul r) a = r • a := by
  induction a using DG.H_induction
  rw [DG.Hom.H_cl, ← DG.cl_smul]
  exact DG.cl_congr (coeff_scale ..)

theorem bCoeff_semilinear [Module R M] [Module R' N] (X : Type) [TopologicalSpace X]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (bCoeff X u).Semilinear σ :=
  (coeff_semilinear X u σ h).H

theorem bCoeff_linear (X : Type) [TopologicalSpace X] (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (bCoeff X u).Linear R :=
  (coeff_linear X u R h).H

theorem bPull_bCoeff (hf : Continuous f) (u : M →+ N) (a : Betti Y M) :
    bPull hf N (bCoeff Y u a) = bCoeff X u (bPull hf M a) := by
  induction a using DG.H_induction
  simp [pull_coeff]

@[simp] theorem bPull_bCnst (hf : Continuous f) (m : M) :
    bPull hf M (bCnst Y M m) = bCnst X M m := by
  simp [← cl_cnst, pull_cnst]

@[simp] theorem bCoeff_bCnst (X : Type) [TopologicalSpace X] (u : M →+ N) (m : M) :
    bCoeff X u (bCnst X M m) = bCnst X N (u m) := by
  simp [← cl_cnst, coeff_cnst]

@[simp] theorem deg_bCnst (X : Type) [TopologicalSpace X] (m : M) :
    (Betti X M).Deg 0 (bCnst X M m) :=
  (deg_cnst ..).cl _

theorem bPull_bCupWith (hf : Continuous f) (p : M →+ N →+ L) (a : Betti Y M) (b : Betti Y N) :
    bPull hf L (bCupWith Y p a b) = bCupWith X p (bPull hf M a) (bPull hf N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [pull_cupWith]

theorem bCupWith_bCnst_left (p : M →+ N →+ L) (m : M) (b : Betti X N) :
    bCupWith X p (bCnst X M m) b = bCoeff X (p m) b := by
  induction b using DG.H_induction
  simp [← cl_cnst, cupWith_cnst_left]

theorem bCupWith_bCnst_right (p : M →+ N →+ L) (a : Betti X M) (t : N) :
    bCupWith X p a (bCnst X N t) = bCoeff X (p.flip t) a := by
  induction a using DG.H_induction
  simp [← cl_cnst, cupWith_cnst_right]

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem bCoeff_bCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : Betti X M) (b : Betti X N) :
    bCoeff X w (bCupWith X p a b) =
      bCupWith X p' (bCoeff X u a) (bCoeff X v b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [coeff_cupWith p p' u v w h]

theorem bCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : Betti X M) (b : Betti X N) (c : Betti X L) :
    bCupWith X r (bCupWith X p a b) c = bCupWith X t a (bCupWith X s b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp [cupWith_assoc p r s t h]

/-! Derived identities. -/

theorem bCnst_smul [Module R M] (X : Type) [TopologicalSpace X] (r : R) (m : M) :
    bCnst X M (r • m) = r • bCnst X M m := by
  simp [← cl_cnst, cnst_smul, ← DG.cl_smul]

theorem bCupWith_bCnst (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (m : M) (t : N) :
    bCupWith X p (bCnst X M m) (bCnst X N t) = bCnst X L (p m t) := by
  simp [← cl_cnst, cupWith_cnst]

theorem bCupWith_bilinear (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (bCupWith X p).Bilinear R :=
  (cupWith_bilinear X p R hl hr).H

/-! More on products. -/

/-- Cup in ring coefficients. -/
abbrev bCup (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    DG.Pair (Betti X R) (Betti X R) (Betti X R) :=
  (cup X R).H

def bOne (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] : Betti X R :=
  bCnst X R 1

@[simp] theorem bPull_bOne (hf : Continuous f) (R : Type) [CommRing R] :
    bPull hf R (bOne Y R) = bOne X R :=
  bPull_bCnst ..

@[simp] theorem bCoeff_bOne (X : Type) [TopologicalSpace X] (u : R →+* R') :
    bCoeff X u.toAddMonoidHom (bOne X R) = bOne X R' := by simp [bOne]

@[simp] theorem deg_bOne (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (Betti X R).Deg 0 (bOne X R) :=
  deg_bCnst ..

theorem bPull_bCup (hf : Continuous f) (a b : Betti Y R) :
    bPull hf R (bCup Y R a b) = bCup X R (bPull hf R a) (bPull hf R b) :=
  bPull_bCupWith ..

theorem bCoeff_bCup (u : R →+* R') (a b : Betti X R) :
    bCoeff X u.toAddMonoidHom (bCup X R a b) =
      bCup X R' (bCoeff X u.toAddMonoidHom a) (bCoeff X u.toAddMonoidHom b) :=
  bCoeff_bCupWith _ _ _ _ _ (map_mul u) _ _

theorem bCup_assoc (a b c : Betti X R) :
    bCup X R (bCup X R a b) c = bCup X R a (bCup X R b c) :=
  bCupWith_assoc _ _ _ _ mul_assoc _ _ _

theorem bCup_bilinear (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (bCup X R).Bilinear R :=
  (cup_bilinear X R).H

@[simp] theorem bCup_bCnst_left (r : R) (a : Betti X R) :
    bCup X R (bCnst X R r) a = r • a := by
  induction a using DG.H_induction
  simp [← cl_cnst, cup_cnst_left, ← DG.cl_smul]

@[simp] theorem bCup_bCnst_right (a : Betti X R) (r : R) :
    bCup X R a (bCnst X R r) = r • a := by
  induction a using DG.H_induction
  simp [← cl_cnst, cup_cnst_right, ← DG.cl_smul]

@[simp] theorem bOne_bCup (a : Betti X R) : bCup X R (bOne X R) a = a := by simp [bOne]

@[simp] theorem bCup_bOne (a : Betti X R) : bCup X R a (bOne X R) = a := by simp [bOne]

theorem bCnst_eq_smul (X : Type) [TopologicalSpace X] (r : R) :
    bCnst X R r = r • bOne X R := by
  rw [bOne,← bCnst_smul,smul_eq_mul,mul_one]

section
variable (X Y)

/-- External cup. -/
abbrev bOuterWith (p : M →+ N →+ L) :
    DG.Pair (Betti X M) (Betti Y N) (Betti (X × Y) L) :=
  (outerWith X Y p).H

abbrev bOuter (R : Type) [CommRing R] :
    DG.Pair (Betti X R) (Betti Y R) (Betti (X × Y) R) :=
  (outer X Y R).H

theorem bOuter_bilinear (R : Type) [CommRing R] :
    (bOuter X Y R).Bilinear R :=
  (outer_bilinear X Y R).H

end

theorem bOuterWith_eq (p : M →+ N →+ L) (a : Betti X M) (b : Betti Y N) :
    bOuterWith X Y p a b =
      bCupWith _ p (bPull continuous_fst M a) (bPull continuous_snd N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [outerWith_eq]

theorem bOuter_eq (a : Betti X R) (b : Betti Y R) :
    bOuter X Y R a b =
      bCup _ R (bPull continuous_fst R a) (bPull continuous_snd R b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [outer_eq]

theorem bPull_bOuterWith {k : Z → X × Y} (hk : Continuous k)
    (p : M →+ N →+ L) (a : Betti X M) (b : Betti Y N) :
    bPull hk L (bOuterWith X Y p a b) =
      bCupWith Z p (bPull hk.fst M a) (bPull hk.snd N b) := by
  rw [bOuterWith_eq,bPull_bCupWith,bPull_bPull,bPull_bPull]

theorem bPull_bOuter {k : Z → X × Y} (hk : Continuous k)
    (a : Betti X R) (b : Betti Y R) :
    bPull hk R (bOuter X Y R a b) =
      bCup Z R (bPull hk.fst R a) (bPull hk.snd R b) :=
  bPull_bOuterWith ..

theorem bPull_prod_bOuterWith {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {j : X' → X} {k : Y' → Y} (hj : Continuous j) (hk : Continuous k)
    (p : M →+ N →+ L) (a : Betti X M) (b : Betti Y N) :
    bPull (hj.prodMap hk) L (bOuterWith X Y p a b) =
      bOuterWith X' Y' p (bPull hj M a) (bPull hk N b) := by
  rw [bPull_bOuterWith,bOuterWith_eq,bPull_bPull,bPull_bPull]

theorem bPull_prod_bOuter {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {j : X' → X} {k : Y' → Y} (hj : Continuous j) (hk : Continuous k)
    (a : Betti X R) (b : Betti Y R) :
    bPull (hj.prodMap hk) R (bOuter X Y R a b) =
      bOuter X' Y' R (bPull hj R a) (bPull hk R b) :=
  bPull_prod_bOuterWith ..

theorem bCoeff_bOuter (u : R →+* R') (a : Betti X R) (b : Betti Y R) :
    bCoeff _ u.toAddMonoidHom (bOuter X Y R a b) =
      bOuter X Y R' (bCoeff X u.toAddMonoidHom a) (bCoeff Y u.toAddMonoidHom b) := by
  rw [bOuter_eq,bOuter_eq,bCoeff_bCup,bPull_bCoeff,bPull_bCoeff]

/-- Finite type: the total integral homology is finitely generated. -/
def FiniteType (X : Type) [TopologicalSpace X] : Prop :=
  Module.Finite ℤ (Ch X).H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
