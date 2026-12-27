module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Matrices acting on finite explicit products

For use in the Lie approximation and descent arguments, involving costs
and entropy on free wires. We prefer the explicit products for sections,
and the max gauge in Ban.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.RAb

universe u
variable {P : Probe.{u}} {U : P.C} {X Y : P.RAb}

/-- Explicit product of copies. -/
abbrev vec (X : P.RAb) (a : Type) : P.RAb := pi (fun _ : a ↦ X)

variable {a b c : Type}

abbrev coord (X : P.RAb) (i : a) : X.vec a ⟶ X := proj _ i

open Classical in
def basis (X : P.RAb) (i : a) : X ⟶ X.vec a :=
  piLift fun j ↦ if j = i then 𝟙 X else 0

@[reassoc] theorem basis_coord [DecidableEq a] (i j : a) :
    basis X i ≫ coord X j = if j = i then 𝟙 X else 0 := by
  simp [basis, coord]

@[reassoc] theorem basis_coord_self (i : a) : basis X i ≫ coord X i = 𝟙 X := by
  classical rw [basis_coord,_root_.ite_eq_left rfl]

theorem basis_apply [DecidableEq a] (i : a) (x : X U) (j : a) :
    basis X i x j = if j = i then x else 0 := by
  by_cases h : j = i <;> simp [basis,h]


theorem basis_total [Fintype a] :
    ∑ i : a, coord X i ≫ basis X i = 𝟙 _ := by
  classical
  apply pi_ext
  intro j
  rw [Preadditive.sum_comp]
  simp_rw [Category.assoc, show proj _ j = coord X j from rfl, basis_coord]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · simp

theorem basis_ext [Finite a] {f g : X.vec a ⟶ Y}
    (h : ∀ i, basis X i ≫ f = basis X i ≫ g) : f = g := by
  let := Fintype.ofFinite a
  rw [← Category.id_comp f, ← Category.id_comp g, ← basis_total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

def entriesVec : (X.vec b ⟶ X.vec a) →+ Matrix a b (End X) where
  toFun f := Matrix.of fun i j => End.coeEnd (basis X j ≫ f ≫ coord X i)
  map_zero' := by ext; simp; rfl
  map_add' := by intros; ext; simp; rfl

@[simp] theorem entriesVec_apply (f : X.vec b ⟶ X.vec a) (i j) :
    (entriesVec f i j).coeHom = basis X j ≫ f ≫ coord X i := rfl


theorem entriesVec_bijective [Finite b] :
    Function.Bijective (entriesVec (a := a) (b := b) (X := X)) := by
  let := Fintype.ofFinite b
  classical
  constructor
  · intro f g hfg
    apply basis_ext
    intro j
    apply pi_ext
    intro i
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun M => (M i j).coeHom) hfg
  · intro M
    refine ⟨piLift (fun i => ∑ j, coord X j ≫ (M i j).coeHom), ?_⟩
    ext i j
    apply End.coeHom_injective
    rw [entriesVec_apply, coord, piLift_proj, Preadditive.comp_sum]
    simp_rw [basis_coord_assoc]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ h; simp [h]
    · simp

/-- A matrix of endomorphisms as an arrow of explicit products. -/
def vecMat [Finite b] : Matrix a b (End X) ≃+ (X.vec b ⟶ X.vec a) :=
  (AddEquiv.ofBijective entriesVec entriesVec_bijective).symm

theorem vecMat_ext [Finite b] (M : Matrix a b (End X)) (i j) :
    basis X j ≫ vecMat M ≫ coord X i = (M i j).coeHom := by
  exact congrArg (fun M => (M i j).coeHom) (vecMat.symm_apply_apply M)

theorem vecMat_coord [Fintype b] (M : Matrix a b (End X)) (i) :
    vecMat M ≫ coord X i = ∑ j, coord X j ≫ (M i j).coeHom := by
  conv_lhs => rw [← Category.id_comp (vecMat M ≫ _), ← basis_total]
  rw [Preadditive.sum_comp]
  simp_rw [Category.assoc, vecMat_ext]


theorem vecMat_apply [Fintype b] (M : Matrix a b (End X)) (x : X.vec b U) (i) :
    vecMat M x i = ∑ j, (M i j).coeHom (x j) := by
  simpa [coord] using congr_apply (vecMat_coord M i) x

theorem vecMat_mul [Fintype b] [Finite c]
    (M : Matrix a b (End X)) (N : Matrix b c (End X)) :
    vecMat (M * N) = vecMat N ≫ vecMat M := by
  let := Fintype.ofFinite c
  apply hom_ext
  intro U x
  funext i
  simp only [vecMat_apply, Matrix.mul_apply, End.coeHom_sum, End.coeHom_mul,
    sum_apply, comp_apply, apply_sum]
  rw [Finset.sum_comm]

@[simp] theorem vecMat_one [Finite a] [DecidableEq a] :
    vecMat (1 : Matrix a a (End X)) = 𝟙 _ := by
  apply basis_ext
  intro j
  apply pi_ext
  intro i
  rw [show proj _ i = coord X i from rfl, Category.assoc, vecMat_ext, Category.comp_id,
    basis_coord,Matrix.one_apply]
  split <;> rfl

theorem vecMat_naturality [Finite b]
    {M : Matrix a b (End X)} {N : Matrix a b (End Y)} (f : X ⟶ Y)
    (h : ∀ i j, (M i j).coeHom ≫ f = f ≫ (N i j).coeHom) :
    vecMat M ≫ piMap (fun _ => f) = piMap (fun _ => f) ≫ vecMat N := by
  let := Fintype.ofFinite b
  apply hom_ext
  intro U x
  funext i
  simp only [comp_apply, vecMat_apply, piMap_apply, apply_sum]
  exact Finset.sum_congr rfl fun j _ => congr_apply (h i j) _

end BSD.Probe.RAb


namespace BSD.P3.Vol.Ban

open Probe
universe u
variable {P : Probe.{u}} {U : P.C} {𝕜 : Type} [RCLike 𝕜] {X : Ban 𝕜 P}

abbrev vec (X : Ban 𝕜 P) (a : Type) [Finite a] := pi (fun _ : a => X)

variable {a b c : Type} [Finite a] [Finite b]

abbrev coord (X : Ban 𝕜 P) (i : a) : X.vec a ⟶ X := π _ i
abbrev basis (X : Ban 𝕜 P) (i : a) : X ⟶ X.vec a := ι (fun _ => X) i

@[simp] theorem coord_hom (X : Ban 𝕜 P) (i : a) :
    (coord X i).hom = RAb.coord X.obj i := rfl

@[simp] theorem basis_hom (X : Ban 𝕜 P) (i : a) :
    (basis X i).hom = RAb.basis X.obj i := by
  classical
  apply RAb.hom_ext
  intro _ x
  funext j
  rw [RAb.basis_apply]
  split
  · subst j
    exact ι_apply_self ..
  · exact ι_apply_ne _ (by exact Ne.symm (by assumption)) _

attribute [-simp] End.one_def End.mul_def

/-- Read components. -/
def entriesVec : (X.vec b ⟶ X.vec a) →ₗ[𝕜] Matrix a b (End X) where
  toFun f := Matrix.of fun i j => End.coeEnd (basis X j ≫ f ≫ coord X i)
  map_add' := by intros; ext i j; apply End.coeHom_injective; simp
  map_smul' := by intros; ext i j; apply End.coeHom_injective; simp


@[simp] theorem entriesVec_apply (f : X.vec b ⟶ X.vec a) (i j) :
    (entriesVec f i j).coeHom = basis X j ≫ f ≫ coord X i := rfl

theorem entriesVec_bijective :
    Function.Bijective (entriesVec (a := a) (b := b) (X := X)) := by
  constructor
  · intro f g h
    apply pi_ext
    intro i
    apply pi_ext'
    intro j
    exact congrArg (fun M => (M i j).coeHom) h
  · intro M
    refine ⟨liftPi (fun i => descPi (fun j => (M i j).coeHom)),?_⟩
    ext i j
    apply End.coeHom_injective
    rw [entriesVec_apply,coord,liftPi_π,basis,ι_descPi]

/-- Matrix as an arrow on max powers. -/
def vecMat : Matrix a b (End X) ≃ₗ[𝕜] (X.vec b ⟶ X.vec a) :=
  (LinearEquiv.ofBijective entriesVec entriesVec_bijective).symm

theorem vecMat_ext (M : Matrix a b (End X)) (i j) :
    basis X j ≫ vecMat M ≫ coord X i = (M i j).coeHom :=
  congrArg (fun M => (M i j).coeHom) (vecMat.symm_apply_apply M)

def endHom (X : Ban 𝕜 P) : End X →+* End X.obj where
  toFun f := End.coeEnd f.coeHom.hom
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem endHom_coeHom (f : End X) :
    (X.endHom f).coeHom = f.coeHom.hom := rfl


theorem vecMat_hom (M : Matrix a b (End X)) :
    (vecMat M).hom = RAb.vecMat (M.map X.endHom) := by
  apply RAb.basis_ext
  intro j
  apply RAb.pi_ext
  intro i
  rw [Category.assoc, Category.assoc, show RAb.proj _ i = RAb.coord X.obj i from rfl,
    RAb.vecMat_ext, ← basis_hom]
  exact congrArg Hom.hom (vecMat_ext M i j)

@[simp] theorem vecMat_one [DecidableEq a] :
    vecMat (1 : Matrix a a (End X)) = 𝟙 _ := by
  apply hom_ext
  rw [vecMat_hom, Matrix.map_one _ (map_zero _) (map_one _), RAb.vecMat_one]
  rfl

end BSD.P3.Vol.Ban

namespace BSD.P3.Vol.Ban

open Probe
universe u
variable {P : Probe.{u}} {U : P.C} {𝕜 : Type} [RCLike 𝕜] {X : Ban 𝕜 P}
variable {a b c : Type} [Finite a] [Fintype b] [Finite c]

theorem vecMat_apply (M : Matrix a b (End X)) (x : (X.vec b).obj U) (i) :
    (vecMat M).hom x i = ∑ j, (M i j).coeHom.hom (x j) := by
  rw [vecMat_hom]
  exact RAb.vecMat_apply _ _ _

theorem vecMat_mul (M : Matrix a b (End X)) (N : Matrix b c (End X)) :
    vecMat (M * N) = vecMat N ≫ vecMat M := by
  apply hom_ext
  rw [vecMat_hom, Matrix.map_mul, RAb.vecMat_mul, ← vecMat_hom, ← vecMat_hom]
  rfl

end BSD.P3.Vol.Ban


namespace BSD.Probe.RAb
universe u
variable {P : Probe.{u}} {U : P.C} {X Y : P.RAb}

def vecMap (a : Type) (f : X ⟶ Y) : X.vec a ⟶ Y.vec a := piMap (fun _ => f)

@[simp] theorem vecMap_apply (a : Type) (f : X ⟶ Y) (x : X.vec a U) (i) :
    vecMap a f x i = f (x i) := rfl

@[reassoc] theorem vecMap_coord {a : Type} (f : X ⟶ Y) (i : a) :
    vecMap a f ≫ coord Y i = coord X i ≫ f := rfl

@[reassoc] theorem basis_vecMap {a : Type} (f : X ⟶ Y) (i : a) :
    basis X i ≫ vecMap a f = f ≫ basis Y i := by
  classical
  apply pi_ext
  intro j
  rw [Category.assoc, Category.assoc, show proj _ j = coord Y j from rfl,
    vecMap_coord, basis_coord_assoc, basis_coord]
  split <;> simp

instance (a : Type) [Finite a] (f : X ⟶ Y) [Epi f] : Epi (vecMap a f) where
  left_cancellation _ _ e := basis_ext fun i => by
    rw [← cancel_epi f]
    simpa only [basis_vecMap_assoc] using congrArg (basis X i ≫ ·) e

instance (a : Type) (f : X ⟶ Y) [Mono f] : Mono (vecMap a f) where
  right_cancellation g h e := pi_ext fun i => by
    rw [← cancel_mono f]
    simpa only [Category.assoc, vecMap_coord,coord] using congrArg (· ≫ coord Y i) e


@[simp] theorem vecMap_comp {Z : P.RAb} (a : Type) (f : X ⟶ Y) (g : Y ⟶ Z) :
    vecMap a (f ≫ g) = vecMap a f ≫ vecMap a g := rfl

@[simp] theorem vecMap_id (a : Type) : vecMap a (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem vecMap_add (a : Type) (f g : X ⟶ Y) :
    vecMap a (f + g) = vecMap a f + vecMap a g := rfl
@[simp] theorem vecMap_nsmul (a : Type) (f : X ⟶ Y) (n : ℕ) :
    vecMap a (n • f) = n • vecMap a f := rfl
@[simp] theorem vecMap_zero (a : Type) : vecMap a (0 : X ⟶ Y) = 0 := rfl

theorem vecMat_vecMap {a b : Type} [Finite b]
    {M : Matrix a b (End X)} {N : Matrix a b (End Y)} (f : X ⟶ Y)
    (h : ∀ i j, (M i j).coeHom ≫ f = f ≫ (N i j).coeHom) :
    vecMat M ≫ vecMap a f = vecMap b f ≫ vecMat N :=
  vecMat_naturality f h

end BSD.Probe.RAb

end OAI.NumberTheory.BirchSwinnertonDyer
