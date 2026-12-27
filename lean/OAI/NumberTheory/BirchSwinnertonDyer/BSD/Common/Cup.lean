module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pairs

/-!
# Additivity compatibility of cup, Tate evaluation, dual lattice and comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory

open Module
open scoped BSD.ModuleTop

namespace Pair

variable {R S G : Type} [CommRing R] [CommRing S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M N T : CRep R G} {M' N' T' : CRep S G}
    (P : Pair M N T)

lemma cup_AHom
    (f : AHom M M') (g : AHom N N') (t : AHom T T') (P' : Pair M' N' T')
    (comm : ∀ x y, P'.map (f x) (g y) = t (P.map x y))
    (x : M.H1) (y : N.H1) :
    P'.cup (f.H1 x) (g.H1 y) = t.H 2 (P.cup x y) := by
  cases x; cases y
  rw [AHom.H1_mk, AHom.H1_mk, cup_mk, cup_mk, AHom.H_cls]
  apply CochainComplex.cls_congr
  ext σ
  change P'.map (f _) (N'.ρ (σ 0) (g _)) = t _
  rw [← g.comm, comm]
  rfl

lemma cup_SHom {σ : R →+* S}
    (f : SHom σ M M') (g : SHom σ N N') (t : SHom σ T T') (P' : Pair M' N' T')
    (comm : ∀ x y, P'.map (f x) (g y) = t (P.map x y))
    (x : M.H1) (y : N.H1) :
    P'.cup (f.H1 x) (g.H1 y) = t.H 2 (P.cup x y) :=
  P.cup_AHom f.toAHom g.toAHom t.toAHom P' comm x y

end Pair

variable {K : Type} [Field K] (p : Nat.Primes)

section

variable {R : Type} [CommRing R] [TopologicalSpace R]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [IsTopologicalRing R]
    (V : CRep R (GalAbs K)) [Module.Free R V] [Module.Finite R V] [IsModuleTopology R V]

def tateEval : Pair V (V.tateDual p) (.line (tateChar K p R 1)) where
  map := Dual.eval R V
  comm g x y := V.tateDual_ρ_apply p g y x
  cont := IsModuleTopology.continuous_bilinear_of_finite_left _

@[simp] lemma tateEval_apply (x : V) (y : Dual R V) :
    (V.tateEval p).map x y = y x := rfl

lemma bijective_tateEval : Function.Bijective (V.tateEval p).map :=
  (evalEquiv R V).bijective

lemma bijective_tateEval_flip : Function.Bijective (V.tateEval p).flip.map :=
  Function.bijective_id

end

end BSD.Common.CRep

namespace BSD.Common

namespace InvertsP

variable {p : Nat.Primes}
    {A B T X Y Z : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] T]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℚ_[p] X] [Module ℚ_[p] Y] [Module ℚ_[p] Z]
    {f : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] X}
    {g : B →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Y}
    {t : T →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Z}

lemma scalar (p : Nat.Primes) :
    InvertsP (algebraMap ℤ_[p] ℚ_[p]).toSemilinearMap :=
  .of_baseChange (.linearMap _ _)

def hom (hf : InvertsP f) (_hg : InvertsP g) :
    (A →ₗ[ℤ_[p]] B) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (X →ₗ[ℚ_[p]] Y) where
  toFun φ := hf.lift (g.comp φ)
  map_add' _ _ := hf.ext fun x => by simp
  map_smul' _ _ := hf.ext fun x => by simp

@[simp] lemma hom_apply (hf : InvertsP f) (hg : InvertsP g) (φ) (a : A) :
    hf.hom hg φ (f a) = g (φ a) :=
  hf.lift_eq (g.comp φ) a

lemma hom_inverts [Module.Finite ℤ_[p] A] (hf : InvertsP f) (hg : InvertsP g) :
    InvertsP (hf.hom hg) := by
  let := Module.compHom X (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] X := .of_compHom _ _ _
  let := Module.compHom Y (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] Y := .of_compHom _ _ _
  have := hf.localized
  have := hg.localized
  have h : (hf.hom hg).overBase = IsLocalizedModule.mapExtendScalars
      (nonZeroDivisors ℤ_[p]) f.overBase g.overBase ℚ_[p] := by
    refine LinearMap.ext fun φ => hf.ext fun x => ?_
    rw [LinearMap.overBase_apply, hom_apply]
    exact (IsLocalizedModule.map_apply _ f.overBase g.overBase φ x).symm
  apply of_localized
  rw [h]
  have := Module.finitePresentation_of_finite ℤ_[p] A
  infer_instance

lemma surjective_pair [Module.Finite ℤ_[p] B]
    (_hf : InvertsP f) (hg : InvertsP g) (ht : InvertsP t)
    (P : A →ₗ[ℤ_[p]] B →ₗ[ℤ_[p]] T) (P' : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] Z)
    (comm : ∀ a b, P' (f a) (g b) = t (P a b))
    (surj : Function.Surjective P) : Function.Surjective P' := by
  rw [← LinearMap.range_eq_top, ← (hg.hom_inverts ht).span]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [(hg.hom_inverts ht).span]
    exact le_top
  · rintro _ ⟨u,rfl⟩
    obtain ⟨a,rfl⟩ := surj u
    exact ⟨f a, hg.ext fun b => by rw [comm, hom_apply]⟩

end InvertsP

lemma semi_continuous {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R]
    [TopologicalSpace S] [Algebra R S] [ContinuousSMul R S]
    {A X : Type*} [AddCommGroup A] [AddCommGroup X] [TopologicalSpace A] [TopologicalSpace X]
    [Module R A] [Module S X] [IsModuleTopology R A] [ContinuousSMul S X] [ContinuousAdd X]
    (f : A →ₛₗ[algebraMap R S] X) : Continuous f :=
  letI := Module.compHom X (algebraMap R S)
  letI : IsScalarTower R S X := .of_compHom _ _ _
  haveI : ContinuousSMul R X := IsScalarTower.continuousSMul S
  IsModuleTopology.continuous_of_linearMap f.overBase

namespace CRep.ZLattice

open Module
open scoped BSD.ModuleTop

variable {K : Type} [Field K] {p : Nat.Primes}
    {V : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (L : V.ZLattice p)

abbrev tateDual : (V.tateDual p).ZLattice p where
  T := L.T.tateDual p
  inc := {
    hom := L.invertsP.hom (.scalar p)
    comm := fun g x => L.invertsP.ext fun v => by
      rw [InvertsP.hom_apply, tateDual_ρ, tateDual_ρ, ← L.inc.comm, InvertsP.hom_apply]
      simp [tateChar_one]
    cont := semi_continuous _
  }
  injective := (L.invertsP.hom_inverts (.scalar p)).injective
  span := (L.invertsP.hom_inverts (.scalar p)).span

lemma tateDual_apply (x : Dual ℤ_[p] L.T) (v : L.T) :
    (L.tateDual.inc x) (L.inc v) = algebraMap ℤ_[p] ℚ_[p] (x v) :=
  L.invertsP.hom_apply (.scalar p) x v

end CRep.ZLattice

namespace CRep.Pair

open _root_.CategoryTheory CategoryTheory
open scoped BSD.ModuleTop

variable {K : Type} [Field K] {p : Nat.Primes} {R : Type} [CommRing R] [TopologicalSpace R]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [IsTopologicalRing R]
    {X Y : CRep R (GalAbs K)} [IsModuleTopology R X]
    [Module.Free R Y] [Module.Finite R Y] [IsModuleTopology R Y]
    (P : Pair X Y (.line (tateChar K p R 1)))

/-- The morphism adjoint to a pairing. -/
def toTateDual : X ⟶ Y.tateDual p :=
  .ofModuleTopology P.map (fun g x => LinearMap.ext fun y => by
    rw [tateDual_ρ]
    change _ = (line (tateChar K p R 1)).ρ g (P.map x _)
    rw [← P.comm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply])

@[simp] lemma toTateDual_apply (x : X) (y : Y) :
    (P.toTateDual x) y = P.map x y := rfl

def tateDualIso (e : Function.Bijective P.map) : X ≅ Y.tateDual p :=
  isoOfRepEquiv {
    __ := LinearEquiv.ofBijective P.map e
    isIntertwining' := fun g => LinearMap.ext (P.toTateDual.comm g)
  }

@[simp] lemma tateDualIso_hom (e : Function.Bijective P.map) :
    (P.tateDualIso e).hom = P.toTateDual := rfl

lemma cup_toTateDual (x : X.H1) (y : Y.H1) :
    (Y.tateEval p).flip.cup (P.toTateDual.H1 x) y = P.cup x y := by
  simpa [Hom.H_id] using P.cup_map (Y.tateEval p).flip P.toTateDual (𝟙 _) (𝟙 _) (fun _ _ => rfl) x y

end CRep.Pair


namespace CRep.ZLattice

open scoped BSD.ModuleTop

lemma tateDual_cup {K : Type} [Field K] {p : Nat.Primes}
    {V : CRep ℚ_[p] (GalAbs K)} [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (L : V.ZLattice p) (x : L.T.H1) (y : (L.T.tateDual p).H1) :
    (V.tateEval p).cup (L.inc.H1 x) (L.tateDual.inc.H1 y) =
      (tateZ.inc K p 1).H 2 ((L.T.tateEval p).cup x y) :=
  Pair.cup_SHom _ _ _ _ _ (fun v z => L.tateDual_apply z v) x y

end CRep.ZLattice
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
