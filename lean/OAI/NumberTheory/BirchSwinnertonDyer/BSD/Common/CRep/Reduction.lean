module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact

/-!
# Integral preliminaries; reducing the coefficient pairing
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

open _root_.CategoryTheory CategoryTheory Function
variable {p : Nat.Primes}

section Local

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  (M : CRep ℤ_[p] (GalAbs F))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

omit [Module.IsTorsionFree ℤ_[p] M] in
lemma finite_H_modPow_nonarch (n : ℕ) (i : ℤ) :
    Finite ((M.modPow n).H i) :=
  (M.modPow n).finite_H_local i

lemma fg_H_nonarch (i : ℤ) : Module.Finite ℤ_[p] (M.H i) :=
  letI := M.finite_H_modPow_nonarch
  M.cochains_tower.finite i

lemma fg_H1_nonarch : Module.Finite ℤ_[p] M.H1 :=
  letI := M.fg_H_nonarch 1
  Module.Finite.equiv M.h1Equiv
lemma subsingleton_H_nonarch (i : ℤ) (hi : 2 < i) : Subsingleton (M.H i) :=
  letI := M.finite_H_modPow_nonarch
  letI := fun n => (M.modPow n).subsingleton_H_local i hi
  M.cochains_tower.subsingleton i

lemma surjective_toModPow_two (n : ℕ) : Surjective ((M.toModPow n).H 2) :=
  have := M.subsingleton_H_nonarch (2+1) (by decide)
  fun y => ((((M.cochains_tower.reduction n).ses.exact₃ 2).ex y).mp (Subsingleton.elim ..))

end Local

section
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (M : CRep ℤ_[p] (GalS K S))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

lemma fg_H1_global_nice (hp : p ∈ S) : Module.Finite ℤ_[p] M.H1 :=
  letI := M.fg_H_global hp 1
  Module.Finite.equiv M.h1Equiv

lemma surjective_toModPow_three (hp : p ∈ S) (r : Ref K) (n : ℕ) :
    Surjective ((M.toModPow n).Hc r 3) :=
  have := M.Hc_support r hp (3+1) (by decide)
  fun y => ((((M.compact_reduction r n).ses.exact₃ 3).ex y).mp (Subsingleton.elim ..))

end

lemma cyclicOf_modPow {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [Module.Finite ℤ_[p] X] [Module.IsTorsionFree ℤ_[p] X]
    (h : Module.finrank ℤ_[p] X = 1) (n : ℕ) :
    CyclicOf (p.val ^ n) (ModPow p n X) := by
  let f := LinearEquiv.ofFinrankEq X ℤ_[p] (R := ℤ_[p]) (by simpa)
  let e := RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n))
  have hz : CyclicOf (p.val ^ n) (ZMod (p.val ^ n)) :=
    ⟨NeZero.ne _,inferInstance,Nat.card_zmod _⟩
  have hz' := hz.of_equiv e.symm.toAddEquiv
  rw [PadicInt.ker_toZModPow] at hz'
  exact hz'.of_equiv (((ModPow.mapEquiv p n f.toAddEquiv).trans
    (FGP.modPowEquivCyc p n)).symm.toAddEquiv)

lemma IsCyclP.modPow {K : Type} [Field K] [CharZero K] {T : CRep ℤ_[p] (GalAbs K)}
    [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    (h : T.IsCyclP) (n : ℕ) :
    (T.modPow n).IsCycl (p.val ^ n) :=
  isCycl_padic (cyclicOf_modPow h.rank n) fun g x => by
    obtain ⟨x,rfl⟩ := T.toModPow_surjective n x
    rw [← Hom.comm,h.rho,map_smul]

lemma IsCyclP.modPowS {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {T : CRep ℤ_[p] (GalS K S)}
    [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    (h : T.absGal.IsCyclP) (n : ℕ) :
    (T.modPow n).absGal.IsCycl (p.val ^ n) :=
  h.modPow n

namespace Pair

variable {G : Type} [Group G] [TopologicalSpace G]
  {M N T : CRep ℤ_[p] G}
  [IsModuleTopology ℤ_[p] M]
  [IsModuleTopology ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T]
  (P : Pair M N T)

@[expose] section

def modPowMap (n : ℕ) :
    M.modPow n →ₗ[ℤ_[p]] N.modPow n →ₗ[ℤ_[p]] T.modPow n :=
  ModPow.liftₗ p n
    { toFun := fun x : M => ModPow.map p n (P.map x).toAddMonoidHom
      map_zero' := by rw [map_zero]; exact ModPow.map_zero_hom ..
      map_add' := by
        intro x y
        rw [map_add]
        exact ModPow.map_add_hom p n (P.map x).toAddMonoidHom (P.map y).toAddMonoidHom }
    (fun _ => LinearMap.ext fun y => ModPow.nsmul_eq_zero _)

lemma modPowMap_apply (n : ℕ) (x y) :
    P.modPowMap n (M.toModPow n x) (N.toModPow n y) = T.toModPow n (P.map x y) := by
  rw [modPowMap,toModPow_apply,ModPow.liftₗ_mk]
  exact ModPow.map_mk p n (P.map x).toAddMonoidHom y

def modPow (n : ℕ) : Pair (M.modPow n) (N.modPow n) (T.modPow n) :=
  ⟨P.modPowMap n, fun g x y => by
    obtain ⟨x,rfl⟩ := M.toModPow_surjective n x
    obtain ⟨y,rfl⟩ := N.toModPow_surjective n y
    rw [← Hom.comm, ← Hom.comm, modPowMap_apply,modPowMap_apply,P.comm,Hom.comm],
   continuous_of_discreteTopology⟩

lemma modPow_apply (n : ℕ) (x y) :
    (P.modPow n).map (M.toModPow n x) (N.toModPow n y) = T.toModPow n (P.map x y) :=
  P.modPowMap_apply n x y

end

lemma modPow_desc {m n : ℕ} (h : m ≤ n) (x y) :
    (P.modPow m).map (M.modPowDesc h x) (N.modPowDesc h y) =
      T.modPowDesc h ((P.modPow n).map x y) := by
  obtain ⟨x,rfl⟩ := M.toModPow_surjective n x
  obtain ⟨y,rfl⟩ := N.toModPow_surjective n y
  rw [modPow_apply]
  rw [← comp_apply,toModPow_desc, ← comp_apply,toModPow_desc, ← comp_apply,toModPow_desc,modPow_apply]

lemma nondegenerate_modPow
    [Module.Finite ℤ_[p] N] [Module.IsTorsionFree ℤ_[p] N]
    [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    (h : Module.finrank ℤ_[p] T = 1) (e : Bijective P.map) (n : ℕ) :
    (P.modPow n).map.Nondegenerate := by
  constructor
  · intro x hx
    obtain ⟨x,rfl⟩ := M.toModPow_surjective n x
    let f : T →ₗ[ℤ_[p]] T := (p : ℤ_[p]) ^ n • LinearMap.id
    have hu y : P.map x y ∈ f.range :=
      (T.toModPow_exact n _).mp (((P.modPow_apply n x y).symm).trans (hx _))
    obtain ⟨g,hg⟩ := Module.projective_lifting_property f.rangeRestrict
      ((P.map x).codRestrict _ hu) f.surjective_rangeRestrict
    obtain ⟨z,rfl⟩ := e.2 g
    refine (M.toModPow_exact n x).mpr ⟨z,e.1 ?_⟩
    rw [map_smul]
    exact LinearMap.ext fun y => congrArg Subtype.val (DFunLike.congr_fun hg y)
  · intro y hy
    refine (cyclicOf_modPow h n).eq_zero (fun _ => ModPow.nsmul_eq_zero _) ?_
    intro t
    let f : N.modPow n →ₗ[ℤ_[p]] T.modPow n := { t with map_smul' := ModPow.map_smul_from t }
    obtain ⟨g,hg⟩ := Module.projective_lifting_property (T.toModPow n).hom
      (f.comp (N.toModPow n).hom) (T.toModPow_surjective n)
    obtain ⟨x,rfl⟩ := e.2 g
    obtain ⟨y,rfl⟩ := N.toModPow_surjective n y
    exact (DFunLike.congr_fun hg.symm y).trans ((P.modPow_apply n x y).symm.trans (hy _))

lemma cup_modPow [IsTopologicalGroup G] (n : ℕ) (a : M.H1) (b : N.H1) :
    (P.modPow n).cup ((M.toModPow n).H1 a) ((N.toModPow n).H1 b) =
      (T.toModPow n).H 2 (P.cup a b) :=
  P.cup_map _ _ _ _ (P.modPow_apply n) a b

end Pair

lemma Pair.cupC_modPow {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {M N T : CRep ℤ_[p] (GalS K S)}
    [IsModuleTopology ℤ_[p] M]
    [IsModuleTopology ℤ_[p] N]
    [IsModuleTopology ℤ_[p] T]
    (P : Pair M N T) (r : Ref K) (n : ℕ) (a : M.H1) (b : N.Hc r 2) :
    (P.modPow n).cupC r ((M.toModPow n).H1 a) ((N.toModPow n).Hc r 2 b) =
      (T.toModPow n).Hc r 3 (P.cupC r a b) :=
  P.cupC_map r _ _ _ _ (P.modPow_apply n) a b

/-- Numerical consequences and perfection, packaged to cover both local
and global compact support. X• are ordinary degrees 0–2,
Y and Z the penultimate and ultimate degrees (1 and 2 locally,
2 and 3 globally). -/
structure Link (p : Nat.Primes) (X₀ X₁ X₂ Y Z : Type) {D : Type}
    [AddCommGroup X₀] [Module ℤ_[p] X₀]
    [AddCommGroup X₁] [Module ℤ_[p] X₁]
    [AddCommGroup X₂] [Module ℤ_[p] X₂]
    [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup Z] [Module ℤ_[p] Z]
    [AddCommGroup D] [Module ℤ_[p] D]
    (P : X₁ →ₗ[ℤ_[p]] Y →ₗ[ℤ_[p]] D) : Prop where
  surjective_left : Surjective P
  surjective_right : Surjective P.flip
  rank : Module.finrank ℤ_[p] Y = Module.finrank ℤ_[p] X₁
  rank_top : Module.finrank ℤ_[p] Z = Module.finrank ℤ_[p] X₀
  tors : alog p (Submodule.torsion ℤ_[p] Y) = alog p (Submodule.torsion ℤ_[p] X₂)
  tors_top : alog p (Submodule.torsion ℤ_[p] Z) = alog p (Submodule.torsion ℤ_[p] X₁)

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
