module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reductions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortExact

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Galois inputs to integral comparison

Integral finiteness and reduction sequences for ordinary Galois cohomology
at all ports. Ambient restriction, forgetting, exactness and reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb

open _root_.CategoryTheory CategoryTheory Limits Common SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {p : Nat.Primes}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair.fg {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A B C : ModuleCat.{0} R} [Module.Finite R A] [Module.Finite R C]
    {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g) : Module.Finite R B := by
  refine .of_exact (f := f.hom) (g := g.hom.rangeRestrict)
    (fun x => Subtype.ext_iff.trans (h.ex x)) ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨x,rfl⟩

lemma fg_fiber {R : Type} [CommRing R] [IsNoetherianRing R]
    {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B)
    (ha : ∀ i, Module.Finite R (A.homology i))
    (hb : ∀ i, Module.Finite R (B.homology i)) (i : ℤ) :
    Module.Finite R ((mappingFiber f).homology i) :=
  (mappingFiber.exact₁' f (i - 1) i (by omega)).fg

lemma fg_port {R : Type} [CommRing R] [IsNoetherianRing R]
    {ι : Type} [Finite ι] (T : Plumb ι (ModuleCat.{0} R))
    (hg : ∀ i, Module.Finite R (T.G.homology i))
    (hb : ∀ i, Module.Finite R (T.B.homology i))
    (hl : ∀ v i, Module.Finite R ((T.L v).homology i)) (x : Port ι) :
    ∀ i, Module.Finite R (((port _ x).obj T).homology i) := by
  have hd := fg_fiber T.arch hg hb
  have hp (i) : Module.Finite R (T.P.homology i) := by
    let e := (T.isoPH i ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv
    exact Module.Finite.equiv (M := ∀ v, (T.L v).homology i) e.symm
  cases x with
  | G => exact hg
  | B => exact hb
  | L v => exact hl v
  | D => exact hd
  | P => exact hp
  | C => exact fg_fiber _ hd hp

variable {S : Finset Nat.Primes} (r : Ref ℚ)

section
variable (M : CRep ℤ_[p] (GalS ℚ S))
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

lemma fg_gal (hp : p ∈ S) (x : Port S) (i : ℤ) :
    Module.Finite ℤ_[p] (((port _ x).obj ((gal S _ r).obj M)).homology i) :=
  fg_port ((gal S _ r).obj M) (M.fg_H_global hp) ((M.loc r (SPlace.arch S)).fg_H_local)
    (fun q => (M.loc r (SPlace.rat q q.prop)).fg_H_local) x i

lemma reduction_gal (x : Port S) (n : ℕ) :
    IsReduction n ((port _ x).map ((gal S _ r).map (M.toModPow n))) := by
  let f := (gal S _ r).map (p.val ^ n • 𝟙 M)
  let g := (gal S _ r).map (M.toModPow n)
  have e (x : Port S) :
      IsReduction n ((port _ x).map g) ↔ IsSES ((port _ x).map f) ((port _ x).map g) := by
    let F := gal S ℤ_[p] r ⋙ port _ x
    have : F.Additive := gal_port_additive _ _ _ _
    have w : (port _ x).map f = (p : ℤ_[p]) ^ n • 𝟙 (F.obj M) := by
      change F.map _ = _
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Functor.map_nsmul, F.map_id]
    rw [w]
    rfl
  exact (e x).mpr (ses_port f g ((e .G).mp (M.cochains_reduction n))
    ((e .B).mp ((M.loc r (SPlace.arch S)).cochains_reduction n))
    (fun q => (e (.L q)).mp ((M.loc r (SPlace.rat q q.prop)).cochains_reduction n)) x)

lemma finite_gal_modPow (hp : p ∈ S) (x : Port S) (n : ℕ) (i : ℤ) :
    Finite (((port _ x).obj ((gal S _ r).obj (M.modPow n))).homology i) :=
  letI := fg_gal r M hp x
  (reduction_gal r M x n).finite i

end

variable {R : Type} [CommRing R]

lemma quasi_at (v : Place ℚ) (M : CRep R (GalAbs v.Completion)) :
    QuasiIso (M.ambientRes (r.loc v)) :=
  M.ambientRes_quasiIso _ (r.loc_injective _)

lemma ses_at (v : Place ℚ) {M N P : CRep R (GalAbs v.Completion)}
    {f : M ⟶ N} {g : N ⟶ P} (h : CRep.StrictSES f g) :
    IsSES (f.ambient (r.loc v)) (g.ambient (r.loc v)) :=
  h.ambient _ (r.loc_injective _)

lemma quasi_ambientRes (M : CRep R (GalS ℚ S)) (x : Port S) :
    QuasiIso ((port _ x).map ((ambientRes S R r).app M)) :=
  quasiIso_port ((ambientRes S R r).app M) (by
    change QuasiIso (M.ambientRes (ContinuousMonoidHom.id _))
    infer_instance)
    (quasi_at r (SPlace.arch S) (M.loc r _))
    (fun q => quasi_at r (SPlace.rat q q.prop) (M.loc r _))
    x

lemma fg_ambient (M : CRep ℤ_[p] (GalS ℚ S))
    [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
    (hp : p ∈ S) (x : Port S) (i : ℤ) :
    Module.Finite ℤ_[p] (((port _ x).obj ((ambient S _ r).obj M)).homology i) :=
  letI := quasi_ambientRes r M x
  letI := fg_gal r M hp x i
  Module.Finite.equiv
    (asIso (homologyMap ((port _ x).map ((ambientRes S _ r).app M)) i)).toLinearEquiv.symm

section
variable {M N P : CRep R (GalS ℚ S)} {f : M ⟶ N} {g : N ⟶ P}
  (h : CRep.StrictSES f g)
include h

lemma ses_gal (x : Port S) :
    IsSES ((port _ x).map ((gal S R r).map f)) ((port _ x).map ((gal S R r).map g)) :=
  ses_port ((gal S R r).map f) ((gal S R r).map g) h.cochains ((h.loc r (SPlace.arch S)).cochains)
    (fun q => (h.loc r (SPlace.rat q q.prop)).cochains) x

lemma ses_ambient (x : Port S) :
    IsSES ((port _ x).map ((ambient S R r).map f)) ((port _ x).map ((ambient S R r).map g)) :=
  ses_port ((ambient S R r).map f) ((ambient S R r).map g)
    h.homogeneous (ses_at r (SPlace.arch S) (h.loc r _))
    (fun q => ses_at r (SPlace.rat q q.prop) (h.loc r _)) x

end

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]

section
variable (M : CRep R H) (ι : H →ₜ* G)

def liftAb : (CRep.forgetComplex R).obj (M.ambient ι) ⟶ M.ab.ambient ι :=
  Common.Nonneg.mkHom (fun h => (forgetAb R).map_isZero (CRep.ambient_isZero_neg h))
    (fun _ => 𝟙 _) (fun n => by
      change 𝟙 _ ≫ (M.ab.ambient ι).d n ↑(n+1) =
        (forgetAb R).map ((M.ambient ι).d n ↑(n+1)) ≫ 𝟙 _
      erw [CRep.ambient_d, CRep.ambient_d]
      rfl)

instance : IsIso (liftAb M ι) := by
  have h (i : ℤ) : IsIso ((liftAb M ι).f i) := by
    cases i with
    | ofNat n =>
      change IsIso (𝟙 _)
      infer_instance
    | negSucc n =>
      exact ((forgetAb R).map_isZero (CRep.ambient_isZero_neg (by omega))).isIso
        (CRep.ambient_isZero_neg (by omega)) _
  exact HomologicalComplex.Hom.isIso_of_components _

variable {M} {N : CRep R H}

lemma liftAb_nat (f : M ⟶ N) :
    (CRep.forgetComplex R).map (f.ambient ι) ≫ liftAb N ι =
      liftAb M ι ≫ f.ab.ambient ι :=
  Common.Nonneg.hom_ext (fun h => (forgetAb R).map_isZero (CRep.ambient_isZero_neg h))
    fun _ => rfl

end

section
variable (M : CRep R (GalS ℚ S))

abbrev ambientAb : (Plumb.map (forgetAb R)).obj ((ambient S R r).obj M) ⟶
    (ambient S ℤ r).obj M.ab where
  G := liftAb M _
  B := liftAb _ _
  L _ := liftAb _ _
  arch := Common.Nonneg.hom_ext
    (fun h => (forgetAb R).map_isZero (CRep.ambient_isZero_neg h)) fun _ => rfl
  fin _ := Common.Nonneg.hom_ext
    (fun h => (forgetAb R).map_isZero (CRep.ambient_isZero_neg h)) fun _ => rfl

end

lemma isIso_hom {I : Type} {A : Type*} [Category* A] [Abelian A]
    {X Y : Plumb I A} (f : X ⟶ Y)
    (hg : IsIso f.G) (hb : IsIso f.B) (hl : ∀ v, IsIso (f.L v)) : IsIso f :=
  ⟨⟨{ G := inv f.G
      B := inv f.B
      L := fun v => inv (f.L v)
      arch := by rw [← cancel_epi f.G, IsIso.hom_inv_id_assoc,
          f.arch_assoc, IsIso.hom_inv_id, Category.comp_id]
      fin := fun v => by rw [← cancel_epi f.G, IsIso.hom_inv_id_assoc,
          f.fin_assoc, IsIso.hom_inv_id, Category.comp_id] },
    hom_ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) (fun _ => IsIso.hom_inv_id _),
    hom_ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) (fun _ => IsIso.inv_hom_id _)⟩⟩

instance isIso_ambientAb (M : CRep R (GalS ℚ S)) : IsIso (ambientAb r M) := by
  refine isIso_hom _ ?_ ?_ (fun _ => ?_) <;> change IsIso (liftAb _ _) <;> infer_instance

section
variable (M : CRep ℤ_[p] H)
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]

lemma strict_reduction (n : ℕ) :
    CRep.StrictSES ((p : ℤ_[p]) ^ n • 𝟙 M) (M.toModPow n) :=
  letI := FGP.compact p M
  letI := FGP.t2Space p M
  .of_compact_discrete
    (smul_right_injective M (pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)))
    (M.toModPow_exact n) (M.toModPow_surjective n)

variable [IsTopologicalGroup H] [IsTopologicalGroup G] [CompactSpace H] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  (ι : H →ₜ* G)

abbrev ambientReductions (hi : Function.Injective ι) :
    Reductions (M.ambient ι) (M.modTower ⋙ CRep.ambientFunctor _ ι) where
  red n := (M.toModPow n).ambient ι
  isRed n := by
    let F := CRep.ambientFunctor ℤ_[p] ι
    have h : IsSES (F.map ((p : ℤ_[p]) ^ n • 𝟙 M)) ((M.toModPow n).ambient ι) :=
      (strict_reduction M n).ambient ι hi
    rw [F.map_smul, F.map_id] at h
    exact h
  comm u :=
    ((CRep.ambientFunctor ..).map_comp _ _).symm.trans (congrArg _ (M.toModPow_desc u.unop.le))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb
