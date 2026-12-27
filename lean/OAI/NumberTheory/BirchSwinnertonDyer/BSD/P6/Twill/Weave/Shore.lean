module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Local projections and block decomposition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Twill
namespace Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {ρ : RepMat Γ I ℤ}
local notation "Ω" => AlgebraicClosure ℚ
local notation "K" => ℚ_[p]
variable (w : Weave E A ρ)

open scoped LocalNorm

section

variable {M : Type} [NontriviallyNormedField M] [LocalFld M]

/-- Split the projection array over a local field. -/
structure Shore (emb : Ω →+* AlgebraicClosure M) where
  u : I → A.HomOver E.toGS M
  projects (i) : (w.proj i).mapOver emb.toRatAlgHom =
    (u i).extendOver (AlgebraicClosure M)

lemma shore (emb : Ω →+* AlgebraicClosure M)
    (h : ∀ σ, ρ ((GalAbs.ratRest emb σ)⁻¹) = 1) : Nonempty (w.Shore emb) := by
  have aux i := GS.hom_descent_extendOver M ((w.proj i).mapOver emb.toRatAlgHom) (by
    intro σ
    let g := GalAbs.ratRest emb σ
    have e : (σ.restrictScalars ℚ).toAlgHom.comp emb.toRatAlgHom =
        emb.toRatAlgHom.comp g.toAlgHom :=
      AlgHom.ext fun x => (GalAbs.restrict_apply emb.toRatAlgHom σ x).symm
    rw [GS.NatHom.gal,GS.NatHom.mapOver_mapOver,e,← GS.NatHom.mapOver_mapOver,
      ← GS.NatHom.gal,w.descent,h σ,one_act])
  choose u hu using aux
  exact ⟨⟨u,fun i => (hu i).symm⟩⟩

end

-- Use local-field instance to determine rational algebra, topology etc.,
-- to help conversion checking when specializing.
abbrev Bay (G : GS ℚ) (M : Type) [NontriviallyNormedField M] [LocalFld M] : Type :=
  G.boundedOver M

variable {w}

namespace Shore

variable (b : Basis I ℚ A.Lie)

section extend

variable {M : Type} [NontriviallyNormedField M] [LocalFld M] [NormedAlgebra ℚ_[p] M]
variable (M)

structure Extends (x : A.boundedOver K) (y : Bay A.toGS M) : Prop where
  point : y.val = A.extend K M x.val
  lie : A.padicLogOver M y = A.lieExtendOver K M (A.padicLogOver K x)

-- Compare [`goBound` and `exists_extended`](../../../Common/KummerGeo.lean).
lemma extends_log (x : A.boundedOver K) : ∃ y, Extends M x y := by
  let i := algebraMap K M
  have aux {g : ℚ →+* M} (e : i.comp (algebraMap ℚ K) = g) :
      ∃ y : (A.toGS.bc g).bounded, y.val = A.map i e x.val ∧
        (A.toGS.bc g).padicLog y = A.lieMap i e (A.padicLogOver K x) := by
    subst g
    exact ⟨_,rfl,(A.toGS.bc (algebraMap ℚ K)).padicLog_boundedBaseChange i
      (continuous_algebraMap K M) x⟩
  obtain ⟨y,v,t⟩ := aux (IsScalarTower.algebraMap_eq ℚ K M).symm
  exact ⟨y,v,t⟩

variable {M}
variable {emb : AlgebraicClosure ℚ →+* AlgebraicClosure M}
variable (t : w.Shore emb)

abbrev pt (i : I) (y : Bay A.toGS M) : Bay E.toGS M :=
  (t.u i).bounded y

omit [NormedAlgebra ℚ_[p] M] in
lemma row_proj (i) (a : I) :
    algebraMap M _ (row b (t.u i) 0 a) = emb (w.silk b i a) := by
  have r := congrArg (row b) (t.projects i)
  rw [row_map, GS.NatHom.extendOver,row_map] at r
  exact congrArg (fun m => m 0 a) r.symm

end extend

end Shore
end Weave
end BSD.P6.Twill

namespace BSD.P6.Twill
namespace Weave

open Common _root_.CategoryTheory CategoryTheory CRep

/-! First some elementary bookkeeping for decomposing cup along blocks. -/

section

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V W T : CRep R G}

def ClassOf (a : T.H 2) (f : (Fin 2 → G) → T) :=
  ∃ (z : T.cochains.X 2) (hz : T.cochains.d 2 (2+1) z = 0),
    a = T.cochains.cls 2 z hz ∧ ∀ σ, z σ = f σ

namespace ClassOf

variable {a b : T.H 2} {f g : (Fin 2 → G) → T}

lemma unique (h : ClassOf a f) (k : ClassOf b g) (e : ∀ σ, f σ = g σ) : a = b := by
  obtain ⟨_,_,rfl,t⟩ := h
  obtain ⟨_,_,rfl,u⟩ := k
  apply CochainComplex.cls_congr
  ext; rw [t,u,e]

lemma add (h : ClassOf a f) (k : ClassOf b g) : ClassOf (a+b) (f+g) := by
  obtain ⟨_,_,rfl,t⟩ := h
  obtain ⟨_,_,rfl,u⟩ := k
  rw [← CochainComplex.cls_add]
  exact ⟨_,_,rfl,fun σ => congrArg₂ (·+·) (t σ) (u σ)⟩

lemma sum {I : Type} {a : I → T.H 2} {f : I → (Fin 2 → G) → T}
    (h : ∀ i, ClassOf (a i) (f i)) (s : Finset I) :
    ClassOf (∑ i ∈ s, a i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,← T.cochains.cls_zero]
    exact ⟨_,_,rfl,fun _ => rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma smul (h : ClassOf a f) (d : R) : ClassOf (d • a) (d • f) := by
  obtain ⟨_,_,rfl,t⟩ := h
  rw [← CochainComplex.cls_smul]
  exact ⟨_,_,rfl,fun σ => congrArg (d • ·) (t σ)⟩

lemma cup (P : Pair V V T) (x y : V.Z1) :
    ClassOf (P.cup (H1.mk x) (H1.mk y))
      (fun σ => P.map (x (σ 0)) (V.ρ (σ 0) (y (σ 1)))) :=
  ⟨_,_,P.cup_mk x y,fun _ => rfl⟩

end ClassOf

/-- If the pairing decomposes, so does its cup. -/
lemma decompose {I : Type} [Fintype I] (P : Pair V V T) (Q : Pair W W T)
    (f : I → (V ⟶ W)) (d : I → I → R)
    (eq : ∀ x y, P.map x y = ∑ i, ∑ k, d i k • Q.map (f i x) (f k y))
    (x y : V.H1) :
    P.cup x y = ∑ i, ∑ k, d i k • Q.cup ((f i).H1 x) ((f k).H1 y) := by
  cases x; cases y; rename_i x y
  simp_rw [Hom.H1_mk]
  refine (ClassOf.cup P x y).unique
    (ClassOf.sum (fun i => ClassOf.sum (fun k => (ClassOf.cup Q _ _).smul (d i k)) _) _) ?_
  intro σ
  simp only [Finset.sum_apply, Pi.smul_apply, Hom.Z1_apply]
  simp_rw [← Hom.comm]; exact eq ..

end

open CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {ρ : RepMat Γ I ℤ}
local notation "R" => ℤ_[p]
variable (w : Weave E A ρ)

section
namespace Shore

variable {M : Type} [NontriviallyNormedField M] [LocalFld M]
    {emb : AlgebraicClosure ℚ →+* AlgebraicClosure M}

variable {w} (t : w.Shore emb) (p)

def project (i : I) : (A.cof.over p emb).toCRep ⟶ (E.cof.over p emb).toCRep :=
  ((w.proj i).geoMat_equivariant p emb.toRatAlgHom (t.u i) (t.projects i)).hom

lemma project_apply (i x a) :
    (t.project p i) x a = w.frame R x (i,a) := rfl

lemma project_square (i) :
    t.project p i ≫ (E.tpCofIsoOver p emb.toRatAlgHom).hom =
      (A.tpCofIsoOver p emb.toRatAlgHom).hom ≫ (t.u i).onTpRep p :=
  (w.proj i).tpCofIsoOver_sq p emb.toRatAlgHom (t.u i) (t.projects i)

lemma project_kummer (i) (x : Bay A.toGS M) :
    (t.project p i).H1 (A.kummerCofZ p emb x.val) =
      E.kummerCofZ p emb (t.pt i x).val := by
  apply (h1Congr (E.tpCofIsoOver p emb.toRatAlgHom)).injective
  rw [E.tpCof_kummerCofZ,h1Congr_apply,← LinearMap.comp_apply,← Hom.H1_comp,
    t.project_square, Hom.H1_comp,LinearMap.comp_apply,← h1Congr_apply,A.tpCof_kummerCofZ,
    GS.kummer_natural]
  rfl

omit [DecidableEq I] in
lemma kron_dot {S : Type} [CommRing S] {J : Type} [Fintype J]
    (D : Matrix I I S) (B : Matrix J J S) (x y : I × J → S) :
    x ⬝ᵥ (kronecker D B *ᵥ y) =
      ∑ i, ∑ k, D i k * ((fun a => x (i,a)) ⬝ᵥ (B *ᵥ fun a => y (k,a))) := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker,kroneckerMap_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

end Shore
end

end Weave
end BSD.P6.Twill

end OAI.NumberTheory.BirchSwinnertonDyer
