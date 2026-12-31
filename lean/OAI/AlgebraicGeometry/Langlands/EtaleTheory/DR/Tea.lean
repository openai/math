module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Dots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.BaseChange
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot

/-! # Affine augmentation qi via Grassy -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open NumberTheory.Langlands
open Forms

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

lemma loc [Algebra A B] {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module B N] {f : M →ₛₗ[algebraMap A B] N} (a : A) [IsLocalization.Away a B]
    (h : IsBC f) :
    (∀ y, ∃ (n : ℕ) (x : M), f x = algebraMap A B a ^ n • y) ∧
    (∀ x, f x = 0 → ∃ n : ℕ, a^n • x = 0) := by
  let := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_algebraMap_smul fun _ _ => rfl
  have := (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) B _).mpr (isBC_iff.mp h)
  constructor
  · intro y
    obtain ⟨⟨x,_,n,rfl⟩,e⟩ := IsLocalizedModule.surj (Submonoid.powers a) (ofSL f) y
    exact ⟨n,x, by rw [← map_pow]; exact e.symm⟩
  · intro x hx
    obtain ⟨⟨_,n,rfl⟩,e⟩ := IsLocalizedModule.exists_of_eq (S:=Submonoid.powers a)
      (show ofSL f x = ofSL f 0 by rw [map_zero]; exact hx)
    rw [smul_zero] at e
    exact ⟨n,e⟩

def actor (I) (f : R →+* A) (i) : A →+* AddMonoid.End (piece I f i) :=
  Module.toAddMonoidEnd _ (ULift.{1} (term I f i))

lemma actor_val (I) (f : R →+* A) (i a x) : val (actor I f i a x) = a • val x := rfl

def grass (I) (R : Type) [CommRing R] (i) : (omega I R).TermGrass i where
  act f := actor I f i
  linear _ _ _ _ := val_inj (by rw [val_r, actor_val, actor_val, val_r, map_form_smul])
  loc {A B _ _ _} f a _ := by
    have h := loc a <| bc_grade (bc_formallyEtale (allows_r f (algebraMap A B)) (fun _ => rfl)
      (RingHom.formallyEtale_algebraMap.mpr (.of_isLocalization (Submonoid.powers a)))) i
    constructor
    · intro y
      by_cases hy : y = 0
      · subst y; exact ⟨0,0,by rw [map_zero,map_zero]⟩
      obtain ⟨n,x,e⟩ := h.1 ⟨_,graded y⟩
      obtain ⟨z,hz⟩ := range_val (active hy).1 (active hy).2 _ x.property
      refine ⟨n,z,val_inj ?_⟩
      rw [val_r, hz, actor_val]
      exact congrArg Subtype.val e
    · intro x hx
      obtain ⟨n,e⟩ := h.2 ⟨_,graded x⟩ (Subtype.ext ((val_r _ x).symm.trans (by rw [hx]; rfl)))
      have E := congrArg Subtype.val e
      exact ⟨n,val_inj E⟩

open _root_.CategoryTheory AG

lemma preserve {X Y Z : Spc} {M N : Coeff X} (t : M.Hom N) (f : Y ⟶ X) (g : Z ⟶ Y)
    [IsIso g] (h : (t.app (g ≫ f)).QI) : (t.app f).QI := by
  have iso (P : Coeff X) : (P.r f g).QI :=
    (P.r f g).qi_of_bijective (P.res_bijective g rfl)
  refine (iso N).of_comp ?_
  convert h.comp (iso M) using 1
  ext i x
  exact t.natural f g i x

lemma unit_qi {F : Coeff (spec R)} (h : F.ZarGrass) {X : Spc} (f : X ⟶ spec R)
    (a : IsAffine X) : ((F.unit zariski).app f).QI := by
  obtain ⟨p⟩ := Plot.exists_of a
  apply preserve _ _ p.x
  rw [← AffCoeff.sp_ring (p.x ≫ f)]
  exact h _

public lemma entree (g : GrassyAPI) : Entree where
  affine {K _} I {X} h := unit_qi (F:=forms I K)
    (g.affTerm (omega I K) (fun i => ⟨grass I K i⟩)) X.hom h
  binary I := Dots.binary I

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
