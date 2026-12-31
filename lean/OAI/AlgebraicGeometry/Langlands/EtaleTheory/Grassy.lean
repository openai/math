module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff.AffRaw
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Zariski acyclicity criterion on affines

The Zariski hypercohomology of any coefficient is computed sectionwise
on affines if the terms (or the cohomology) there admit module structures
compatible with localization.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

variable {R : Type} [CommRing R]

structure Grass
    (F : ∀ {A : Type} [CommRing A], (R →+* A) → Ab)
    (r : ∀ {A B : Type} [CommRing A] [CommRing B] (x : R →+* A) (u : A →+* B),
      F x →+ F (u.comp x)) where
  act {A : Type} [CommRing A] (x : R →+* A) : A →+* AddMonoid.End (F x)
  linear {A B : Type} [CommRing A] [CommRing B]
    (x : R →+* A) (u : A →+* B) (a m) :
    r x u (act x a m) = act _ (u a) (r x u m)
  loc {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (x : R →+* A) (a : A) [IsLocalization.Away a B] :
    (∀ m, ∃ (n : ℕ) (m' : F x),
      r x (algebraMap A B) m' = act _ (algebraMap A B a ^ n) m) ∧
    (∀ m, r x (algebraMap A B) m = 0 → ∃ n : ℕ, act x (a^n) m = 0)

def Psh.Grassy (F : Psh (spec R)) : Prop :=
  Nonempty (Grass (R:=R) (fun x ↦ F.val (sp x)) (fun x u ↦ F.r (sp x) (sp u)))

def Coeff.ZarGrass (F : Coeff (spec R)) : Prop :=
  ∀ {A : Type} [CommRing A] (x : R →+* A), ((F.unit zariski).app (sp x)).QI

abbrev AffCoeff.TermGrass (F : AffCoeff R) (i : ℕ) :=
  Grass (R:=R) (fun x ↦ (F.val x).X i) (fun x u ↦ (F.r x u).f i)
abbrev AffCoeff.HGrass (F : AffCoeff R) (i : ℕ) :=
  Grass (R:=R) (fun x ↦ (F.val x).H i) (fun x u ↦ (F.r x u).H i)

structure GrassyAPI : Prop where
  term {R : Type} [CommRing R] (F : Coeff (spec R)) :
    (∀ i, (F.term i).Grassy) → F.ZarGrass
  coh {R : Type} [CommRing R] (F : Coeff (spec R)) :
    (∀ i, (F.H i).Grassy) → F.ZarGrass
  affTerm {R : Type} [CommRing R] (F : AffCoeff R) :
    (∀ i, Nonempty (F.TermGrass i)) → F.extend.ZarGrass
  affCoh {R : Type} [CommRing R] (F : AffCoeff R) :
    (∀ i, Nonempty (F.HGrass i)) → F.extend.ZarGrass

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
