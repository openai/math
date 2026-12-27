module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Web
public import OAI.NumberTheory.BirchSwinnertonDyer.Represent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.ArithLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.FieldSection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web.WebCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# Arithmetic representability

Build local sections. After passing to the total diagram over an étale
neighborhood, we only need construct sections over the field; there,
continuity gives them.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Common CategoryTheory Filter

variable {R : Type} [CommRing R]
  {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

private lemma coherent (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [GalTag A] :
    Coherent (D.web w A) where
  trans r σ τ ν x := D.gal_gal r σ τ ν A x
  extend r i σ τ x := DFunLike.congr_fun (D.gal_extend r i σ τ A) x

private lemma cast (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A] (σ τ : R →+* ℂ) (e : σ = τ) (x) :
    ∃ h : D.Close τ σ, h.atId.B A x = (D.web w A).cast e x := by
  subst τ
  let h := Dia.Close.refl D σ
  refine ⟨h,?_⟩
  have : h.atId = (D.pt σ).id := by
    simp [Dia.Close.atId,Dia.Close.ptHom,Dia.Hom.pt]
    rfl
  rw [this,Dia.Hom.B,Dia.Hom.ev_id]
  rfl

private lemma field (D : Dia (QP k)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A] (b : k →+* ℂ)
    (x : (D.pt b).B A) :
    (D.web w A).Extends (b := b) x := by
  obtain ⟨σ,rfl⟩ := prolong (K := AlgebraicClosure k) b
  apply field_extends (coherent ..)
  classical
  by_contra! bad
  choose τ e hτ ne using fun (s : Finset (AlgebraicClosure k)) => bad s s.finite_toSet
  let r := algebraMap k (AlgebraicClosure k)
  have hg (x) : ∀ᶠ s in atTop, τ s x = σ x :=
    (eventually_ge_atTop ({x} : Finset (AlgebraicClosure k))).mono
      fun s hs => (hτ s (hs (Finset.mem_singleton_self _))).symm
  obtain ⟨s,hs⟩ := (D.eventually_gal_close r σ A τ hg).exists
  obtain ⟨h,hh⟩ := cast D w A _ _ (e s) x
  exact ne s ((hs h x).trans hh)

private lemma extends_congr {W V : Web R} {b : R →+* ℂ} {x : W.F b} {y : V.F b}
    (h : W = V) (e : HEq x y) :
    W.Extends (b := b) x ↔ V.Extends (b := b) y := by cases h; cases e; rfl

private lemma bc_extends (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A]
    {S : Type} [CommRing S] (a : R →+* S) (b : S →+* ℂ) (y : ((D.bc a).pt b).B A) :
    ((D.bc a).web (w.bc a) A).Extends (b := b) y ↔
    ((D.web w A).bc a).Extends (b := b) y :=
  extends_congr (D.web_bc w A a) .rfl

private lemma from_total
    (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A] (a : k →+* R) (ha : a.Smooth)
    (b : R →+* ℂ) (y) :
    (D.web w A).Extends (b := b) (((D.restrictIncl a ha).pt b).B A y) := by
  have w' : (D.restrict a ha).Woven := fun _ => QP.woven_of_isAlgebraic _
  have h := extends_bc (W := (D.restrict a ha).web w' A) a b y (field _ w' A _ y)
  exact ((bc_extends _ w' A a b y).mpr h).map ((D.restrictIncl a ha).web w (w'.bc a) A)

private lemma finite (D : Dia (QP R)) (b : R →+* ℂ)
    (A : Type) [CommRing A] [Finite A] : Finite ((D.pt b).B A) := by
  exact (Et.ft D b).finite_type A

theorem rep (D : Dia (QP R)) (w : D.Woven)
    (A : Type) [CommRing A] [Finite A]
    (a : k →+* R) (ha : a.Smooth) : (D.web w A).Representable := by
  apply Web.representable_of_goodAt (.mk a ha)
  intro b
  refine ⟨finite D b A,fun x => lift_induction (K := AlgebraicClosure k) ha w
    (fun i r => finite (.of (D.X i)) r A)
    (fun r x => (D.web w A).Extends (b := r) x) ?_ x⟩
  intro F _ S _ i hi a' ha' t y
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ k F
  exact Web.Extends.of_bc hi t rfl (
    (bc_extends D w A i t _).mp
      (from_total (D.bc i) (w.bc i) A a' ha' t y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
