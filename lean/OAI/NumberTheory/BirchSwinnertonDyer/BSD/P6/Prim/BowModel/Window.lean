module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart

/-!
# Vertical `x−x(h)` over a Weierstrass curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace BowModel

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Cubic

variable {K : Type} [Field K] {V : WeierstrassCurve K} [V.IsElliptic]
variable {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T} {n : ℕ}
variable {P : (grp V).pt f}

open AlgebraicGeometry in
private lemma affine (h : Avoid n P) : ∃ a b e, P = aff V f a b e := by
  apply (Plane.xy_contains V P).mp
  rintro _ ⟨x,rfl⟩
  let X := Spec (.of S)
  let i : S →+* X.residueField x := spPreimage (X.fromSpecResidueField x)
  have hi := (aff_or_zero V _ ((grp V).map i rfl P)).resolve_right
    (fun e => h i (by rw [e, smul_zero]))
  have hi := (Plane.xy_contains V ((space V).map i rfl P)).mpr hi
  erw [Sch.AffChart.contains_iff, Sch.support, Sch.probe_map, Scheme.Hom.comp_apply,
    show spMap i = _ from spMap_spPreimage _, Scheme.fromSpecResidueField_apply] at hi
  exact hi

private def ax (P : (grp V).pt f) (h : Avoid n P) := (affine h).choose

private lemma ax_eq (h : Avoid n P) {a b e} (he : P = aff V f a b e) : ax P h = a := by
  obtain ⟨_,_,hh⟩ := (affine h).choose_spec
  exact ((aff_eq_aff _).mp (hh.symm.trans he)).1

private lemma ax_map (h : Avoid n P) (i : S →+* T) (hi : i.comp f = g) :
    i (ax P h) = ax _ (h.map i hi) := by
  obtain ⟨_,_,_,rfl⟩ := affine h
  exact (congrArg i (ax_eq _ rfl)).trans (ax_eq _ (map_aff ..)).symm

private lemma ax_field {L : Type} [Field L] {i : K →+* L} (Q : (grp V).pt i) (h : Avoid n Q) :
    ax Q h = x Q := by
  obtain ⟨_,_,_,rfl⟩ := affine h
  exact (ax_eq _ rfl).trans (x_aff ..).symm

variable {F : Type} [Field F] [Algebra K F]

private lemma unit {φ : F →+* S} {P : (grp V).pt (φ.comp (algebraMap K F))}
    (h : Avoid n P) {Q : (grp V).pts F}
    (hq : Q ≠ 0) (hn : n • Q = 0) : IsUnit (ax P h - φ (x Q)) := by
  by_contra hu
  obtain ⟨I,hI,hx⟩ := exists_max_ideal_of_mem_nonunits hu
  let := Ideal.Quotient.field I
  let i := Ideal.Quotient.mk I
  let j := i.comp φ
  have eq : x ((grp V).map i rfl P) = x ((grp V).map j rfl Q) := by
    rw [← ax_field _ (h.map _ _), ← ax_map, x_map]
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [map_sub, sub_eq_zero] at this
    exact this
  have zp : (grp V).map i rfl P ≠ 0 := fun e => h i (by rw [e, smul_zero])
  have zq : (grp V).map j rfl Q ≠ 0 := by
    obtain ⟨_,_,_,rfl⟩ := (aff_or_zero V _ Q).resolve_right hq
    rw [map_aff]
    apply aff_ne_zero
  apply h i
  have e : (grp V).map i rfl P = _ ∨ (grp V).map i rfl P = - (grp V).map j rfl Q :=
    (x_eq_iff zp zq).mp eq
  have hz : n • (grp V).map j rfl Q = 0 :=
    (map_nsmul ((grp V).map j rfl) n Q).symm.trans (hn ▸ map_zero _)
  rcases e with e|e
  · rw [e]; exact hz
  · rw [e, smul_neg]; exact neg_eq_zero.mpr hz

variable {R : Type} [CommRing R] [Algebra R F] {G : GS R}
    (m : G.bc (algebraMap R F) ≅ (grp V).bc (algebraMap K F)) {Q : (grp V).pts F}

private lemma avoid {f : F →+* S} {x : G.pt (f.comp (algebraMap R F))} (hx : Avoid n x) :
    Avoid (G := grp V) n (m.hom.app f x) := by
  change Avoid n (m.hom.app f x)
  intro k _ i h
  rw [← m.hom.naturality, ← map_nsmul] at h
  apply hx i
  exact (GS.isoPt m (i.comp f)).injective (h.trans (map_zero _).symm)

@[no_expose] def window (hq : Q ≠ 0) (hn : n • Q = 0) : GenericUnit F G n where
  val f _ hx := (unit (avoid m hx) hq hn).unit
  nat f X hx i g hi := by
    rw [IsUnit.unit_spec, IsUnit.unit_spec, map_sub]
    subst g
    rw [ax_map _ _ rfl]
    congr 2
    exact (m.hom.naturality i rfl X).symm

theorem window_field (hq : Q ≠ 0) (hn : n • Q = 0)
    {L : Type} [Field L] (i : F →+* L) (b) (hb) :
    ((window m hq hn).val i b hb).val =
      x (m.hom.app i b) - i (x Q) := by
  exact congrArg (· - _) (ax_field _ (avoid m hb))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel
