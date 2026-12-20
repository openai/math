module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Affine
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.PointClosed
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Lift
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-! Schematic density of the finite chart via the regular lifting property. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space
open scoped nonZeroDivisors

variable {E : Curve} {A : Type} [CommRing A] {R : LR A}

/-- Regular lifting property for z with arbitrary spectator parameters. -/
theorem reg_lift (P : E.X A R) :
    ∃ (S : LR A) (i : R →ₐ[A] S) (g : S →ₐ[A] R) (Q : E.X A S),
      IsLocalHom g ∧ g.comp i = .id A R ∧ (E.X A).mapOne g Q = P ∧ Q.z ∈ S⁰ := by
  obtain ⟨B,_,_,i,g,Q,hg,he,hq,hz⟩ := Proj.regular_lift P
  let := (i.comp (algebraMap A R)).toAlgebra
  have hei := DFunLike.congr_fun he
  refine ⟨LR.of A B, ⟨i, fun _ => rfl⟩,
    ⟨g, fun a => DFunLike.congr_fun he (algebraMap A R a)⟩, Q,
    ⟨fun b => hg.map_nonunit b⟩, AlgHom.ext hei, hq,hz⟩

private theorem test_regular {z : R} (hz : z ∈ R⁰) (r : R)
    (h : ∀ (S : LR A) (f : R →ₐ[A] S), IsUnit (f z) → f r = 0) : r = 0 := by
  let B := Localization.Away z
  apply IsLocalization.injective B (Submonoid.powers_le.mpr hz)
  apply Spec.coord_injective R B
  refine Fn.ext _ _ fun {T} f => ?_
  rw [Spec.coord_apply, Spec.coord_apply, map_zero, map_zero]
  let S := T.restrict (algebraMap A R)
  have he := f.commutes
  rw [he]
  apply h S (R.up T)
  exact (he z) ▸ (IsLocalization.Away.algebraMap_isUnit z).map f

variable {Z : (E.X A).Sub}

/-- Finite chart detects containment in any pointwise closed subfunctor. -/
theorem of_finiteSub (hc : Z.PointClosed) (h : E.finiteSub A ≤ Z)
    (P : E.X A R) : Z P := by
  obtain ⟨S,_,g,Q,_,_,rfl,hz⟩ := reg_lift P
  suffices hq : Z Q from Z.map_mem (.one g) (fun _ => hq)
  apply hc.detect
  intro r hr
  apply test_regular hz
  intro T f hf
  apply hr T f
  apply h
  rw [finiteSub_apply, mapOne_X]
  change IsUnit (f.toRingHom Q.z) at hf
  rw [Q.map_z] at hf
  exact isUnit_of_mul_isUnit_left hf

theorem of_chart (hc : Z.PointClosed)
    (h : ∀ {S} (f : Spec A (E.Coord A) S), Z (E.chart A f)) (P : E.X A R) : Z P := by
  refine of_finiteSub hc ?_ P
  intro S Q hq
  obtain ⟨f,rfl⟩ := chart_surj Q hq
  apply h

theorem eq_of_chart {L : Line (E.X A)} {s t : (E.X A).Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : (E.chart A).comap s = (E.chart A).comap t) :
    s = t := by
  apply sub_eq_zero.mp
  apply Fn.ext
  intro R P
  apply of_chart (Line.pointClosed_V (L.sects.sub_mem hs ht))
  intro S f
  change ((E.chart A).comap (s-t)) f = 0
  rw [map_sub,h,sub_self]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
