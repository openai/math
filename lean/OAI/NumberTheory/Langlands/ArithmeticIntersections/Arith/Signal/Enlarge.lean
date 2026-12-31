module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Inverse enlargement
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal

open  ArithmeticIntersections ArithmeticIntersections FundamentalCurve FundamentalCurve Forms Trop CategoryTheory Filter Topology
open scoped Ac Ac

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}

/-- Invert then take image. -/
public theorem enlargeAction {X : R.Bundle} [(X.meter s).Regular]
    {ρ : A →ₐ[k] X.End s} (hr : (X.meter s).Rational ρ) :
    ∃ (B : CommAlgCat.{0} k) (σ : B →ₐ[k] X.End s) (f : A ⟶ B),
      σ.comp f.hom = ρ ∧ (X.meter s).Rational σ ∧ Function.Injective σ ∧
      (∀ b, IsUnit (σ b) → IsUnit b) ∧
      ∀ b : B, ∃ c d : A, IsUnit (f d) ∧ b * f d = f c := by
  let r := Reading.fixed ρ
  let p := r.localize.eval 0
  let : CommRing p.range := {
    (inferInstance : Ring p.range) with
    mul_comm := by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      exact Subtype.ext ((map_mul p a b).symm.trans ((congrArg p (mul_comm ..)).trans
        (map_mul p b a))) }
  let i := p.rangeRestrict
  refine ⟨CommAlgCat.of _ p.range, p.range.val, CommAlgCat.ofHom (i.comp r.inc),
    AlgHom.ext (r.localize_inc _), ?_, Subtype.val_injective, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact (Reading.ok_fixed hr).localize.rat 0 x

  · rintro ⟨_, x, rfl⟩ h
    exact (r.localize_denom.mp (fun _ => h)).map i
  · rintro ⟨_, x, rfl⟩
    obtain ⟨⟨c, d⟩, e⟩ := IsLocalization.surj r.denom x
    refine ⟨c, d, ((r.inc_isUnit_iff _).mpr d.property).map i, ?_⟩
    exact (map_mul i x (r.inc d)).symm.trans (congrArg i e)

public theorem Good.enlarge {x : Signal s A} [x.meter.Regular] (hx : x.Good) :
    ∃ (B : CommAlgCat.{0} k) (y : Signal s B) (f : A ⟶ B),
      y.comp f = x ∧ y.Good ∧ Function.Injective y.act ∧ y.Inversive ∧
      ∀ b : B, ∃ c d : A, IsUnit (f d) ∧ b * f d = f c := by
  obtain ⟨B, σ, f, e, hr, hi, h, g⟩ := enlargeAction hx.rat
  exact ⟨B, ⟨x.carrier, σ⟩, f, congrArg (Signal.mk x.carrier) e, ⟨hx.pos, hr⟩, hi, h, g⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
