module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Generic
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Recurrence
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import Mathlib.RingTheory.Valuation.LocalSubring
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Valuations to control infinitely many coefficients
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Filter AG Mahler

variable {D : Type} (p : D → SpecPlace)

/-- If coefficients from K are individually eventually in the valuation
rings, then these rings also absorb algebraic numbers over K. -/
lemma absorbs_places {l : Filter D} {K : IntermediateField qbar ℂ}
    (h : ∀ z ∈ K, ∀ᶠ y in l, z ∈ (p y).dom) :
    Absorbs K (map (fun y => (p y).dom.toSubring) l) := by
  intro z hz
  obtain ⟨f,mon,e⟩ := hz.isIntegral
  let g := f.map (algebraMap K ℂ)
  have c (n) : g.coeff n ∈ K := by
    rw [Polynomial.coeff_map]; exact (f.coeff n).property
  have a : ∀ᶠ y in l, ∀ n ∈ g.support, g.coeff n ∈ (p y).dom :=
    (eventually_all_finite g.support.finite_toSet).mpr (fun _ _ => h _ (c _))
  apply eventually_map.mpr
  filter_upwards [a] with y hy
  have : g ∈ Polynomial.lifts (algebraMap (p y).dom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases m : g.coeff n ≠ 0
    · exact ⟨⟨_,hy _ (Polynomial.mem_support_iff.mpr m)⟩,rfl⟩
    · exact ⟨0,by simp [not_ne_iff.mp m]⟩
  obtain ⟨u,eu,-,um⟩ := Polynomial.lifts_and_degree_eq_and_monic this (mon.map _)
  have integ : IsIntegral (p y).dom z :=
    ⟨u,um,by rw [← Polynomial.eval_map,eu]; exact (Polynomial.eval_map ..).trans e⟩
  obtain ⟨w,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp integ
  exact w.property

variable {X ι : Type} [Var X] [QForm X] [Finite ι]

open MvPolynomial

lemma absorbs_chart (u : D → X) {v : X → ι → ℂ} (vQ : QMorph v)
    (inj : Function.Injective v) (x : D)
    (h : ∀ y (a : MvPolynomial ι qbar),
      (p y).Maps (aeval (v (u x)) a) (aeval (v (u y)) a)) :
    Absorbs (fld (u x))
      (map (fun y => (p y).dom.toSubring) (comap u (qnhds (u x)))) := by
  apply absorbs_places
  intro z hz
  rw [← vQ.fld_eq inj, fld_vec, IntermediateField.mem_adjoin_range_iff] at hz
  obtain ⟨a,b,rfl⟩ := hz
  by_cases n : aeval (v (u x)) b = 0
  · simp [n]
  have q := QMorph.aeval vQ.apply b
  have e : ∀ᶠ y in comap u (qnhds (u x)), aeval (v (u y)) b ≠ 0 :=
    (tendsto_comap (f:=u)).eventually
      (show ∀ᶠ y in qnhds (u x), aeval (v y) b ≠ 0 from
        q.morph.zo_nz.mem_qnhds q.defined_nz n)
  filter_upwards [e] with y ny
  rw [div_eq_mul_inv]
  exact ((h y a).mul ((h y b).inv ny)).mem

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
