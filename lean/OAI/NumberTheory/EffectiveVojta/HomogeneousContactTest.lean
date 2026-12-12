module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.ContactTest
import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization
import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Correctness of the homogeneous contact test

At a nonexcluded place the test uses primitive coordinates. For an
equation with nonzero value there, it also requires a unit value at
some integral coordinates. This forces the primitive scaling factor
to be integral, so the scaled equation still vanishes after reduction.

When the base field maps to the valuation ring, the guards pass
automatically. Specialization into the divisor gives vanishing after
reduction, and a point over the base field where a nonzero polynomial
does not vanish supplies the unit witness.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open ContactCode OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] {n : ℕ} {α : K} {b : Poly}

/-- Standard direction, one equation. -/
private theorem check_std [NumberField F] {r : K →+* F} {w : FinPlace F}
    {u : Fin n → F}
    (h : Check true (r α) (fun t => w.abv t ≤ 1) (List.ofFn u) b)
    {a : F} (ha : PrimitiveScale (w.valuation F) r (b.val α n) a) :
    w.valuation F (a * (b.val α n).eval₂ r u) < 1 := by
  rw [← Poly.eval_ofFn']
  by_cases hzero : b.eval (r α) (List.ofFn u) = 0
  · simp [hzero]
  obtain ⟨ws, hlen, hint, hunit⟩ := h.2 rfl hzero
  rw [List.length_ofFn] at hlen
  obtain ⟨v, rfl⟩ : ∃ v : Fin n → F, List.ofFn v = ws := by
    rw [← hlen]
    exact ⟨_, List.ofFn_get ws⟩
  have hint' := ha.eval_le_one (u := v) fun i =>
    (w.abv_le_one_iff _).mp (hint _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  rw [map_mul, ← Poly.eval_ofFn', unit_fin.mp hunit, mul_one] at hint'
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hint').trans_lt (maximal_fin.mp h.1)

private lemma integral (R : ValuationSubring F) (u : Fin n → R) :
    Integral (· ∈ R) (List.ofFn (R.subtype ∘ u)) := by
  intro _ ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact (u i).property

open IsLocalRing

/-- Valuation direction, one equation. -/
private theorem check_val [NumberField K] {R : ValuationSubring F}
    {g : K →+* R} {u : Fin n → R}
    (h : residue R ((b.val α n).eval₂ g u) = 0) :
    Check true ((R.subtype.comp g) α) (· ∈ R) (List.ofFn (R.subtype ∘ u)) b := by
  constructor
  · rw [Poly.eval_ofFn', ← MvPolynomial.eval₂_comp_left]
    exact maximal_residue.mpr h
  · intro _ hne
    rw [Poly.eval_ofFn'] at hne
    have hpoly : b.val α n ≠ 0 := by
      intro h0
      simp [h0] at hne
    have : ∃ v : Fin n → K, MvPolynomial.eval v (b.val α n) ≠ 0 := by
      by_contra! h
      exact hpoly (MvPolynomial.funext fun v => by rw [map_zero]; exact h v)
    obtain ⟨v, hv⟩ := this
    refine ⟨_, by simp, integral R (g ∘ v), ?_⟩
    rw [Poly.eval_ofFn', ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.eval₂_comp]
    exact unit_val.mpr ((isUnit_iff_ne_zero.mpr hv).map g)

variable [NumberField K] {D : Set X} {c : HomogContact π D} {p : Patch π} {C : ContactCode}

private theorem test_std [NumberField F] (h : c.Presented α p C)
    (x : X.pt F) (hx : x.support ∈ p.U) (w : FinPlace F)
    (ht : C.Test ((π.pt x).toRingHom α) (p.coord x) (fun t => w.abv t ≤ 1)) :
    c.hit x w := by
  obtain ⟨ho, flag, r, B, charts, hr, hB⟩ := h
  obtain ⟨pass, piece, mem, ys, hys, zs, hadj, hint, checks⟩ := ht
  rw [charts, List.mem_singleton] at mem
  subst piece
  rw [flag] at hadj checks
  obtain ⟨v, hv, rfl⟩ := (hr x hx).2 ys hys
  obtain ⟨t, ht, rfl, hone⟩ := hadj
  let t' := Units.mk0 t ht
  let u := t' • v
  have heq : (List.ofFn v).map (t * ·) = List.ofFn u := List.map_ofFn
  rw [heq] at hone hint checks
  refine ⟨pass.std ho, u, hv.unit_smul t', ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hone
    exact ⟨fun j => (w.abv_le_one_iff _).mp (hint _ (List.mem_ofFn.mpr ⟨j, rfl⟩)),
      i, by rw [hi, map_one]⟩
  · intro q hq hn
    obtain ⟨a, ha⟩ := exists_primitiveScale (w.valuation F) (π.pt x).toRingHom hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hB.symm ▸ hq)
    exact ⟨_, ha, check_std (checks b hb) ha⟩

private theorem test_val (h : c.Presented α p C)
    (x : X.pt F) (hx : x.support ∈ p.U) (R : ValuationSubring F)
    (y : X.pt R) (hy : y.map R.subtype = x) (hD : y.support ∈ D) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (fun t => t ∈ R) := by
  obtain ⟨-, flag, r, B, charts, hr, hB⟩ := h
  have heq : (π.pt x).toRingHom = R.subtype.comp (π.pt y).toRingHom := by
    rw [← hy, Scheme.pt.pt_map, Sp.toRingHom_map]
  constructor
  · rw [heq]
    exact pass_val (fun t => ((π.pt y).toRingHom t).property)
  obtain ⟨ws, hw⟩ := (hr x hx).1
  obtain ⟨v, hv, rfl⟩ := (hr x hx).2 ws hw
  obtain ⟨u, hu, i, hi⟩ := c.embedding.exists_rep_eq_one y
  refine ⟨(r, B), by simp [charts], _, hw, _, ?_, integral R u, ?_⟩
  · obtain ⟨a, ha⟩ := hv.exists_unit_smul (hy ▸ hu.map R.subtype)
    rw [flag]
    refine ⟨a, a.ne_zero, ?_, List.mem_ofFn.mpr ⟨i, by simp [hi]⟩⟩
    rw [List.map_ofFn, ← ha]
    rfl
  · intro b hb
    rw [flag, heq]
    apply check_val
    have hres := (c.cuts.2 _ _ (hu.map (residue R))).mp (by rwa [Scheme.pt.support_map])
    rw [Scheme.pt.pt_map, Sp.toRingHom_map] at hres
    rw [MvPolynomial.eval₂_comp_left]
    apply hres
    rw [← hB]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩

theorem Presented.testCorrect (h : c.Presented α p C) :
    TestCorrect π D c.hit α p C where
  std := test_std h
  val := test_val h

end HomogContact

end OAI.NumberTheory.EffectiveVojta
