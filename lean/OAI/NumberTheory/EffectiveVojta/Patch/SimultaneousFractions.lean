module

public import OAI.NumberTheory.EffectiveVojta.AffinePatch

/-!
# Simultaneous fractions

For local presentations. Near a point of an affine patch, finitely many
regular functions are represented with a common denominator, a polynomial
defining an arbitrarily small basic open.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {R : Type} [CommRing R] {X : Scheme.{0}} {π : X ⟶ Sp R}
variable {ι : Type*} [Finite ι]

theorem exists_fraction_eventually (c : Patch π) {x : X} (hx : x ∈ c.U)
    (s : ι → X.Raw) (hs : ∀ i, X.RegAt x (s i)) :
    ∃ (p : ι → MvPolynomial (Fin c.n) R) (q : MvPolynomial (Fin c.n) R), ∀ᶠ y in 𝓝 x,
      IsUnit (c.eval q y) ∧ ∀ i, c.eval q y * s i y = c.eval (p i) y := by
  classical
  let := Fintype.ofFinite ι
  choose p q h using fun i =>
    c.chart.exists_eval_fraction_eventually hx (s i) (hs i)
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, q j) * p i, ∏ i, q i, ?_⟩
  filter_upwards [eventually_all.mpr h] with y hy
  constructor
  · rw [map_prod, Finset.prod_apply, IsUnit.prod_univ_iff]
    exact fun i => (hy i).1
  · intro i
    rw [← Finset.prod_erase_mul _ q (Finset.mem_univ i), map_mul, map_mul,
      Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_comm _ (s i y), (hy i).2]

theorem exists_fraction (c : Patch π) {x : X} (hx : x ∈ c.U)
    (s : ι → X.Raw) (hs : ∀ i, X.RegAt x (s i))
    (P : X → Prop) (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (q : MvPolynomial (Fin c.n) R) (p : ι → MvPolynomial (Fin c.n) R),
      IsUnit (c.eval q x) ∧
      ∀ y ∈ c.U, IsUnit (c.eval q y) →
        P y ∧ ∀ i, c.eval q y * s i y = c.eval (p i) y := by
  obtain ⟨p, q, h⟩ := c.exists_fraction_eventually hx s hs
  obtain ⟨V, hV, hopen, hxV⟩ := mem_nhds_iff.mp (hP.and h)
  obtain ⟨r, hr, hrV⟩ := c.chart.exists_eval_unitOpen hx ⟨V, hopen⟩ hxV
  refine ⟨r * q, fun i => r * p i, ?_, ?_⟩
  · rw [map_mul, Pi.mul_apply]
    exact (Scheme.isUnit_of_mem_unitOpen hr).mul h.self_of_nhds.1
  · intro y hy hu
    rw [map_mul, Pi.mul_apply] at hu
    have hyr := (c.chart.reg_eval r y hy).mem_unitOpen.mpr
      (isUnit_of_mul_isUnit_left hu)
    obtain ⟨hyP, -, eq⟩ := hV (hrV ⟨hy, hyr⟩)
    refine ⟨hyP, fun i => ?_⟩
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, mul_assoc, eq]

end OAI.NumberTheory.EffectiveVojta.Patch
