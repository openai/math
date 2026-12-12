module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ResidueBracket
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ArithmeticBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Affine

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Pricing a laurentComplex
-/
open LaurentPolynomial Matrix GrowthBounds
open Polynomial hiding C eval₂
variable {r : ThermalInput} {a q s t : GrowthTerm}
variable {R : Type} [CommRing R] [HeightBound R]

namespace LaurentComplex

section
variable {n : Type} [Fintype n] [DecidableEq n] {d : ℕ}

/-- LaurentComplex pricing. Need not include the inverse of Q. -/
instance : HeightBound (LaurentComplex R d n) := .map fun U =>
  (Fintype.card n, d, U.δ, U.g, U.N, U.s, U.t, U.Q.val, U.grade, U.w)

variable {U : LaurentComplex R d n}

lemma light_card (h : WithinBound r U a) : WithinBound r (Fintype.card n) a := h.1
lemma light_d (h : WithinBound r U a) : WithinBound r (d) a := h.2.1
lemma light_δ (h : WithinBound r U a) : WithinBound r (U.δ) a := h.2.2.1
lemma light_g (h : WithinBound r U a) : WithinBound r (U.g) a := h.2.2.2.1
lemma light_N (h : WithinBound r U a) : WithinBound r (U.N) a := h.2.2.2.2.1
lemma light_s (h : WithinBound r U a) : WithinBound r (U.s) a := h.2.2.2.2.2.1
lemma light_t (h : WithinBound r U a) : WithinBound r (U.t) a := h.2.2.2.2.2.2.1
lemma light_Q (h : WithinBound r U a) : WithinBound r (U.Q.val) a := h.2.2.2.2.2.2.2.1
lemma light_grade (h : WithinBound r U a) : WithinBound r (U.grade) a := h.2.2.2.2.2.2.2.2.1
lemma light_w (h : WithinBound r U a) : WithinBound r (U.w) a := h.2.2.2.2.2.2.2.2.2
end

lemma idx_fee : BoundExists fun u =>
    ∀ {r} {n : Type} [Fintype n] {d : ℕ},
      WithinBound r (Fintype.card n) s → WithinBound r d t → WithinBound r (Fintype.card (Idx n d)) u := by
  start_ticket; intro _ _ _ _ h k
  rw [Fintype.card_prod, Fintype.card_fin]
  exact k.mul h

/-- HeightBound consequence for desks of given price. -/
abbrev ComplexEstimates (R : Type) [CommRing R] [HeightBound R] (a : GrowthTerm)
    (P : ∀ (_ : ThermalInput) (n : Type) [DecidableEq n] [Fintype n] (d : ℕ),
      LaurentComplex R d n → GrowthTerm → Prop) : Prop :=
  BoundExists fun u => ∀ {r} {n : Type} [DecidableEq n] [Fintype n] {d} {U : LaurentComplex R d n},
    WithinBound r U a → P r n d U u

variable [BoundedArithmetic R]

lemma D_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x : Col n R}, WithinBound r x t → WithinBound r (U.D x) u := by
  start_ticket
  intro r n _ _ d U h x hx
  have hN := WithinBound.mulVec (light_card h) (light_N h) hx
  apply WithinBound.pi; intro i
  rw [D_eq, Pi.add_apply, Pi.smul_apply, dzCol_apply, smul_eq_mul]
  exact ((light_g h).mul (dz_cheap.run (hx.ap i))).add (hN.ap i)

lemma chord_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x y : Col n R}, WithinBound r x s → WithinBound r y t → WithinBound r (U.chord x y) u := by
  start_ticket
  intro r n _ _ d U h x y hx hy
  rw [chord_eq, ribbon_eq]
  exact ((WithinBound.dot (light_card h) hx (WithinBound.mulVec (light_card h) (light_Q h) hy)).amCoeff (-1)).neg

lemma minus_fee : BoundExists fun u =>
    ∀ {r} {n : Type} [Finite n] {x y : n → R}, WithinBound r x s → WithinBound r y t → WithinBound r (x-y) u := by
  start_ticket
  intro _ _ _ _ _ hx hy
  exact WithinBound.pi fun i => (hx.ap i).sub (hy.ap i)

omit [BoundedArithmetic R] in
lemma single_fee : BoundExists fun u =>
    ∀ {r} {n : Type} [Finite n] [DecidableEq n] (i : n), WithinBound r (Pi.single i 1 : n → R) u := by
  start_ticket
  intro _ _ _ _ i
  apply WithinBound.pi; intro j; rw [Pi.single_apply]
  exact WithinBound.ite _ .fixed .fixed

variable [Algebra ℚ R] [BoundedScalars R]

lemma snap_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x : Col n R} S, WithinBound r x t → WithinBound r (U.snap S x) u := by
  start_ticket
  intro r n _ _ d U h x S hx
  apply WithinBound.pi; intro i
  rw [snap_apply]
  apply trim_fee.pay
  apply alter_fee.pay ((T_cheap.run (light_d h).intCast.neg).mul (hx.ap i))
  intro k hk
  exact BoundedScalars.rat.run (((hk.sub ((light_δ h).ap i)).castInt.sub .fixed).inv)

lemma scan_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x : Col n R} {j} S, WithinBound r x s → WithinBound r j t → WithinBound r (U.scan S j x) u := by
  start_ticket
  intro r n _ _ d U h x j S hx hj
  apply WithinBound.height (X := fun _ => Col n R) id (fun k => U.scan S k x) hj
  intro r' hr k ih
  apply WithinBound.split (k = 0)
  · intro hk; rw [hk, scan_zero]; exact WithinBound.pi fun i => WithinBound.fixed (x := (0:LP R))
  · intro hk; obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hm, scan_succ]
    have hs := ih m (by change m < k; omega)
    have e := snap_fee.pay (h.up hr) S (minus_fee.pay (hx.up hr) (D_fee.pay (h.up hr) hs))
    exact WithinBound.pi fun i => (hs.ap i).add (e.ap i)

lemma solve_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x : Col n R}, WithinBound r x t → WithinBound r (U.solve x) u := by
  start_ticket
  intro r n _ _ d U h x hx
  have he := amp_fee (light_δ h)
  unfold solve ceiling
  exact scan_fee.pay h _ hx ((((radius_fee hx).add he).add he).add .fixed)

lemma cl_fee : ComplexEstimates R a fun r n _ _ _ U u =>
    ∀ {x : Col n R}, WithinBound r x t → WithinBound r (U.cl x) u := by
  start_ticket
  intro r n _ _ d U h x hx
  have he := minus_fee.pay hx (D_fee.pay h (solve_fee.pay h hx))
  apply WithinBound.pi; intro i
  rw [cl, window_apply]
  exact (he.ap _).amCoeff _

lemma duet_fee : ComplexEstimates R a fun r n _ _ d U u =>
    ∀ {v w : Idx n d → R}, WithinBound r v s → WithinBound r w t → WithinBound r (U.cupForm v w) u := by
  start_ticket
  intro r n _ _ d U h v w hv hw
  have hd := light_d h
  have hc := idx_fee.pay (light_card h) hd
  have hz := WithinBound.fixed (r := r) (x := (0:ℤ))
  have y := pack_fee.pay hc hd (hz.pair hv)
  have z := pack_fee.pay hc hd (hz.pair hw)
  have hm := amp_fee (light_δ h)
  have pv := scan_fee.pay h Set.univ y hm
  have pw := scan_fee.pay h Set.univ z hm
  rw [duet_eq]
  exact (chord_fee.pay h y pw).sub (chord_fee.pay h pv (minus_fee.pay z (D_fee.pay h pw)))

lemma J_fee : ComplexEstimates R a fun r _ _ _ _ U u => WithinBound r U.J u := by
  start_ticket
  intro r n _ _ d U h
  apply WithinBound.mat; intro i j; rw [J_eq]
  exact duet_fee.pay h (single_fee.pay i) (single_fee.pay j)
