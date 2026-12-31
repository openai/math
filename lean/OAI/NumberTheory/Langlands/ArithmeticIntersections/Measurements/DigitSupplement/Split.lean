module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Split
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cells

/-!
# Noncentral monic splitting

Measurements W:split, via the one-root result.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement

open Vertical Assembly Model

variable {p : ℕ} [Fact p.Prime] {N L : Type} {d : Data p N L}
  {M : Model d} {a : Apt N} {w v : d.W} {t : ℝ} {c : Cell Plane}

open Polynomial

variable {n : ℕ} {x y : M.A w t} {G : Polynomial (M.A w t)}

/-- The integral cell part of the untilt. -/
@[expose] public def IntegralOn (a : Apt N) (c : Cell Plane) (x : M.A w t) : Prop :=
  Grade x 0 ∧ (M.cuts w t a).On c x

public structure Admissible (a : Apt N) (c : Cell Plane) (n : ℕ)
    (G : Polynomial (M.A w t)) : Prop where
  degree : G.natDegree ≤ n
  coeff : G.coeff n = 1
  mem (i : ℕ) (hi : i < n) : IntegralOn a (c.dilate (n - (i : ℝ))) (G.coeff i)

/-- Monic splitting. Existence in the free-extension sense. -/
@[expose] public def FullSplit [Law d] (M : Model d) : Prop :=
  ∀ {w t a c n} {G : Polynomial (M.A w t)}, ¬Cell.IsCentral c →
  Admissible a c n G →
    ∃ v, ∃ k : d.Free w v, ∃ z : Fin n → M.A v t,
      (∀ i, IntegralOn a c (z i)) ∧
      G.map (M.map (BaseLaw.cost_le k)).toRingHom = ∏ i, (X - C (z i))

private lemma IntegralOn.add (h : IntegralOn a c x) (h' : IntegralOn a c y) :
    IntegralOn a c (x+y) := ⟨h.1.add h'.1, h.2.add h'.2⟩

open scoped Pointwise in
private lemma IntegralOn.mul {b : ℝ} (hb : 0 < b)
    (h : IntegralOn a c x) (h' : IntegralOn a (c.dilate b) y) :
    IntegralOn a (c.dilate (1+b)) (x*y) := by
  refine ⟨by simpa only [zero_add] using h.1.mul h'.1, h.2.mul h'.2 ?_⟩
  intro z hz w hw
  change z+w ∈ (c.dilate (1+b) : Set Plane)
  rw [Cell.coe_dilate (by positivity), c.convex.add_smul zero_le_one hb.le,
    one_smul, ← Cell.coe_dilate hb.ne']
  exact Set.add_mem_add hz hw

private lemma Admissible.divide (h : Admissible a c (n+1) G) (hx : IntegralOn a c x) :
    Admissible a c n (G /ₘ (X - C x)) := by
  let Q := G /ₘ (X - C x)
  have hq : Q.natDegree ≤ n := by
    cases subsingleton_or_nontrivial (M.A w t)
    · rw [Subsingleton.elim Q 0, natDegree_zero]; exact Nat.zero_le n
    · rw [show Q = G /ₘ (X - C x) from rfl, natDegree_divByMonic G (monic_X_sub_C x), natDegree_X_sub_C]
      exact Nat.sub_le_iff_le_add.mpr h.degree
  have hr i : Q.coeff i = G.coeff (i+1) + x * Q.coeff (i+1) :=
    coeff_divByMonic_X_sub_C_rec G x i
  have he : Q.coeff n = 1 := by
    rw [hr, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq), mul_zero, add_zero, h.coeff]
  refine (⟨hq,he,?_⟩ : Admissible a c n Q)
  suffices ∀ i ≤ n, i < n → IntegralOn a (c.dilate (n - (i : ℝ))) (Q.coeff i)
    from fun i hi => this i hi.le hi
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact fun h => (lt_irrefl _ h).elim
  | of_succ i hi ih =>
    intro _
    rw [hr]
    refine IntegralOn.add ?_ ?_
    · simpa only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] using
        h.mem (i+1) (Nat.succ_lt_succ hi)
    · rcases lt_or_eq_of_le (show i+1 ≤ n from hi) with hi'|hi'
      · rw [show (n:ℝ)-i = 1+((n:ℝ)-(↑(i+1 : ℕ):ℝ)) by push_cast; ring]
        exact hx.mul (sub_pos.mpr (by exact_mod_cast hi')) (ih hi')
      · rw [hi', he, mul_one, ← hi', Nat.cast_add, Nat.cast_one,
          add_sub_cancel_left, Cell.dilate_one]
        exact hx

variable [Law d] [M.Good]

public lemma IntegralOn.map (hx : IntegralOn a c x) (k : w ≤ v) :
    IntegralOn a c (M.map k x) :=
  ⟨hx.1.of_norm_le (Good.norm_map_le k x), by
    rw [CellCuts.On, ← Good.map_cuts, hx.2.proj_eq]⟩

private lemma Admissible.map (h : Admissible a c n G) (k : w ≤ v) :
    Admissible a c n (G.map (M.map k).toRingHom) :=
  ⟨natDegree_map_le.trans h.degree, by rw [coeff_map, h.coeff, map_one],
    fun i hi => by rw [coeff_map]; exact (h.mem i hi).map k⟩

open BaseLaw

public theorem fullSplit [Parapet.Split M] : FullSplit M := by
  intro w t a c n G hc h
  induction n generalizing w with
  | zero =>
    refine ⟨w, cost_refl, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.degree), h.coeff]
    simp
  | succ n ih =>
    obtain ⟨v,k,x,hx,hx',hx0⟩ :=
      Parapet.Split.root hc (n+1) (Nat.succ_pos n) G.coeff
        (fun i hi => (h.mem i hi).1) (fun i hi => (h.mem i hi).2)
    let H := G.map (M.map (cost_le k)).toRingHom
    have hH : Admissible a c (n+1) H := h.map _
    have hr : H.IsRoot x := by
      rw [IsRoot.def, eval_eq_sum_range' (Nat.lt_succ_of_le hH.degree), Finset.sum_range_succ,
        hH.coeff, one_mul, add_comm]
      simp only [H, coeff_map]
      exact hx0
    have hx'' : IntegralOn a c x := ⟨hx,hx'⟩
    obtain ⟨u,l,z,hz,hf⟩ := ih (hH.divide hx'')
    have kl : d.Free w u := by simpa only [zero_add] using cost_trans k l
    refine ⟨u,kl,Fin.cons (M.map (cost_le l) x) z, ?_, ?_⟩
    · intro i; cases i using Fin.cases
      · rw [Fin.cons_zero]; exact hx''.map _
      · rw [Fin.cons_succ]; exact hz _
    have e : G.map (M.map (cost_le kl)).toRingHom =
        H.map (M.map (cost_le l)).toRingHom := by
      ext i : 1
      simp only [H, coeff_map]
      exact (Good.map_trans ..).symm
    rw [e, ← mul_divByMonic_eq_iff_isRoot.mpr hr, Polynomial.map_mul, Polynomial.map_sub,
      map_X, map_C, hf, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement
