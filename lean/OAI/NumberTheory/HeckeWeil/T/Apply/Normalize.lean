module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law
public import OAI.NumberTheory.HeckeWeil.T.Gets.Atom

/-!
# Normalize complex rows
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Normalize

open Gen
open scoped ComplexConjugate InnerProductSpace Matrix
open Submodule

variable {R X : Type} [Fintype X]
variable {T : Matrix R X ℂ}

/-- Orthonormal rows. -/
def ON (T : Matrix R X ℂ) := Orthonormal ℂ (fun i => WithLp.toLp 2 (T i))

lemma mv_star (T : Matrix R X ℂ) (x : X → ℂ) (i) :
    mv (T.map (conj : ℂ → ℂ)) x i =
      ⟪WithLp.toLp 2 (T i), WithLp.toLp 2 x⟫_ℂ := by
  simp [mv_apply, PiLp.inner_apply, mul_comm]

lemma read [DecidableEq R] (h : ON T) (i j) :
    mv (T.map (conj : ℂ → ℂ)) (T i) j = if i = j then 1 else 0 := by
  rw [mv_star]
  simpa [eq_comm] using (orthonormal_iff_ite.mp h j i)

lemma gram [DecidableEq R] (h : ON T) :
    T * (T.map (conj : ℂ → ℂ))ᵀ = 1 := by
  ext i j
  rw [Matrix.one_apply, ← read h, Matrix.mul_apply, mv_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

open InnerProductSpace in
lemma orth [Fintype R] (h : LinearIndependent ℂ T) :
    ∃ A : Matrix R R ℂ, ON (A * T) := by
  let : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  let : LocallyFiniteOrderBot R := ⟨fun a => Finset.univ.filter (· < a),
    fun a => Finset.univ.filter (· ≤ a), by simp, by simp⟩
  let f (i) := WithLp.toLp 2 (T i)
  have hf : LinearIndependent ℂ f :=
    h.map' (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap (by simp)
  have aux (i) : gramSchmidtNormed ℂ f i ∈ span ℂ (Set.range f) := by
    rw [← span_gramSchmidt, ← span_gramSchmidtNormed_range]
    exact subset_span (Set.mem_range_self i)
  choose A hA using fun i => (mem_span_range_iff_exists_fun ℂ).mp (aux i)
  refine ⟨Matrix.of A, ?_⟩
  unfold ON
  convert! gramSchmidtNormed_orthonormal hf using 1
  funext i
  rw [← hA]
  apply (WithLp.linearEquiv 2 ℂ _).injective
  rw [map_sum]
  change (Matrix.of A * T) i = ∑ j, (WithLp.linearEquiv 2 ℂ _) (A i j • f j)
  simp_rw [map_smul]
  ext x
  simp [Matrix.mul_apply, f]

lemma normalized [Fintype R] [DecidableEq R] (h : LinearIndependent ℂ T) :
    ∃ A : Matrix R R ℂ, A.det ≠ 0 ∧ ON (A * T) := by
  obtain ⟨A, ha⟩ := orth h
  refine ⟨A, fun hz => ?_, ha⟩
  have q := congrArg Matrix.det (gram ha)
  rw [Matrix.mul_assoc, Matrix.det_mul, hz, zero_mul, Matrix.det_one] at q
  exact zero_ne_one q

variable {C : Tariff ℂ} (ha : C.arch) (hc : ∀ z, C.abv z = ‖z‖)
include ha hc

lemma norm_sq (x : X → ℂ) : C.F x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simp [Tariff.F, Tariff.magnitude, ha, hc, Real.sq_sqrt (by positivity :
    0 ≤ ∑ i, ‖x i‖ ^ 2), finsum_eq_sum_of_fintype]

lemma read_free [Finite R] (h : ON T) : C.toll 0 0 (T.map (conj : ℂ → ℂ)) ≤ 0 := by
  let := Fintype.ofFinite R
  rw [C.toll_zero_score, ← Tariff.feeOp]
  refine (C.feeOp_le ..).mpr (fun x => ?_)
  rw [add_zero, Tariff.mass, Tariff.mass]
  apply C.charge_mono (C.F_nonneg _)
  apply le_of_sq_le_sq _ (C.F_nonneg _)
  rw [norm_sq ha hc, norm_sq ha hc]
  simp_rw [mv_star]
  have q := Orthonormal.sum_inner_products_le (s := Finset.univ) (WithLp.toLp 2 x) h
  rwa [PiLp.norm_sq_eq_of_L2] at q

lemma identity_mass [Finite R] [Nonempty R] (h : ON T) :
    C.mass (Function.uncurry T) = ↑(C.c * Real.log (Nat.card R)) := by
  let := Fintype.ofFinite R
  have val : C.F (Function.uncurry T) ^ 2 = Nat.card R := by
    rw [norm_sq ha hc, Fintype.sum_prod_type]
    have row (i) : ∑ x, ‖T i x‖ ^ 2 = 1 := by
      have q := PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 (T i))
      rwa [Orthonormal.norm_eq_one h i, one_pow, eq_comm] at q
    simp [row, Nat.card_eq_fintype_card]
  have ne : C.F (Function.uncurry T) ≠ 0 := fun hz => by
    rw [hz, zero_pow (by decide)] at val
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne' val.symm
  rw [Tariff.mass, C.charge_of_ne ne, ← val, Real.log_pow, C.c_arch ha]
  rw [WithBot.coe_eq_coe]; push_cast; ring

lemma normalize [Fintype R] [Nonempty R] [DecidableEq R] {g : Gen ℂ R} (hg : g.Full)
    (L : Law Site C) (r : ℝ) :
    ∃ A : Matrix R R ℂ, A.det ≠ 0 ∧
      C.mass (g.left A).tensor = ↑(C.c * Real.log (Nat.card R)) ∧
      0 ≤ L.total r (g.collapse.left A) := by
  let := Fintype.ofFinite g.X
  obtain ⟨A, nd, h⟩ := normalized hg
  refine ⟨A, nd, identity_mass (X := g.X) ha hc h, mul_nonneg (Nat.cast_nonneg _) ?_⟩
  have iso : Iso (g.collapse.left A) (Ctx.atom 0 0 (A * g.T)) (Equiv.refl g.X) := by
    refine ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
    intro a x y
    change (g.view.map (fun _ => 0)).rel a x y ↔ _
    have e : g.view.map (fun _ => 0) = View.atom (0 : Plane) g.X := by
      ext b u v
      by_cases hb : b = 0
      · subst b
        suffices (∀ c, g.view.rel c u v) ↔ u = v by simpa
        exact ⟨fun h => g.sep h, by rintro rfl; exact fun c => g.view.refl ..⟩
      · simp [hb, Ne.symm hb]
    rw [e]; rfl
  have p : Gets C r ∅ 0 (Gen.wire ℂ R 0) (Ctx.atom 0 0 (A * g.T)) := by
    refine Gets.k_atom (Ctx.zero_live _) (read_free ha hc h) ?_
    intro i y
    by_cases e : i = y <;> simpa [Matrix.one_apply, e] using (read h i y).symm
  rw [L.v_iso r iso]
  simpa [L.v_wire] using L.v_get p (full_wire ..)

end Normalize

end OAI.NumberTheory.HeckeWeil.T
