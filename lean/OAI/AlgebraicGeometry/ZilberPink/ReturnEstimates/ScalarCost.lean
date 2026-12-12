module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlgebraicLoad
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# Native scalar costs

Elementary arithmetic, roots, polynomial witness.
Uses previous library extensively,
including adapting OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.BasicArith
(minimal polynomial height wrapper, rational height).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Real Polynomial

private lemma log_two_le : log 2 ≤ 1 :=
  (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

variable {x y : ℂ} {d a e b : ℝ}

namespace Cost

theorem load (h : Cost d a x) : Load (fun _ : Unit => x) d a := Load.single.mpr h

theorem one_le (h : Cost d a x) : 1 ≤ d := h.load.one_le

theorem deg_nonneg (h : Cost d a x) : 0 ≤ d := h.load.nonneg

theorem height_nonneg (h : Cost d a x) : 0 ≤ a := h.load.height_nonneg

theorem norm_le (h : Cost d a x) : ‖x‖ ≤ exp (d * a) := h.load.norm_le ()

theorem le_norm (h : Cost d a x) (hx : x ≠ 0) : exp (-(d * a)) ≤ ‖x‖ := h.load.le_norm (i := ()) hx

theorem zero : Cost 1 0 0 := Load.single.mp Load.zero

theorem one : Cost 1 0 1 := Load.single.mp Load.one

theorem add (h : Cost d a x) (g : Cost e b y) : Cost (d*e) (1+(a+b)) (x+y) :=
  Load.single.mp (h.load.add g.load)

theorem mul (h : Cost d a x) (g : Cost e b y) : Cost (d*e) (a+b) (x*y) :=
  Load.single.mp (h.load.mul g.load)

theorem neg (h : Cost d a x) : Cost d a (-x) := Load.single.mp h.load.neg

theorem inv (h : Cost d a x) : Cost d a (x⁻¹) := by
  obtain ⟨u, heq, hu, hd, ha⟩ := h.load.qbarLift
  rw [show x = (u () : ℂ) from congrFun heq ()]
  apply Load.single.mp
  apply Load.of_coe (x := fun _ => (u ())⁻¹) Set.finite_range_const
  constructor
  · exact (Nat.cast_le.mpr (jointDegree_mono hu
      (fun _ => inv_mem (mem_jointField _ _)))).trans hd
  · rw [affineHeight_const, height_inv]
    exact ha

theorem map (h : Cost d a x) (f : ℂ →+* ℂ) : Cost d a (f x) := by
  constructor
  · exact ((mem_algebraicClosure_iff.mp h.alg).algHom f.toRatAlgHom).isIntegral
  · rw [show f x = f.toRatAlgHom x from rfl,
      minpoly.algHom_eq _ f.toRatAlgHom.injective]
    exact h.deg
  · rw [height_map]
    exact h.height

theorem intCast (z : ℤ) : Cost 1 (log (max 1 |(z : ℝ)|)) (z : ℂ) := by
  constructor
  · exact intCast_mem qbar z
  · rw [show (z : ℂ) = algebraMap ℚ ℂ (z : ℚ) from (map_intCast ..).symm, minpoly.eq_X_sub_C]
    rw [natDegree_X_sub_C, Nat.cast_one]
  · rw [height_intCast, Int.norm_eq_abs]

/-- Minpoly witness. -/
theorem witness (h : Cost d a x) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.IsRoot x ∧ (p.natDegree : ℝ) ≤ d ∧
      ∀ i, ∃ s t : ℤ,
        |(s : ℝ)| ≤ exp (d * (1 + a)) ∧
        |(t : ℝ)| ≤ exp (d * (1 + a)) ∧
        p.coeff i = (s : ℂ) / t := by
  refine ⟨(minpoly ℚ x).map (algebraMap ℚ ℂ),
    Polynomial.map_ne_zero (minpoly.ne_zero h.alg),
    (eval_map_algebraMap ..).trans (minpoly.aeval ..),
    by rw [natDegree_map]; exact h.deg, fun i => ?_⟩
  let q := (minpoly ℚ x).coeff i
  have hb : (↑(max q.num.natAbs q.den) : ℝ) ≤ exp (d * (1 + a)) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    have he : Arith.height q = log (↑(max q.num.natAbs q.den) : ℝ) := by
      rw [height_eq, Rat.logHeight₁_eq_log_max, Module.finrank_self, Nat.cast_one, div_one]
    rw [← he]
    refine (height_le_affineHeight (finite_range_coeff _) _).trans ?_
    let z : qbar := ⟨x, h.alg⟩
    have ha := affineHeight_minpoly_le z
    erw [← minpoly.algHom_eq _ qbar.val.injective z, ← height_map qbar.val z] at ha
    refine ha.trans (mul_le_mul h.deg (add_le_add log_two_le h.height)
      (add_nonneg (by positivity) (Arith.height_nonneg _)) h.deg_nonneg)
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, max_le_iff] at hb
  refine ⟨q.num, q.den, hb.1, by simpa using hb.2, ?_⟩
  rw [coeff_map, Int.cast_natCast]
  exact Rat.cast_def q

end Cost

lemma Load.root {p : ℂ[X]} (h : Load p.coeff d a) (hp : p ≠ 0) (hx : p.IsRoot x) :
    Cost (d * p.natDegree) (1 + a) x := by
  obtain ⟨halg, hd, ha⟩ := root_bounds hp h.alg hx
  refine ⟨halg.isIntegral, (Nat.cast_le.mpr hd).trans ?_,
    ha.trans (add_le_add log_two_le ?_)⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h.degree (Nat.cast_nonneg _)
  · obtain ⟨u, he, _, _, ha'⟩ := h.qbarLift
    rw [show p.coeff = fun i => qbar.val (u i) from he, projectiveHeight_map]
    exact (projectiveHeight_le_affineHeight _).trans ha'

lemma Load.from_coeff {p : ℂ[X]} (h : ∀ i, Cost d a (p.coeff i)) :
    Load p.coeff (d ^ (p.natDegree+1)) ((p.natDegree + 1 : ℝ) * a) := by
  have hs := Load.of_entries (x := fun i : Fin (p.natDegree+1) => p.coeff i) (fun i => h i)
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hs
  apply hs.select
  intro i
  rcases lt_or_ge p.natDegree i with hi | hi
  · exact .inl (coeff_eq_zero_of_natDegree_lt hi)
  · exact .inr ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

lemma Cost.of_root {p : ℂ[X]} (h : ∀ i, Cost d a (p.coeff i))
    (hp : p ≠ 0) (hx : p.IsRoot x) :
    Cost (d ^ (p.natDegree+1) * p.natDegree) (1 + (p.natDegree+1 : ℝ)*a) x :=
  (Load.from_coeff h).root hp hx

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
