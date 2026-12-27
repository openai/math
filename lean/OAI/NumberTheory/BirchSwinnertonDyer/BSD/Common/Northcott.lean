module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Northcott finiteness and normalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Height

variable {K : Type} [Field K] [NumberField K]

private theorem logHeight₁_div_le {ι : Type*} [Finite ι] (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight]
  convert! logHeight_comp_le ![i, j] x using 2
  funext k
  fin_cases k <;> rfl

/-- Northcott finiteness on any set embedded into projective space. -/
theorem finite_logHeight_le {α ι : Type*} [Finite ι]
    (x : α → ι → K) (hne : ∀ a, x a ≠ 0)
    (hinj : ∀ a b (c : Kˣ), c • x a = x b → a = b)
    (t : ℝ) :
    {a | logHeight (x a) ≤ t}.Finite := by
  let ratios (a : α) (p : ι × ι) := x a p.1 / x a p.2
  have hr : Function.Injective ratios := by
    intro a b hab
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne a)
    change x a j ≠ 0 at hj
    have e (i) : x a i / x a j = x b i / x b j := congrFun hab (i, j)
    have hj' : x b j ≠ 0 := by
      intro h
      simpa [h, hj] using e j
    apply hinj a b (Units.mk0 _ (div_ne_zero hj' hj))
    funext i
    change x b j / x a j * x a i = x b i
    rw [mul_comm, ← mul_div_assoc, div_eq_iff hj]
    exact (div_eq_div_iff hj hj').mp (e i)
  exact ((Set.Finite.pi' fun _ : ι × ι => _root_.NumberField.finite_setOfPred_logHeight₁_le K t).preimage
      hr.injOn).subset fun a ha p => (logHeight₁_div_le (x a) p.1 p.2).trans ha

open NumberField Filter

variable [Places K] {ι : Type*} [Fintype ι]

theorem eventually_norm_coords_eq_one {x : ι → K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ‖fun i => algebraMap K v.Completion (x i)‖ = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : ∀ᶠ v : Place K in cofinite, ∀ j, x j ≠ 0 →
      ‖algebraMap K v.Completion (x j)‖ = 1 := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro hj
    exact Place.eventually_norm_eq_one hj
  filter_upwards [this] with v hv
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_) ?_
  · by_cases h : x j = 0
    · simp [h]
    · exact (hv j h).le
  · exact (hv i hi).ge.trans (norm_le_pi_norm (fun j => algebraMap K v.Completion (x j)) i)

theorem finiteSupport_weighted_log_norm_coords (x : ι → K) :
    (fun v : Place K =>
      v.localDegree * Real.log ‖fun i => algebraMap K v.Completion (x i)‖).HasFiniteSupport := by
  apply eventually_cofinite.mp
  by_cases hx : x = 0
  · apply Eventually.of_forall
    intro v
    simp [show (fun i => algebraMap K v.Completion (x i)) = 0 by ext; simp [hx]]
  filter_upwards [eventually_norm_coords_eq_one hx] with v hv
  simp [hv]

private def coordsModulus (x : ι → K) (v : Place K) : ℝ :=
  ‖fun i => algebraMap K v.Completion (x i)‖ ^ v.localDegree

private theorem coordsModulus_pos {x : ι → K} (hx : x ≠ 0) (v : Place K) :
    0 < coordsModulus x v := by
  apply pow_pos
  refine norm_pos_iff.mpr fun h => hx ?_
  funext i
  exact (map_eq_zero _).mp (congrFun h i)

private theorem finiteMulSupport_coordsModulus {x : ι → K} (hx : x ≠ 0) :
    (coordsModulus x).HasFiniteMulSupport := by
  apply eventually_cofinite.mp
  filter_upwards [eventually_norm_coords_eq_one hx] with v hv
  rw [coordsModulus, hv, one_pow]

private theorem norm_pow_pi {V : Type*} [SeminormedAddCommGroup V]
    [Nonempty ι] (x : ι → V) (n : ℕ) :
    ‖x‖ ^ n = ⨆ i, ‖x i‖ ^ n := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => ‖x i‖)
  apply le_antisymm
  · exact (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj) _).trans
      (Finite.le_ciSup (fun i => ‖x i‖ ^ n) j)
  · exact ciSup_le fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem coordsModulus_infinite [Nonempty ι] (x : ι → K) (v : IPlace K) :
    coordsModulus x (.infinite v) =
      (⨆ i, v.toInfinite (x i)) ^ v.toInfinite.mult := by
  have hn : ‖fun i => algebraMap K v.Completion (x i)‖ =
      ⨆ i, v.toInfinite (x i) := by
    simpa only [pow_one, v.norm_eq] using norm_pow_pi
      (fun i => algebraMap K v.Completion (x i)) 1
  change ‖fun i => algebraMap K v.Completion (x i)‖ ^ v.localDegree = _
  rw [v.localDegree_eq_mult, hn]

private theorem coordsModulus_finite [Nonempty ι] (x : ι → K) (v : FPlace K) :
    coordsModulus x (.finite v) = ⨆ i, FinitePlace.mk v.toPrime (x i) := by
  change ‖fun i => algebraMap K v.Completion (x i)‖ ^ v.localDegree = _
  rw [norm_pow_pi]
  apply iSup_congr
  intro i
  exact v.norm_pow_localDegree _

private theorem mulHeight_eq_places {x : ι → K} (hx : x ≠ 0) :
    mulHeight x = ∏ᶠ v : Place K, coordsModulus x v := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  rw [Place.finprod_split _ (finiteMulSupport_coordsModulus hx), NumberField.mulHeight_eq hx,
    ← finprod_eq_prod_of_fintype, mul_comm]
  congr 1
  · symm
    refine (finprod_congr ?_).trans (finprod_comp_equiv FPlace.equivFinite)
    exact coordsModulus_finite x
  · symm
    refine (finprod_congr ?_).trans (finprod_comp_equiv IPlace.equivInfinite)
    exact coordsModulus_infinite x

theorem logHeight_eq_places (x : ι → K) :
    logHeight x = ∑ᶠ v : Place K,
      v.localDegree * Real.log ‖fun i => algebraMap K v.Completion (x i)‖ := by
  by_cases hx : x = 0
  · subst x
    simp [Pi.zero_def.symm]
    exact finsum_zero.symm
  rw [logHeight_eq_log_mulHeight, mulHeight_eq_places hx,
    Real.log_finprod (coordsModulus_pos hx)]
  exact finsum_congr fun _ => Real.log_pow _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
