module

public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Evaluation
public import OAI.Analysis.Nonarchimedean.MvTate.Reduction

/-!
# Reduction of bounded multivariate series

The unit ball consists of series over the unit ball of the coefficient ring.
Reduction maps onto formal series over the reduced ring. Its kernel can be
nonzero if infinitely many coefficient norms approach the threshold from below,
but it maps to zero upon increasing the threshold.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

variable {σ R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall (i : σ) : UnitBall (MvBoundedSeries σ R) := ⟨X i, norm_X_le i⟩

@[simp] theorem coe_XBall (i : σ) : (XBall (R := R) i).val = X i := rfl

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (d : σ →₀ ℕ) : UnitBall (MvBoundedSeries σ R) →+ UnitBall R where
  toFun f := ⟨coeff d f.val, (norm_coeff_le _ _).trans f.norm_le⟩
  map_zero' := UnitBall.ext (map_zero (coeff d))
  map_add' _ _ := UnitBall.ext (map_add (coeff d) _ _)

@[simp] theorem coe_coeffBall (d) (f : UnitBall (MvBoundedSeries σ R)) :
    (coeffBall d f : R) = coeff d f.val := rfl

/-- Regard a series over the unit ball as an integral bounded series. -/
def ofSeriesBall (p : MvPowerSeries σ (UnitBall R)) : UnitBall (MvBoundedSeries σ R) :=
  ⟨⟨MvPowerSeries.map UnitBall.coe p,
      1, fun d => (MvPowerSeries.coeff d p).norm_le⟩,
    norm_le_iff.mpr fun d => (MvPowerSeries.coeff d p).norm_le⟩

/-- The ring equivalence obtained by including each coefficient from the unit ball. -/
def ofSeriesEquiv : MvPowerSeries σ (UnitBall R) ≃+* UnitBall (MvBoundedSeries σ R) where
  toFun := ofSeriesBall
  invFun f := fun d => coeffBall d f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := UnitBall.ext (toSeries_injective (map_mul (MvPowerSeries.map UnitBall.coe) p q))
  map_add' _ _ := rfl

/-- Identify integral bounded series with arbitrary series of integral coefficients. -/
def ballEquiv : UnitBall (MvBoundedSeries σ R) ≃+* MvPowerSeries σ (UnitBall R) :=
  ofSeriesEquiv.symm

@[simp] theorem coeff_ballEquiv (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (ballEquiv f) = coeffBall d f := rfl

@[simp] theorem toSeries_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) :
    (ballEquiv.symm p).val.toSeries = MvPowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : MvPowerSeries σ (UnitBall R)) (d) :
    coeffBall d (ballEquiv.symm p) = MvPowerSeries.coeff d p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (σ := σ) (UnitBall.map C a) = MvPowerSeries.C a := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

@[simp] theorem ballEquiv_XBall (i : σ) :
    ballEquiv (R := R) (XBall i) = MvPowerSeries.X i := by
  apply ballEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply UnitBall.ext; apply toSeries_injective; simp

/-- Map to series over the reduction, by reducing each coefficient. -/
def reductionSeries (r : ℝ) :
    Reduction r (MvBoundedSeries σ R) →+* MvPowerSeries σ (Reduction r R) :=
  Reduction.lift r ((MvPowerSeries.map (Reduction.mk r)).comp ballEquiv.toRingHom)
    fun f hf => MvPowerSeries.ext fun d =>
      Reduction.mk_eq_zero_of_lt ((norm_coeff_le f.val d).trans_lt hf)

/-- The coefficientwise reduction map at threshold one. -/
abbrev residueSeries :
    ResidueRing (MvBoundedSeries σ R) →+* MvPowerSeries σ (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.mk r f) = MvPowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  Reduction.lift_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (MvBoundedSeries σ R)) (d) :
    MvPowerSeries.coeff d (reductionSeries r (Reduction.mk r f)) =
      Reduction.mk r (coeffBall d f) := by
  simp [reductionSeries_mk]

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) (σ := σ) r) := by
  intro p
  choose a ha using fun d => Reduction.mk_surjective (MvPowerSeries.coeff d p)
  let q : MvPowerSeries σ (UnitBall R) := a
  refine ⟨Reduction.mk r (ballEquiv.symm q), MvPowerSeries.ext fun d => ?_⟩
  rw [coeff_reductionSeries_mk, coeffBall_ballEquiv_symm]
  exact ha d

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (MvBoundedSeries σ R)) :
    MvPowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk]
  exact coeff_reductionSeries_mk f 0

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries (σ := σ) r (Reduction.mk r (UnitBall.map C a)) =
      MvPowerSeries.C (Reduction.mk r a) := by
  simp [reductionSeries_mk]

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries (σ := σ) r (Reduction.map r C a) = MvPowerSeries.C a := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective a; simp

@[simp] theorem reductionSeries_mk_XBall (i : σ) :
    reductionSeries (R := R) r (Reduction.mk r (XBall i)) = MvPowerSeries.X i := by
  simp [reductionSeries_mk]

@[simp] theorem coeffBall_map (φ : R →+*₁ S) (f : UnitBall (MvBoundedSeries σ R)) (d) :
    coeffBall d (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall d f) := rfl

theorem reductionSeries_map (φ : R →+*₁ S) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      MvPowerSeries.map (Reduction.map r φ) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (MvTate R (1 : σ → Radius))) :
    reductionSeries r (Reduction.map r ofTate f) = MvTate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, MvPolynomial.coeff_coe,
    MvTate.coeff_reductionEquiv_mk]
  rfl

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (MvBoundedSeries σ R)) :
    reductionSeries s (Reduction.weaken h f) =
      MvPowerSeries.map (Reduction.weaken h) (reductionSeries r f) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

theorem ker_reductionSeries_le_ker_weaken (h : r < s) :
    RingHom.ker (reductionSeries (σ := σ) (R := R) r) ≤ RingHom.ker (Reduction.weaken h.le) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.weaken_mk]
  have hc d : ‖coeffBall d f‖ < r ∨ coeffBall d f = 0 := by
    rw [← Reduction.mk_eq_zero', ← coeff_reductionSeries_mk, hf, map_zero]
  by_cases hr : 0 ≤ r
  · exact Reduction.mk_eq_zero_of_lt (lt_of_le_of_lt (norm_le_iff.mpr fun d =>
      (hc d).elim le_of_lt fun hd => by change ‖coeffBall d f‖ ≤ r; simpa [hd]) h)
  have : f = 0 := UnitBall.ext (ext fun d => congrArg UnitBall.val
    ((hc d).resolve_left (fun hd => hr ((norm_nonneg _).trans hd.le))))
  simp [this]

/-- Lift series over the reduction, well-defined after weakening. -/
def ofReductionSeries (h : r < s) :
    MvPowerSeries σ (Reduction r R) →+* Reduction s (MvBoundedSeries σ R) :=
  (reductionSeries r).liftOfSurjective reductionSeries_surjective
    ⟨Reduction.weaken h.le, ker_reductionSeries_le_ker_weaken h⟩

@[simp] theorem ofReductionSeries_comp_reductionSeries (h : r < s) :
    (ofReductionSeries (σ := σ) (R := R) h).comp (reductionSeries r) = Reduction.weaken h.le :=
  RingHom.liftOfSurjective_comp ..

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (MvBoundedSeries σ R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  DFunLike.congr_fun (ofReductionSeries_comp_reductionSeries h) f

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : MvPowerSeries σ (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = MvPowerSeries.map (Reduction.weaken h.le) p := by
  obtain ⟨_, rfl⟩ := reductionSeries_surjective p
  rw [ofReductionSeries_reductionSeries, reductionSeries_weaken]

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (σ := σ) (R := R) h) := by
  intro f
  obtain ⟨g, rfl⟩ := Reduction.weaken_surjective h.le f
  exact ⟨_, ofReductionSeries_reductionSeries h g⟩

theorem ker_reductionSeries_le_ker_restrict [Finite σ] {t : σ → Radius} (ht : ∀ i, t i < 1)
    (hr : 0 < r) :
    RingHom.ker (reductionSeries (R := R) r) ≤ RingHom.ker (Reduction.map r (restrict ht)) := by
  intro f hf
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [RingHom.mem_ker] at hf ⊢
  rw [Reduction.map_mk, Reduction.mk_eq_zero hr, UnitBall.norm_eq, UnitBall.coe_map,
    MvTate.norm_lt_iff]
  intro d
  rw [coeff_restrict]
  have hw : MvTate.weight t d ≤ 1 :=
    (MvTate.weight_mono d (show t ≤ 1 from fun i => (ht i).le)).trans_eq (MvTate.weight_one _)
  apply (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt
  change ‖coeffBall d f‖ < r
  rw [← Reduction.mk_eq_zero hr, ← coeff_reductionSeries_mk, hf, map_zero]

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
