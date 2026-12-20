module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension
public import OAI.Analysis.Nonarchimedean.BoundedSeries.Extension

/-!
# Coefficientwise reduction of bounded series

Coefficientwise reduction (`reduceCoeff`) takes values in formal power series over
the residue ring. On integral Tate series, it induces the same congruence as reduction
in the Banach ring of series (`residue`).
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-! ### One variable -/

section

/-- Coefficientwise reduction. Zero outside the unit ball. -/
def reduceCoeff (f : BoundedSeries R) : PowerSeries (ResidueRing R) := residueSeries (residue f)

variable {f g : BoundedSeries R}

@[simp] theorem reduceCoeff_zero : reduceCoeff (0 : BoundedSeries R) = 0 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_one : reduceCoeff (1 : BoundedSeries R) = 1 := by simp [reduceCoeff]

@[simp] theorem reduceCoeff_neg (f : BoundedSeries R) : reduceCoeff (-f) = -reduceCoeff f := by
  simp [reduceCoeff]

theorem reduceCoeff_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f + g) = reduceCoeff f + reduceCoeff g := by simp [reduceCoeff, residue_add hf hg]

theorem reduceCoeff_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f - g) = reduceCoeff f - reduceCoeff g := by simp [reduceCoeff, residue_sub hf hg]

theorem reduceCoeff_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff (f * g) = reduceCoeff f * reduceCoeff g := by simp [reduceCoeff, residue_mul hf hg]

theorem reduceCoeff_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff (f ^ n) = reduceCoeff f ^ n := by
  simp [reduceCoeff, residue_pow hf]

theorem reduceCoeff_sum {ι : Type*} {s : Finset ι} {x : ι → BoundedSeries R}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    reduceCoeff (∑ i ∈ s, x i) = ∑ i ∈ s, reduceCoeff (x i) := by simp [reduceCoeff, residue_sum hx]

theorem coeff_reduceCoeff (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff f) = residue (coeff i f) := by
  rw [reduceCoeff, residue_of_le hf, coeff_reductionSeries_mk,
    residue_of_le ((norm_coeff_le ..).trans hf)]
  rfl

theorem constantCoeff_reduceCoeff (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff f) = residue (constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_reduceCoeff hf, coeff_zero_eq]

@[simp] theorem reduceCoeff_C (a : R) : reduceCoeff (C a) = PowerSeries.C (residue a) := by
  rw [reduceCoeff, residue_map_of_isometry C, reductionSeries_map_C]
  exact (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

@[simp] theorem reduceCoeff_X : reduceCoeff (X : BoundedSeries R) = PowerSeries.X := by
  rw [reduceCoeff, residue_of_le norm_X_le]
  exact reductionSeries_mk_XBall

theorem reduceCoeff_map (φ : R →+*₁ S) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (map φ f) = PowerSeries.map (ResidueRing.map φ) (reduceCoeff f) := by
  rw [reduceCoeff, residue_map _ hf, reductionSeries_map]; rfl

theorem reduceCoeff_mapHolder {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* ResidueRing S) (hψ : ∀ x, ‖x‖ ≤ 1 → residue (φ x) = ψ (residue x))
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) := by
  ext i
  rw [coeff_reduceCoeff (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
    coeff_reduceCoeff hf]
  exact hψ _ ((norm_coeff_le ..).trans hf)

theorem reduceCoeff_mapFrobenius (p : ℕ) [Fact p.Prime] [CharP R p] [CharP (ResidueRing R) p]
    (n : ℕ) (hf : ‖f‖ ≤ 1) :
    reduceCoeff (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius (ResidueRing R) p n) (reduceCoeff f) := by
  apply reduceCoeff_mapHolder _ _ _ _ hf
  intro x hx
  simp [iterateFrobenius_def, residue_pow hx]

/-! ### Congruence and Tate series -/

theorem reduceCoeff_of_lt (hf : ‖f‖ < 1) : reduceCoeff f = 0 := by
  rw [reduceCoeff, (residue_eq_zero hf.le).mpr hf, map_zero]

theorem reduceCoeff_of_gt (hf : 1 < ‖f‖) : reduceCoeff f = 0 := by
  rw [reduceCoeff, residue_of_gt hf, map_zero]

theorem norm_eq_of_reduceCoeff_ne_zero (hf : reduceCoeff f ≠ 0) : ‖f‖ = 1 :=
  residue_ne_zero.mp (fun h => hf (by rw [reduceCoeff, h, map_zero]))

theorem reduceCoeff_eq_zero (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ∀ i, ‖coeff i f‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [map_zero, coeff_reduceCoeff hf, residue_eq_zero ((norm_coeff_le ..).trans hf)]

theorem reduceCoeff_eq_reduceCoeff (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ∀ i, ‖coeff i f - coeff i g‖ < 1 := by
  rw [PowerSeries.ext_iff]
  exact forall_congr' fun i => by
    rw [coeff_reduceCoeff hf, coeff_reduceCoeff hg]
    exact residue_eq_residue ((norm_coeff_le ..).trans hf) ((norm_coeff_le ..).trans hg)

theorem reduceCoeff_eq_of_norm_sub_lt (h : ‖f - g‖ < 1) : reduceCoeff f = reduceCoeff g := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · have hg : ‖g‖ ≤ 1 := by
      nth_rw 1 [show g = f + -(f - g) by abel]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hf (by simpa only [norm_neg] using h.le))
    exact congrArg residueSeries ((residue_eq_residue hf hg).mpr h)
  · have hg : 1 < ‖g‖ := by
      by_contra! hn
      apply hf.not_ge
      rw [← sub_add_cancel f g]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le hn)
    rw [reduceCoeff_of_gt hf, reduceCoeff_of_gt hg]

theorem IsTate.reduceCoeff_eq_zero (ht : IsTate f) (hf : ‖f‖ ≤ 1) :
    reduceCoeff f = 0 ↔ ‖f‖ < 1 := by rw [BoundedSeries.reduceCoeff_eq_zero hf, ht.norm_lt_iff]

theorem IsTate.reduceCoeff_ne_zero (ht : IsTate f) :
    reduceCoeff f ≠ 0 ↔ ‖f‖ = 1 :=
  ⟨norm_eq_of_reduceCoeff_ne_zero, fun h hz => (ht.reduceCoeff_eq_zero h.le).mp hz |>.ne h⟩

theorem IsTate.reduceCoeff_eq_reduceCoeff (ht : IsTate f) (hu : IsTate g)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ‖f - g‖ < 1 := by
  simp [BoundedSeries.reduceCoeff_eq_reduceCoeff hf hg, (ht.sub hu).norm_lt_iff]

theorem reduceCoeff_ofTate {g : Tate R 1} (hg : ‖g‖ ≤ 1) :
    reduceCoeff (ofTate g) =
      (Tate.reductionEquiv zero_lt_one (residue g) : PowerSeries (ResidueRing R)) := by
  rw [reduceCoeff, residue_map _ hg, reductionSeries_ofTate zero_lt_one]

theorem IsTate.reduceCoeff (ht : IsTate f) : PowerSeries.IsPolynomial (reduceCoeff f) := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · obtain ⟨g,rfl⟩ := ht
    rw [norm_ofTate] at hf
    rw [reduceCoeff_ofTate hf]
    exact PowerSeries.isPolynomial_coe _
  · rw [reduceCoeff_of_gt hf]
    exact .zero

theorem IsPolynomial.reduceCoeff (ht : IsPolynomial f) : PowerSeries.IsPolynomial (reduceCoeff f) :=
  ht.isTate.reduceCoeff

/-! ### Lifting -/

theorem exists_reduceCoeff_support (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧
      ∀ i, PowerSeries.coeff i g = 0 → coeff i f = 0 := by
  have (i : ℕ) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = PowerSeries.coeff i g ∧
      (PowerSeries.coeff i g = 0 → x = 0) := by
    by_cases h : PowerSeries.coeff i g = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨x,hx,hx'⟩ := exists_residue (PowerSeries.coeff i g)
    exact ⟨x, hx, hx', fun h' => (h h').elim⟩
  choose a ha hb hc using this
  let f := ofCoeff a ⟨_, ha⟩
  have hf : ‖f‖ ≤ 1 := norm_le_iff.mpr (by simpa [f])
  refine ⟨f,hf,PowerSeries.ext fun i => ?_, by simpa [f]⟩
  rw [coeff_reduceCoeff hf, coeff_ofCoeff, hb]

theorem exists_reduceCoeff (g : PowerSeries (ResidueRing R)) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g := by
  obtain ⟨f,hf,hg,_⟩ := exists_reduceCoeff_support g
  exact ⟨f,hf,hg⟩

theorem exists_reduceCoeff_isPolynomial {g : PowerSeries (ResidueRing R)} (hg : PowerSeries.IsPolynomial g) :
    ∃ f : BoundedSeries R, ‖f‖ ≤ 1 ∧ reduceCoeff f = g ∧ IsPolynomial f := by
  obtain ⟨f,hf,hfg,h⟩ := exists_reduceCoeff_support g
  exact ⟨f, hf, hfg, isPolynomial_iff_eventually.mpr
    ((PowerSeries.isPolynomial_iff_eventually.mp hg).mono h)⟩

end

/-! ### Naturality for substitutions -/

/-- Induced map of a motion. -/
def reduceCoeffHom (φ : R →+*₁ BoundedSeries S) :
    ResidueRing R →+* PowerSeries (ResidueRing S) :=
  residueSeries.comp (ResidueRing.map φ)

theorem reduceCoeffHom_residue (φ : R →+*₁ BoundedSeries S) {a} (ha : ‖a‖ ≤ 1) :
    reduceCoeffHom φ (residue a) = reduceCoeff (φ a) := by rw [reduceCoeff, residue_map _ ha]; rfl

@[simp] theorem reduceCoeffHom_C :
    reduceCoeffHom C = (PowerSeries.C : ResidueRing R →+* _) :=
  RingHom.ext (reductionSeries_map_C)

theorem reduction_hom_ext {T : Type*} [CommRing T] {F G : ResidueRing (BoundedSeries R) →+* T}
    (h : PowerSeries.AdicallySeparated (F (residue X)))
    (hC : ∀ a, ‖a‖ ≤ 1 → F (residue (C a)) = G (residue (C a)))
    (hX : F (residue X) = G (residue X)) :
    F = G := by
  refine PowerSeries.hom_ext_of_adic_expansion _ (fun a : UnitBall R => residue (C a.val)) ?_ h
    (fun a => hC _ a.norm_le) hX
  intro z
  obtain ⟨f,hf,rfl⟩ := exists_residue z
  refine ⟨residue (tail f), ⟨_, (constantCoeff.norm_le f).trans hf⟩, ?_⟩
  have ht := (tail_norm_le f).trans hf
  rw [← residue_mul norm_X_le ht, ← residue_add]
  · exact congrArg residue (eq_X_mul_tail_add_C f)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans norm_X_le)
  · exact (C.norm_le _).trans ((constantCoeff.norm_le _).trans hf)

theorem reduceCoeff_natural_aux {T : Type*} [CommRing T]
    (ψ : ResidueRing S →+* T) (F : BoundedSeries R →+*₁ S)
    (G : PowerSeries (ResidueRing R) →+* T)
    (h : PowerSeries.AdicallySeparated (G PowerSeries.X))
    (hC : ∀ a, ‖a‖ ≤ 1 → ψ (residue (F (C a))) = G (PowerSeries.C (residue a)))
    (hX : ψ (residue (F X)) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    ψ (residue (F f)) = G (reduceCoeff f) := by
  have : G.comp residueSeries = ψ.comp (ResidueRing.map F) := by
    apply reduction_hom_ext
    · change PowerSeries.AdicallySeparated (G (reduceCoeff X))
      rwa [reduceCoeff_X]
    · intro a ha
      rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F ((C.norm_le _).trans ha)]
      rw [hC a ha, ← reduceCoeff_C]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, ← residue_map F norm_X_le, hX, ← reduceCoeff_X]
      rfl
  rw [residue_map _ hf]
  exact DFunLike.congr_fun this.symm _

theorem reduceCoeff_natural
    (F : BoundedSeries R →+*₁ BoundedSeries S)
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (ResidueRing S))
    (h : PowerSeries.constantCoeff (G PowerSeries.X) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries F G (PowerSeries.adicallySeparated_of_constantCoeff h) hC hX hf

theorem reduceCoeff_reparam₂ (φ : R →+*₁ BoundedSeries S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam₂ φ x f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) (reduceCoeff x) (reduceCoeff f) := by
  refine reduceCoeff_natural _ _ (by simp) ?_ ?_ hf
  · intro a ha; simp [reduceCoeffHom_residue φ ha]
  · rw [reparam₂_X φ hx hx', PowerSeries.reparam₂_X]
    simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff_reparam {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (reparam x f) = PowerSeries.reparam (reduceCoeff x) (reduceCoeff f) := by
  rw [reparam, reduceCoeff_reparam₂ _ hx hx' hf, reduceCoeffHom_C]; rfl

theorem reduceCoeff_extend (φ : R →+*₁ BoundedSeries S)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff (extend φ f) =
      PowerSeries.reparam₂ (reduceCoeffHom φ) PowerSeries.X (reduceCoeff f) := by
  rw [extend, reduceCoeff_reparam₂ φ constantCoeff_X norm_X_le hf, reduceCoeff_X]

theorem IsReversible.isUnit_reduceCoeff {x : BoundedSeries R} (h : IsReversible x) :
    IsUnit (PowerSeries.coeff 1 (reduceCoeff x)) := by
  obtain ⟨y, hy, hxy⟩ := h.linear
  rw [coeff_reduceCoeff h.norm_le]
  apply IsUnit.of_mul_eq_one (residue y)
  rw [← residue_mul ((norm_coeff_le ..).trans h.norm_le) hy, hxy, residue_one]

theorem reduceCoeff_compInverse {x : BoundedSeries R} (h : IsReversible x) :
    reduceCoeff (compInverse x) = PowerSeries.compInverse (reduceCoeff x) := by
  have hx : PowerSeries.constantCoeff (reduceCoeff x) = 0 := by
    simp [constantCoeff_reduceCoeff h.norm_le, h.constantCoeff_eq]
  apply PowerSeries.eq_compInverse_of_reparam_left hx h.isUnit_reduceCoeff
  rw [← reduceCoeff_reparam h.constantCoeff_eq h.norm_le (norm_compInverse_le _),
    reparam_compInverse_left h, reduceCoeff_X]

/-! ### Two variables -/

/-- Reduce the coefficients in both variables of an iterated series. -/
def residueSeries₂ :
    ResidueRing (BoundedSeries (BoundedSeries R)) →+* PowerSeries (PowerSeries (ResidueRing R)) :=
  (PowerSeries.map residueSeries).comp residueSeries

/-- Take the coefficientwise residue of an integral iterated series. -/
def reduceCoeff₂ (f : BoundedSeries (BoundedSeries R)) : PowerSeries (PowerSeries (ResidueRing R)) :=
  PowerSeries.map residueSeries (reduceCoeff f)

theorem reduceCoeff₂_eq (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ f = residueSeries₂ (residue f) := rfl

variable {f g : BoundedSeries (BoundedSeries R)}

@[simp] theorem reduceCoeff₂_zero : reduceCoeff₂ (0 : BoundedSeries (BoundedSeries R)) = 0 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_one : reduceCoeff₂ (1 : BoundedSeries (BoundedSeries R)) = 1 := by
  simp [reduceCoeff₂_eq]

@[simp] theorem reduceCoeff₂_neg (f : BoundedSeries (BoundedSeries R)) :
    reduceCoeff₂ (-f) = -reduceCoeff₂ f := by simp [reduceCoeff₂_eq]

theorem reduceCoeff₂_add (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f + g) =
      reduceCoeff₂ f + reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_add hf hg]

theorem reduceCoeff₂_sub (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f - g) =
      reduceCoeff₂ f - reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_sub hf hg]

theorem reduceCoeff₂_mul (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    reduceCoeff₂ (f * g) =
      reduceCoeff₂ f * reduceCoeff₂ g := by simp [reduceCoeff₂_eq, residue_mul hf hg]

theorem reduceCoeff₂_pow (hf : ‖f‖ ≤ 1) (n : ℕ) : reduceCoeff₂ (f ^ n) = reduceCoeff₂ f ^ n := by
  simp [reduceCoeff₂_eq, residue_pow hf]

theorem coeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) (i : ℕ) :
    PowerSeries.coeff i (reduceCoeff₂ f) = reduceCoeff (coeff i f) := by
  rw [reduceCoeff₂, PowerSeries.coeff_map, coeff_reduceCoeff hf]; rfl

theorem constantCoeff_reduceCoeff₂ (hf : ‖f‖ ≤ 1) :
    PowerSeries.constantCoeff (reduceCoeff₂ f) = reduceCoeff (constantCoeff f) := by
  rw [reduceCoeff₂, PowerSeries.constantCoeff_map_series, constantCoeff_reduceCoeff hf]; rfl

@[simp] theorem reduceCoeff₂_C (x : BoundedSeries R) :
    reduceCoeff₂ (C x) = PowerSeries.C (reduceCoeff x) := by simp [reduceCoeff₂]; rfl

@[simp] theorem reduceCoeff₂_X :
    reduceCoeff₂ (X : BoundedSeries (BoundedSeries R)) = PowerSeries.X := by simp [reduceCoeff₂]

theorem reduceCoeff₂_reparam {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (reparam x f) = PowerSeries.reparam (reduceCoeff₂ x) (reduceCoeff₂ f) := by
  rw [reduceCoeff₂, reduceCoeff_reparam hx hx' hf, PowerSeries.map_reparam]
  · rfl
  · simp [constantCoeff_reduceCoeff hx', hx]

theorem reduceCoeff₂_natural
    (F : BoundedSeries R →+*₁ BoundedSeries (BoundedSeries S))
    (G : PowerSeries (ResidueRing R) →+* PowerSeries (PowerSeries (ResidueRing S)))
    (h : PowerSeries.constantCoeff (PowerSeries.constantCoeff (G PowerSeries.X)) = 0)
    (hC : ∀ a, ‖a‖ ≤ 1 → reduceCoeff₂ (F (C a)) = G (PowerSeries.C (residue a)))
    (hX : reduceCoeff₂ (F X) = G PowerSeries.X)
    {f} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (F f) = G (reduceCoeff f) :=
  reduceCoeff_natural_aux residueSeries₂ F G
    (PowerSeries.adicallySeparated_powerSeries (PowerSeries.adicallySeparated_of_constantCoeff h)) hC hX hf

theorem reduceCoeff₂_translate {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (translate f) = PowerSeries.translate (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) (by simp) _ hf
  simp [reduceCoeff₂_add norm_X_le ((C.norm_le _).trans norm_X_le)]

theorem reduceCoeff₂_map (φ : R →+*₁ BoundedSeries S) {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map φ f) = PowerSeries.map (reduceCoeffHom φ) (reduceCoeff f) := by
  apply reduceCoeff₂_natural _ _ (by simp) _ (by simp) hf
  intro a ha; simp [reduceCoeffHom_residue φ ha]

theorem reduceCoeff₂_map_C {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (map C f) =
      PowerSeries.map PowerSeries.C (reduceCoeff f) := by simp [reduceCoeff₂_map C hf]

theorem reduceCoeff₂_mapHolder {q : ℕ} (φ : R →+* BoundedSeries S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)
    (ψ : ResidueRing R →+* PowerSeries (ResidueRing S))
    (hψ : ∀ x, ‖x‖ ≤ 1 → reduceCoeff (φ x) = ψ (residue x))
    {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (mapHolder φ hφ f) = PowerSeries.map ψ (reduceCoeff f) :=
  PowerSeries.ext fun i => by
    rw [coeff_reduceCoeff₂ (norm_mapHolder_le_one _ _ hf), coeff_mapHolder, PowerSeries.coeff_map,
      coeff_reduceCoeff hf]
    exact hψ _ ((norm_coeff_le ..).trans hf)

/-! ## Triviality on reduction -/

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- On each element of the unit ball, the series reduces coefficientwise to the
constant series given by its residue. Positive-degree coefficient norms can
still have supremum one. -/
def HasTrivialReduction (τ : E →+*₁ BoundedSeries E) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → reduceCoeff (τ x) = PowerSeries.C (residue x)

/-- Uniform distance less than one from the constant embedding implies trivial reduction. -/
theorem HasTrivialReduction.of_dist_lt_one {τ : E →+*₁ BoundedSeries E} (h : dist τ C < 1) :
    HasTrivialReduction τ := by
  intro x hx
  rw [← reduceCoeff_C]
  apply reduceCoeff_eq_of_norm_sub_lt
  exact (τ.norm_sub_le C x).trans_lt ((mul_le_of_le_one_right dist_nonneg hx).trans_lt h)

end OAI.Analysis.Nonarchimedean.BoundedSeries
