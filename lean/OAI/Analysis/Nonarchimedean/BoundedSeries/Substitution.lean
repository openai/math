module

public import OAI.RingTheory.PowerSeries.Polynomial
public import OAI.Analysis.Nonarchimedean.BoundedSeries.Reduction

/-!
# Substitution in bounded power series

A series in the unit ball with zero constant term defines a contractive
substitution. If its linear coefficient has a contractive inverse, the formal
composition inverse is bounded as well. Translation by a second variable gives
a homomorphism to iterated bounded series.
-/

@[expose] public section

noncomputable section

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

/-! ### Properties of substitution -/

theorem coeff_X_pow (i j : ℕ) :
    coeff i ((X : BoundedSeries R)^j) = if i = j then 1 else 0 := by
  rw [← coeff_toPowerSeries, map_pow, toPowerSeries_X, PowerSeries.coeff_X_pow]

theorem coeff_succ_X_mul (n : ℕ) (f : BoundedSeries R) :
    coeff (n+1) (X * f) = coeff n f := by
  rw [← coeff_toPowerSeries, map_mul, toPowerSeries_X, PowerSeries.coeff_succ_X_mul]; rfl

/-- Remove the constant term and divide by the formal variable. -/
def tail (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => coeff (n+1) f) ⟨_, fun _ => norm_coeff_le ..⟩

@[simp] theorem coeff_tail (f : BoundedSeries R) (n) : coeff n (tail f) = coeff (n+1) f :=
  coeff_ofCoeff ..

theorem tail_norm_le (f : BoundedSeries R) : ‖tail f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr (by simp only [coeff_tail]; exact fun _ => norm_coeff_le ..)

theorem eq_X_mul_tail_add_C (f : BoundedSeries R) :
    f = X * tail f + C (constantCoeff f) := by
  apply toPowerSeries_injective
  simpa [tail] using PowerSeries.eq_X_mul_shift_add_const (toPowerSeries f)

/-! ### Uniqueness -/

theorem adicallySeparated {x : BoundedSeries R} (h : PowerSeries.AdicallySeparated (constantCoeff x)) :
    PowerSeries.AdicallySeparated x := by
  intro z hz
  apply toPowerSeries_injective
  rw [map_zero]
  apply PowerSeries.adicallySeparated_powerSeries (x := toPowerSeries x) h
  exact fun n => by simpa using map_dvd toPowerSeries (hz n)

theorem adicallySeparated_of_constantCoeff {x : BoundedSeries R} (h : constantCoeff x = 0) :
    PowerSeries.AdicallySeparated x :=
  adicallySeparated (h.symm ▸ PowerSeries.adicallySeparated_zero)

theorem ringHom_ext_adicallySeparated {A : Type*} [CommRing A] {f g : BoundedSeries R →+* A}
    (h : PowerSeries.AdicallySeparated (f X))
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  PowerSeries.hom_ext_of_adic_expansion _ _ (fun z => ⟨_, _, eq_X_mul_tail_add_C z⟩) h hc hx

theorem ringHom_ext_of_constantCoeff {f g : BoundedSeries R →+* BoundedSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated_of_constantCoeff h) hc hx

theorem ringHom_ext_of_constantCoeff₂ {f g : BoundedSeries R →+* BoundedSeries (BoundedSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated (adicallySeparated_of_constantCoeff h)) hc hx

theorem hom_ext_of_constantCoeff {f g : BoundedSeries R →+*₁ BoundedSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

theorem hom_ext_of_constantCoeff₂ {f g : BoundedSeries R →+*₁ BoundedSeries (BoundedSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff₂ h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

/-! ### Reparametrization -/

omit [IsUltrametricDist S] in
private theorem norm_mul_pow_le {y : S} (hy : ‖y‖ ≤ 1) (a : S) (i : ℕ) :
    ‖a*y^i‖ ≤ ‖a‖ := by
  induction i with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, ← mul_assoc]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

open Classical in
/-- Substitute x (with zero constant term and norm at most 1),
mapping coefficients by φ. On invalid input uses zero as the new variable. -/
def reparam₂ (φ : R →+*₁ BoundedSeries S) (x : BoundedSeries S) :
    BoundedSeries R →+*₁ BoundedSeries S :=
  if hx : constantCoeff x = 0 ∧ ‖x‖ ≤ 1 then
    mkHom ((PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom)
      (toPowerSeries x)).comp toPowerSeries) (by
      intro f n
      rw [RingHom.comp_apply, PowerSeries.coeff_reparam₂ _ (show
        PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx.1)]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [coeff_toPowerSeries, RingHom.comp_apply, ← map_pow, ← map_mul, coeff_toPowerSeries]
      exact (norm_coeff_le ..).trans ((norm_mul_pow_le hx.2 _ i).trans
        ((φ.norm_le _).trans (norm_coeff_le ..))))
  else φ.comp constantCoeff

@[simp] theorem reparam₂_C (φ : R →+*₁ BoundedSeries S) (x) (a) :
    reparam₂ φ x (C a) = φ a := by
  apply toPowerSeries_injective
  unfold reparam₂
  split <;> simp

theorem toPowerSeries_reparam₂ (φ : R →+*₁ BoundedSeries S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam₂ φ x f) =
      PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom) (toPowerSeries x) (toPowerSeries f) := by
  rw [reparam₂, dite_eq_left ⟨hx,hx'⟩]; rfl

theorem reparam₂_X (φ : R →+*₁ BoundedSeries S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam₂ φ x X = x := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam₂ φ hx hx', toPowerSeries_X, PowerSeries.reparam₂_X]
  exact hx

theorem coeff_reparam₂ (φ : R →+*₁ BoundedSeries S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam₂ φ x f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * x^i) := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam₂ φ hx hx', PowerSeries.coeff_reparam₂]
  · simp only [RingHom.comp_apply, ← map_pow toPowerSeries, ← map_mul toPowerSeries,
      coeff_toPowerSeries]
    rfl
  · exact hx

@[simp] theorem constantCoeff_reparam₂ (φ : R →+*₁ BoundedSeries S) (x) (f) :
    constantCoeff (reparam₂ φ x f) = constantCoeff (φ (constantCoeff f)) := by
  rw [← constantCoeff_toPowerSeries]
  unfold reparam₂
  split <;> simp

/-- Substitute `x` for the variable, using zero if `x` is inadmissible. -/
def reparam (x : BoundedSeries R) : BoundedSeries R →+*₁ BoundedSeries R :=
  reparam₂ C x

@[simp] theorem reparam_C (x : BoundedSeries R) (a) : reparam x (C a) = C a :=
  reparam₂_C ..

theorem reparam_X {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam x X = x :=
  reparam₂_X _ hx hx'

@[simp] theorem constantCoeff_reparam (x f : BoundedSeries R) :
    constantCoeff (reparam x f) = constantCoeff f := by simp [reparam]

theorem toPowerSeries_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam x f) = PowerSeries.reparam (toPowerSeries x) (toPowerSeries f) :=
  toPowerSeries_reparam₂ C hx hx' f

theorem coeff_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam x f) =
      ∑ i ∈ Finset.range (n+1), coeff i f * coeff n (x^i) := by
  simp [reparam, coeff_reparam₂ _ hx hx']

@[simp] theorem reparam_id [NormOneLeOne R] :
    reparam (X : BoundedSeries R) = ContractiveHom.id _ := by
  apply hom_ext_of_constantCoeff <;> simp [reparam_X, norm_X_le]

theorem map_reparam (φ : R →+*₁ S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    map φ (reparam x f) = reparam (map φ x) (map φ f) := by
  have hmx : constantCoeff (map φ x) = 0 := by simp [hx]
  have : (map φ).comp (reparam x) = (reparam (map φ x)).comp (map φ) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hx hx', reparam_X hmx (((map φ).norm_le _).trans hx'), hx]
  exact DFunLike.congr_fun this f

theorem reparam_reparam (x : BoundedSeries R) {y}
    (hy : constantCoeff y = 0) (hy' : ‖y‖ ≤ 1) (f) :
    reparam x (reparam y f) = reparam (reparam x y) f := by
  have h : constantCoeff (reparam x y) = 0 := by simp [hy]
  have : (reparam x).comp (reparam y) = reparam (reparam x y) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hy hy', reparam_X h (((reparam x).norm_le _).trans hy'), hy]
  exact DFunLike.congr_fun this f

theorem toPowerSeries_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    toPowerSeries (reparam (X^q) f) = PowerSeries.expand q hq (toPowerSeries f) := by
  rw [toPowerSeries_reparam, map_pow, toPowerSeries_X, PowerSeries.reparam_X_pow hq]
  · simp [hq]
  · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)

theorem coeff_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) (m : ℕ) :
    coeff m (reparam (X^q) f) = if q ∣ m then coeff (m/q) f else 0 := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam_X_pow hq, PowerSeries.coeff_expand,
    coeff_toPowerSeries]

theorem norm_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    ‖reparam (X^q) f‖ = ‖f‖ := by
  refine le_antisymm ((reparam _).norm_le _) (norm_le_iff.mpr fun n => ?_)
  simpa [coeff_reparam_X_pow hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using
    norm_coeff_le (reparam (X^q) f) (q*n)

/-! ### Invertible substitutions -/

structure IsReversible (x : BoundedSeries R) : Prop where
  constantCoeff_eq : constantCoeff x = 0
  norm_le : ‖x‖ ≤ 1
  linear : ∃ y : R, ‖y‖ ≤ 1 ∧ coeff 1 x * y = 1

theorem isReversible_of_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {x : BoundedSeries K}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (hu : ‖coeff 1 x‖ = 1) : IsReversible x :=
  ⟨hx, hx', (coeff 1 x)⁻¹, by simp [hu],
    mul_inv_cancel₀ (norm_pos_iff.mp (hu.symm ▸ one_pos))⟩

theorem IsReversible.isUnit {x : BoundedSeries R} (h : IsReversible x) : IsUnit (coeff 1 x) := by
  obtain ⟨y,_,hy⟩ := h.linear
  exact .of_mul_eq_one y hy

theorem IsReversible.map {x : BoundedSeries R} (h : IsReversible x) (φ : R →+*₁ S) :
    IsReversible (map φ x) := by
  obtain ⟨y,hy,hxy⟩ := h.linear
  exact ⟨by simp [h.constantCoeff_eq], ((BoundedSeries.map φ).norm_le _).trans h.norm_le, φ y,
    (φ.norm_le _).trans hy, by simp [← map_mul, hxy]⟩

section
variable [NormOneLeOne R]

open Classical in
/-- Compositional inverse (when the linear coefficient is an invertible ball element). -/
def compInverse (x : BoundedSeries R) : BoundedSeries R :=
  if h : IsReversible x then
    (ballEquiv.symm (PowerSeries.compInverse (ballEquiv ⟨x,h.norm_le⟩))).val
  else 0

theorem norm_compInverse_le (x : BoundedSeries R) : ‖compInverse x‖ ≤ 1 := by
  unfold compInverse
  split
  · exact UnitBall.norm_le _
  simp

@[simp] theorem constantCoeff_compInverse (x : BoundedSeries R) :
    constantCoeff (compInverse x) = 0 := by
  rw [← constantCoeff_toPowerSeries]
  unfold compInverse
  split <;> simp

variable {x : BoundedSeries R} (h : IsReversible x)
include h

theorem toPowerSeries_compInverse : toPowerSeries (compInverse x) = PowerSeries.compInverse
    (toPowerSeries x) := by
  rw [compInverse, dite_eq_left h, toPowerSeries_ballEquiv_symm, PowerSeries.map_compInverse]
  · rfl
  · exact UnitBall.ext h.constantCoeff_eq
  · obtain ⟨y,hy,hxy⟩ := h.linear
    exact IsUnit.of_mul_eq_one ⟨y,hy⟩ (UnitBall.ext hxy)

theorem reparam_compInverse_left : reparam x (compInverse x) = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam h.constantCoeff_eq h.norm_le, toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_left (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_right : reparam (compInverse x) x = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
    toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_right (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_leftInverse :
    Function.LeftInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ h.constantCoeff_eq h.norm_le, reparam_compInverse_right h, reparam_id]
  rfl

theorem reparam_compInverse_rightInverse :
    Function.RightInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ (constantCoeff_compInverse _) (norm_compInverse_le _),
    reparam_compInverse_left h, reparam_id]
  rfl

theorem norm_reparam (f) : ‖reparam x f‖ = ‖f‖ := by
  apply le_antisymm ((reparam _).norm_le _)
  simpa only [reparam_compInverse_leftInverse h f] using (reparam (compInverse x)).norm_le (reparam x f)

theorem map_compInverse [NormOneLeOne S] (φ : R →+*₁ S) :
    map φ (compInverse x) = compInverse (map φ x) := by
  apply (reparam_compInverse_leftInverse (h.map φ)).injective
  rw [← map_reparam φ h.constantCoeff_eq h.norm_le, reparam_compInverse_left h,
    reparam_compInverse_left (h.map φ), map_X]

end

/-! ### Translation -/

/-- Forget the norm bounds on both variables of an iterated series. -/
def toPowerSeries₂ :
    BoundedSeries (BoundedSeries R) →+* PowerSeries (PowerSeries R) :=
  (PowerSeries.map toPowerSeries).comp toPowerSeries

@[simp] theorem coeff_toPowerSeries₂ (i) (f : BoundedSeries (BoundedSeries R)) :
    PowerSeries.coeff i (toPowerSeries₂ f) = toPowerSeries (coeff i f) := rfl

theorem toPowerSeries₂_injective :
    Function.Injective (toPowerSeries₂ (R := R)) := by
  intro x y h
  exact ext fun i => toPowerSeries_injective
    (show PowerSeries.coeff i (toPowerSeries₂ x) = _ from congrArg _ h)

@[simp] theorem toPowerSeries₂_C (a : BoundedSeries R) :
    toPowerSeries₂ (C a) = PowerSeries.C (toPowerSeries a) := by simp [toPowerSeries₂]

@[simp] theorem toPowerSeries₂_X :
    toPowerSeries₂ (R := R) X = PowerSeries.X := by simp [toPowerSeries₂]

theorem lift_translate :
    ∃ φ : BoundedSeries R →+*₁ BoundedSeries (BoundedSeries R), ∀ f,
      toPowerSeries₂ (φ f) = PowerSeries.translate (toPowerSeries f) := by
  have (f : BoundedSeries R) :
      ∃ g, toPowerSeries₂ g = PowerSeries.translate (toPowerSeries f) ∧ ‖g‖ ≤ ‖f‖ := by
    let s i := PowerSeries.coeff i (PowerSeries.translate (toPowerSeries f))
    have hs i j : ‖PowerSeries.coeff j (s i)‖ ≤ ‖f‖ := by
      rw [PowerSeries.coeff_coeff_translate, ← nsmul_eq_mul, coeff_toPowerSeries]
      exact (IsUltrametricDist.norm_nsmul_le ..).trans (norm_coeff_le ..)
    let a i := ofPowerSeries (s i) ⟨_, hs i⟩
    have ha i : ‖a i‖ ≤ ‖f‖ := norm_le_iff.mpr (hs i)
    refine ⟨ofCoeff a ⟨_,ha⟩, PowerSeries.ext fun i => ?_, norm_le_iff.mpr fun i => ?_⟩
    · rw [coeff_toPowerSeries₂, coeff_ofCoeff]; rfl
    · rw [coeff_ofCoeff]; exact ha i
  choose g hg hn using this
  refine ⟨{ toFun := g
            norm_le' := hn
            map_one' := ?_
            map_zero' := ?_
            map_add' := fun _ _ => ?_
            map_mul' := fun _ _ => ?_ }, hg⟩
  all_goals apply toPowerSeries₂_injective; simp [hg]

/-- Send `f(X)` to `f(X + Y)` as an iterated series. -/
def translate : BoundedSeries R →+*₁ BoundedSeries (BoundedSeries R) :=
  lift_translate.choose

@[simp] theorem toPowerSeries₂_translate (f : BoundedSeries R) :
    toPowerSeries₂ (translate f) = PowerSeries.translate (toPowerSeries f) :=
  lift_translate.choose_spec f

theorem coeff_coeff_translate (f : BoundedSeries R) (i j : ℕ) :
    coeff j (coeff i (translate f)) = (i+j).choose i * coeff (i+j) f := by
  rw [← coeff_toPowerSeries, ← coeff_toPowerSeries₂, toPowerSeries₂_translate,
    PowerSeries.coeff_coeff_translate, coeff_toPowerSeries]

@[simp] theorem translate_C (a : R) : translate (C a) = C (C a) := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem translate_X : translate (X : BoundedSeries R) = X + C X := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem constantCoeff_translate (f : BoundedSeries R) :
    constantCoeff (translate f) = f := by
  have : constantCoeff.comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem map_constantCoeff_translate (f : BoundedSeries R) :
    map constantCoeff (translate f) = f := by
  have : (map constantCoeff).comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

theorem map_translate (φ : R →+*₁ S) (f : BoundedSeries R) :
    map (map φ) (translate f) = translate (map φ f) := by
  have : (map (map φ)).comp translate = translate.comp (map φ) := by
    apply hom_ext_of_constantCoeff₂ <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem norm_translate (f : BoundedSeries R) : ‖translate f‖ = ‖f‖ :=
  le_antisymm (translate.norm_le _) (by simpa using constantCoeff.norm_le (translate f))

end OAI.Analysis.Nonarchimedean.BoundedSeries
