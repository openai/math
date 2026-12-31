module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# A maximum determinant argument

For sensing (Sense.5). Think of a test class of inputs `x`, sampled
with allowed noise: feasible pairs `R x y` of test input and sample vector.
Assume:

* `R` closed under addition and tame scalar multiplication.
* All feasible samples satisfy the same power upper bound.
* Every vector up to the noise budget is a feasible sample on zero input.

We find finitely many test inputs and a linear analysis map, with good
residual for every test pair. Basically use as basis of sample space a
tuple of feasible samples maximizing volume (up to slight loss).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Sense

set_option autoImplicit false

open Module
open scoped Accelerate FastAdditive

variable {K : Scale} {noise slack bound : ℝ} {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Feasible (K : Scale) (R : (ℋ X) → (ℋ Y) → Prop) : Prop where
  zero : R 0 0
  add {x x' : ℋ X} {y y' : ℋ Y} : R x y → R x' y' → R (x+x') (y+y')
  smul {x : ℋ X} {y : ℋ Y} {a : ℋ ℝ} : K.Bd 0 a → R x y → R (a • x) (a • y)
  -- Congruence in y
  congr {x : ℋ X} {y y' : ℋ Y} : R x y → Ev (y = y') → R x y'

variable {R : (ℋ X) → (ℋ Y) → Prop} {ι : Type*}

section
variable [Fintype ι]

theorem Feasible.sum (h : Feasible K R) {x : ℋ (ι → X)} {y : ℋ (ι → Y)}
    (hxy : ∀ i, R (x i) (y i)) :
    R (∑ i, x i) (∑ i, y i) := by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact Finset.sum_hom_rel h.zero fun i _ _ => h.add (hxy i)

theorem Feasible.residual (h : Feasible K R) (hs : 0 ≤ slack)
    {x : ℋ X} {y : ℋ Y} {X₀ : ℋ (ι → X)} {Y₀ : ℋ (ι → Y)}
    (hxy : R x y) (h₀ : ∀ i, R (X₀ i) (Y₀ i))
    {c : ℋ (ι → ℝ)} (hc : K.Bd slack c) :
    R (K.val ^ (-slack) • (x - ∑ i, c i • X₀ i))
      (K.val ^ (-slack) • (y - ∑ i, c i • Y₀ i)) := by
  simp only [smul_sub, Finset.smul_sum, smul_smul]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← neg_smul]
  refine h.add (h.smul ((K.pow_mag _).bd.mono (neg_nonpos.mpr hs)) hxy)
    (h.sum (fun i => h.smul ?_ (h₀ i)))
  exact ((K.pow_mag _).bd.mul (hc.coord i)).neg.mono (neg_add_cancel _).le

end

/-- Build the relation from an approximately linear measurement with noise. -/
theorem feasible_measured (test : (ℋ X) → Prop) (S : ℋ (X → Y))
    (zero : test 0)
    (add : ∀ x x' : ℋ X, test x → test x' → test (x+x') ∧
      K.Bd noise (S (x+x') - (S x + S x')))
    (smul : ∀ (a : ℋ ℝ) (x : ℋ X), K.Bd 0 a → test x → test (a • x) ∧
      K.Bd noise (S (a • x) - a • S x)) :
    Feasible K (fun (x : ℋ X) (y : ℋ Y) => test x ∧ K.Bd noise (S x - y)) := by
  constructor
  · exact ⟨zero, by simpa only [zero_smul] using (smul 0 0 .zero zero).2⟩
  · rintro x x' y y' ⟨hx, he⟩ ⟨hx', he'⟩
    obtain ⟨hx, hS⟩ := add x x' hx hx'
    refine ⟨hx, (hS.add (he.add he')).congr (Ev.all ?_)⟩
    intro
    rw [sub_add_sub_comm, sub_add_sub_cancel]
  · rintro x y a ha ⟨hx, he⟩
    obtain ⟨hx, hS⟩ := smul a x ha hx
    refine ⟨hx, (hS.add ((ha.smul he).mono (zero_add _).le)).congr (Ev.all ?_)⟩
    intro
    rw [smul_sub, sub_add_sub_cancel]
  · rintro x y y' ⟨hx, he⟩ hy
    exact ⟨hx, he.congr (hy.mono fun h => congrArg _ h)⟩

section Coordinates
variable [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ Y)

private theorem coordinates (v : ι → Y) (hv : e.det v ≠ 0) :
    ∃ L : Y →L[ℝ] (ι → ℝ), ∀ y,
      (∑ i, L y i • v i) = y ∧ ∀ i, L y i =
        e.det (Function.update v i y) / e.det v := by
  have := Module.Finite.of_basis e
  obtain ⟨h₁, h₂⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hv)
  let b := Basis.mk h₁ h₂.ge
  refine ⟨b.equivFun.toLinearMap.toContinuousLinearMap, fun y => ⟨?_, fun i => ?_⟩⟩
  · change (∑ i, b.repr y i • v i) = y
    simpa only [b, Basis.coe_mk] using b.sum_repr y
  · change b.coord i y = _
    rw [eq_div_iff hv, mul_comm]
    exact DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update h₁ h₂.ge i) y

private theorem det_scale (a : ℝ) (v : ι → Y) :
    e.det (a • v) = a ^ Fintype.card ι * e.det v := by
  simpa only [Finset.prod_const, Finset.card_univ] using!
    e.det.toMultilinearMap.map_smul_univ (fun _ => a) v

private theorem volume {v : ℋ (ι → Y)} (hv : ∀ i, K.Bd bound (v i)) :
    K.Bd (bound * Fintype.card ι) (e.det v) := by
  let vol : ContinuousMultilinearMap ℝ (fun _ : ι => Y) ℝ :=
    ⟨e.det.toMultilinearMap, e.continuous_toMatrix.matrix_det⟩
  change K.Bd _ (vol v)
  exact ((K.const_bd vol).cmlm_apply (Scale.Bd.pi hv)).mono (zero_add _).le

private theorem near_max (hs : 0 < slack)
    (P : (ℋ Y) → Prop)
    (noise_floor : ∀ y : ℋ Y, K.Bd noise y → P y)
    (bounded : ∀ y : ℋ Y, P y → K.Bd bound y) :
    ∃ v : ℋ (ι → Y), (∀ i, P (v i)) ∧ ∃ b, K.Lo b (e.det v) ∧
      ∀ w : ℋ (ι → Y), (∀ i, P (w i)) → K.Bd (b + slack) (e.det w) := by
  let S : Set ℝ := {b | ∃ v : ℋ (ι → Y), (∀ i, P (v i)) ∧ K.Lo b (e.det v)}
  have lower : S.Nonempty := by
    refine ⟨noise * Fintype.card ι, K.val ^ noise • (e : ι → Y), fun i => noise_floor _ ?_, ?_⟩
    · exact ((K.pow_mag _).bd.smul (K.const_bd _)).mono (add_zero _).le
    · simp only [det_scale, Basis.det_self, mul_one]
      exact (K.pow_mag _).lo.pow _
  have upper : BddAbove S := by
    refine ⟨bound * Fintype.card ι, ?_⟩
    rintro b ⟨v, hv, hlo⟩
    exact hlo.le (volume e (fun i => bounded _ (hv i)))
  obtain ⟨b, ⟨v, hv, hlo⟩, hb⟩ := exists_lt_of_lt_csSup lower (sub_lt_self _ hs)
  refine ⟨v, hv, b, hlo, ?_⟩
  intro w hw
  by_contra h
  exact ((sub_lt_iff_lt_add.mp hb).not_ge (le_csSup upper
    ⟨w, hw, (K.bd_or_lo ..).resolve_left h⟩))

end Coordinates

variable [Fintype ι]

/-- Test inputs `base` and analysis map `read` so that, after mild
rescaling, the residual is also a test input, with sample zero feasible. -/
structure Compressed (K : Scale) (noise slack : ℝ) (R : (ℋ X) → (ℋ Y) → Prop)
    (base : ℋ (ι → X)) (read : ℋ (Y →L[ℝ] ι → ℝ)) : Prop where
  column (i : ι) : ∃ y : ℋ Y, R (base i) y
  bd : K.Bd (slack-noise) read
  coeff {x : ℋ X} {y : ℋ Y} : R x y → K.Bd slack (read y)
  residual {x : ℋ X} {y : ℋ Y} : R x y →
    R (K.val ^ (-slack) • (x - ∑ i, read y i • base i)) 0

theorem compress (e : Basis ι ℝ Y) (hs : 0 < slack) (h : Feasible K R)
    (noise_floor : ∀ y : ℋ Y, K.Bd noise y → R 0 y)
    (bounded : ∀ (x : ℋ X) (y : ℋ Y), R x y → K.Bd bound y) :
    ∃ (base : ℋ (ι → X)) (read : ℋ (Y →L[ℝ] ι → ℝ)),
      Compressed K noise slack R base read := by
  classical
  let P (y : ℋ Y) := ∃ x : ℋ X, R x y
  obtain ⟨v, hv, b, hlo, hup⟩ := near_max e hs P (fun y hy => ⟨0, noise_floor _ hy⟩)
    (fun y hy => hy.elim fun x => bounded x y)
  obtain ⟨read, key⟩ := Ev.exists_iff.mp (hlo.ne_zero.mono fun hn => coordinates e _ hn)
  choose base hbase using hv
  -- Cramer's rule and near-maximality: coordinates have growth at most slack.
  have point (x : ℋ X) (y : ℋ Y) (hxy : R x y) (i : ι) : K.Bd slack (read y i) := by
    have upper := hup (Function.update v i y) (by
      intro j
      rcases eq_or_ne j i with rfl | hne
      · simp only [Function.update_self]
        exact ⟨x, hxy⟩
      · simp only [Function.update_of_ne hne]
        exact ⟨_, hbase j⟩)
    exact ((upper.div hlo).mono (add_sub_cancel_left ..).le).congr
      (key.mono fun hk => ((hk y).2 i).symm)
  have hc {x : ℋ X} {y : ℋ Y} (hxy : R x y) : K.Bd slack (read y) := Scale.Bd.pi (point x y hxy)
  refine ⟨fun i => base i, read, fun i => ⟨_, hbase i⟩, ?_, hc, ?_⟩
  · exact .of_clm_scaled (fun y hy => hc (noise_floor y hy))
  · intro x y hxy
    refine h.congr (h.residual hs.le hxy hbase (hc hxy)) ?_
    evt [key]
    rw [(key y).1, sub_self, smul_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Sense
