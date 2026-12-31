module

public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.BTDefs
public import Mathlib.Analysis.Normed.Lp.PiLp
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Finite product geometry

Build BT structure on a lattice order-isomorphic to a finite product.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BT.FiniteProduct

open Geometry.Langlands

open MeasureTheory

variable {I : Type*} [Fintype I] {X : I → Type*} {Y : Type*}
  [∀ i, Lattice (X i)] [Lattice Y] (e : Y ≃o ∀ i, X i)

section Valuation

variable [∀ i, Ranked (X i)]

@[instance_reducible]
def ranked : Ranked Y where
  rk y := ∑ i, rk (e y i)
  rk_strictMono _ _ h := by
    obtain ⟨h', i, hi⟩ := Pi.lt_def.mp (e.strictMono h)
    exact Finset.sum_lt_sum (fun i _ => rk_mono (h' i))
      ⟨i, Finset.mem_univ _, rk_strictMono hi⟩
  rk_sup_add_rk_inf x y := by
    simp [← Finset.sum_add_distrib, rk_sup_add_rk_inf]

theorem gap_eq (x y : Y) :
    letI := ranked e
    gap x y = ∑ i, gap (e x i) (e y i) := by
  change (∑ i, rk (e x i)) - (∑ i, rk (e (x ⊓ y) i)) = _
  simp [gap, Finset.sum_sub_distrib]

variable [∀ i, BT (X i)]

def shiftProd (x : Y) (t : ℝ) : Y :=
  e.symm fun i => shift (e x i) t

omit [Fintype I] in
@[simp] theorem e_shiftProd (x t i) : e (shiftProd e x t) i = shift (e x i) t := by
  simp [shiftProd]

@[instance_reducible]
def bt : letI := ranked e; BT Y :=
  letI := ranked e
  { mass := ∑ i, mass (X i)
    mass_nonneg := Finset.sum_nonneg fun _ _ => mass_nonneg
    shift := shiftProd e
    shift_zero x := e.injective (by ext; simp)
    shift_shift x s t := e.injective (by ext; simp)
    shift_mono h k := by
      rw [← e.le_iff_le]; intro i
      simp only [e_shiftProd]
      exact shift_mono (e.monotone h i) k
    rk_shift x t := by
      change ∑ i, rk (e (shiftProd e x t) i) = (∑ i, rk (e x i)) + _
      simp [rk_shift, Finset.sum_add_distrib, Finset.sum_mul]
    integrable_gap x y := by
      simp only [gap_eq e, e_shiftProd]
      exact integrable_finsetSum _ (fun _ _ => integrable_gap ..) }

end Valuation

variable [∀ i, MetricSpace (X i)]

def repr : Y ≃ PiLp 2 X :=
  e.toEquiv.trans (WithLp.equiv ..).symm

@[instance_reducible]
def metric : MetricSpace Y :=
  MetricSpace.induced (repr e) (repr e).injective inferInstance

theorem complete [∀ i, CompleteSpace (X i)] :
    letI := metric e
    CompleteSpace Y := by
  let := metric e
  let f : Y ≃ᵢ PiLp 2 X := ⟨repr e, fun _ _ => rfl⟩
  let g : Y ≃ᵤ PiLp 2 X :=
    ⟨f.toEquiv, f.isometry.uniformContinuous, f.symm.isometry.uniformContinuous⟩
  exact g.completeSpace_iff.mpr inferInstance

theorem dist_sq (x y : Y) : letI := metric e
    dist x y ^ 2 = ∑ i, dist (e x i) (e y i) ^ 2 := by
  change dist (repr e x) (repr e y) ^ 2 = _
  have h : dist (repr e x) (repr e y) = √(∑ i, dist (e x i) (e y i) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num)]
    simp [Real.sqrt_eq_rpow]
    rfl
  rw [h, Real.sq_sqrt]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

open Set

private def hinge {Z : Type*} [Lattice Z] [Ranked Z] [BT Z] (x y : Z) : ℝ :=
  ∫ t in Ici 0, gap x (shift y t)

private theorem raw_sq {Z : Type*} [Lattice Z] [Ranked Z] [BT Z] (x y : Z) :
    d₂ x y ^ 2 = 2 * (hinge y x + hinge x y) := by
  have h (a b : Z) : 0 ≤ hinge a b := integral_nonneg fun _ => gap_nonneg ..
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (add_nonneg (h ..) (h ..)))

theorem btMetric [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, BTMetric (X i)] :
    letI := ranked e
    letI := bt e
    letI := metric e
    BTMetric Y := by
  let := ranked e
  let := bt e
  let := metric e
  have h (x y : Y) : hinge x y = ∑ i, hinge (e x i) (e y i) := by
    change (∫ t in Ici 0, gap x (shiftProd e y t)) = _
    simp only [gap_eq e, e_shiftProd]
    exact integral_finsetSum _ (fun _ _ => integrable_gap ..)
  constructor
  intro x y
  apply (sq_eq_sq₀ dist_nonneg (show 0 ≤ d₂ x y from Real.sqrt_nonneg _)).mp
  rw [dist_sq e, raw_sq, h, h, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [dist_eq_d₂, raw_sq]

private theorem cmp [∀ i, CAT0 (X i)] (x y : Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    letI := metric e
    IsComparisonPoint x y t (e.symm fun i => interp (e x i) (e y i) t) := by
  let := metric e
  intro z
  simp only [dist_sq e, OrderIso.apply_symm_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => comparison_interp _ _ ht ht' _

theorem cat [∀ i, CAT0 (X i)] : letI := metric e; CAT0 Y := by
  let := metric e
  exact ⟨fun x y _ ht ht' => ⟨_, cmp e x y ht ht'⟩⟩

variable [Zero Y] [∀ i, Zero (X i)] [∀ i, BTCone (X i)]

private theorem radial (h0 : e 0 = 0) (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    letI := metric e
    IsRadialPoint x t (e.symm fun i => dilate t (e x i)) := by
  let := metric e
  constructor
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
    simp only [mul_pow, dist_sq e, OrderIso.apply_symm_apply, h0, Pi.zero_apply, Finset.mul_sum,
      dist_dilate_zero _ ht]
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    simp only [mul_pow, dist_sq e, OrderIso.apply_symm_apply, h0, Pi.zero_apply, Finset.mul_sum,
      dist_dilate_self _ ht]

theorem cone (h0 : e 0 = 0) : letI := metric e; BTCone Y := by
  let := metric e
  have := cat e
  have : CAT0Cone Y := {
    radial x _ ht := ⟨_, radial e h0 x ht⟩
    similar x y t ht ht' := by
      apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
      rw [← (cmp e 0 x ht ht').eq ht ht', ← (cmp e 0 y ht ht').eq ht ht']
      simp only [dist_sq e, h0, OrderIso.apply_symm_apply, Pi.zero_apply,
        CAT0Cone.similar _ _ _ ht ht', mul_pow, Finset.mul_sum]
  }
  constructor
  intro t x y h
  have ht := le_max_right t 0
  rw [← dilate_clamp, ← dilate_clamp t y, ← (radial e h0 x ht).eq ht,
    ← (radial e h0 y ht).eq ht]
  exact e.symm.monotone fun i => BTCone.dilate_mono _ (e.monotone h i)

end OAI.NumberTheory.Langlands.BT.FiniteProduct
