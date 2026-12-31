module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolvePaceField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide.Deck

-- internal

/-!
# Local operators, conservation, regularity

* `D` is the divergence on densities, normalized by Euclidean radius.
  Obtain closed formulas for `D, Z` and the variation of `D` (resolvent for
  precise differences in the metric).
* Bianchi for `D` follows from tensor Bianchi. For linearized Bianchi,
  vary in the metric and commute the spatial and parameter derivatives.
* The adjoint relation between `D` and `Z` uses the radial weight in
  integration by parts over a dyadic period.
* Uniform estimates use the dyadic product and derivative calculus;
  notably at possibly negative output order.
* Finally, stability under local jet convergence; here avoid
  symmetry assumptions on metric sequences by writing varied connection
  as smooth function of first-order data.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est TensRing

variable {g g' h f : Met} {x : X 4}

/-! ## Algebraic identities -/

theorem D_zero : D g f 0 = 0 := /-impl-/ by simp [D]

theorem Z_zero (u : Vec) : Z g u 0 = 0 := /-impl-/ by simp [Z]

theorem C_zero : C f 0 = 0 := /-impl-/ by funext i; simp [C]

theorem dD_zero : dD g h f 0 = 0 := /-impl-/ by funext i; simp [dD]

theorem Z_symm (u : Vec) : (Z g u).Symm := /-impl-/ by
  intro x i j
  simp only [Z, Mat.tp, Pi.add_apply, Pi.smul_apply]
  rw [add_comm]

-- begin internal

private theorem dinv (hx : x ≠ 0) : DifferentiableAt ℝ (fun y => (len y)⁻¹) x :=
  (differentiableAt_len hx).inv (len_ne_zero.mpr hx)

private theorem inv_pd (hx : x ≠ 0) (i : Fin 4) :
    pd i (fun y => (len y)⁻¹) x = -(len x)⁻¹ ^ 2 * (x i / len x) := by
  rw [pd, fderiv_chain (differentiableAt_inv (len_ne_zero.mpr hx)) (differentiableAt_len hx),
    fderiv_inv, fderiv_len hx]
  simp [axis_pi, mul_comm]

-- end internal

/-- Normalized divergence expansion. -/
theorem D_eq (hf : x ≠ 0 → CAt 1 f x) (i : Fin 4) :
    D g f x i = C f x i -
      (∑ j, 2 * (x j / len x) * f x j i) +
      ∑ j, ∑ k, Γ g x i j k * f x j k := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, D_zero, C_zero, Γ]
  have h := mul_inv_cancel₀ (len_pos.mpr hx).ne'
  simp only [D, div, C, Γ, pow_two, Pi.smul_apply,
    pd_smul _ ((dinv hx).fun_mul (dinv hx)) (hf hx).diff1,
    pd_mul _ (dinv hx) (dinv hx), inv_pd hx, Pi.add_apply]
  tens_ring [h]

theorem Z_eq {u : Vec} (hu : x ≠ 0 → CAt 1 u x) :
    Z g u x =
      let A : Mat 4 := fun i j => -(len x * pd i u x j) +
        (x i / len x) * u x j + ∑ k, Γ g x k i j * u x k
      (2⁻¹ : ℝ) • (A + A.tp) := /-impl-/ by
  funext i j
  by_cases hx : x = 0
  · simp [hx, Z_zero, Γ, Mat.tp]
  simp only [Z, Γ, nabla1, Mat.tp, pd_smul _ (dinv hx) (hu hx).diff1, inv_pd hx,
    Pi.add_apply, Pi.smul_apply]
  tens_ring [mul_inv_cancel₀ (len_ne_zero.mpr hx)]

/-- Christoffel formula for the variation of divergence. -/
theorem dD_eq (i : Fin 4) :
    dD g h f x i = ∑ j, ∑ k, dΓ g h x i j k * f x j k := /-impl-/ by
  simp only [dD, dΓ, Pi.smul_apply]
  tens_ring

theorem D_sub : D g' f - D g f = subD g' g f := /-impl-/ by
  funext x i
  by_cases hx : x = 0
  · simp [hx, D_zero, subD]
  simp only [D, div, subD, Pi.sub_apply, Pi.smul_apply]
  tens_ring [mul_inv_cancel₀ (len_ne_zero.mpr hx)]

theorem dΓ_eq (hg : x ≠ 0 → MetricAt 1 g x)
    (hh : x ≠ 0 → CAt 1 h x) (i j k : Fin 4) :
    dΓ g h x i j k = ∑ l, (g x).inv i l *
      (len x * (pd j h x k l + pd k h x j l - pd l h x j k) / 2 -
       ∑ m, h x l m * Γ g x m j k) := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, dΓ, Γ]
  rw [dΓ, pd_real, (christ_variation (hg hx) (hh hx)).deriv]
  simp only [dChrist, Γ, christ, Mat.dInv, Mat.mm, Pi.neg_apply, Pi.smul_apply]
  tens_ring

/-- Resolvent identity for Christoffel differences. -/
theorem subD_eq (hg : x ≠ 0 → MetricAt 1 g x) (hg' : x ≠ 0 → MetricAt 1 g' x) :
    subD g' g f x =
      ((g' x).inv.mm (g x)).mv (dD g (g'-g) f x) := /-impl-/ by
  funext i
  by_cases hx : x = 0
  · simp [hx, subD, Mat.mv, dD_zero]
  have hh : x ≠ 0 → CAt 1 (g'-g) x := fun y => (hg' y).reg.sub (hg y).reg
  have dp : ∀ j, pd j (g'-g) x = pd j g' x - pd j g x := fun j =>
    pd_sub j (hg' hx).reg.diff1 (hg hx).reg.diff1
  simp only [subD, Mat.mv, Mat.mm, dD_eq, dΓ_eq hg hh, Γ, Pi.smul_apply,
    dp, Pi.sub_apply]
  tens_ring [Mat.mm_inv_sum (hg hx).det, ← christ_lower (hg hx), ← christ_lower (hg' hx),
    Mat.inv_mm_sum (hg' hx).det]

theorem subD_shift (hg : x ≠ 0 → MetricAt 1 g x) (hg' : x ≠ 0 → MetricAt 1 (g+h) x) :
    subD (g+h) g f x =
      dD g h f x - ((g x).inv.mm (h x)).mv (subD (g+h) g f x) := /-impl-/ by
  by_cases hx : x = 0
  · funext i
    simp [hx, dD_zero, subD, Mat.mv]
  rw [subD_eq hg hg', add_sub_cancel_left]
  funext i
  have e : ∀ i j, h x i j = (g+h) x i j - g x i j := by
    intro i j; simp
  simp only [Mat.mv, Mat.mm, Pi.sub_apply]
  tens_ring [e, Mat.mm_inv_sum (hg' hx).det, Mat.inv_mm_sum (hg hx).det]

/-! ## Linearity -/

-- begin internal

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : X 4 → F} (s t : ℝ)

private theorem lin_reg (hu : x ≠ 0 → CAt 1 u x) (hv : x ≠ 0 → CAt 1 v x)
    (hx : x ≠ 0) : CAt 1 (s • u + t • v) x := by
  change CAt 1 (fun y => s • u y + t • v y) x
  est [hu hx, hv hx]

private theorem pd_lin (hu : CAt 1 u x) (hv : CAt 1 v x) (i : Fin 4) :
    pd i (s • u + t • v) x = s • pd i u x + t • pd i v x := by
  simpa only [pd_const_real_smul] using!
    pd_add i (hu.diff1.const_smul s) (hv.diff1.const_smul t)

end

-- end internal

theorem C_lin {f' : Met} (s t : ℝ)
    (hf : x ≠ 0 → CAt 1 f x)
    (hf' : x ≠ 0 → CAt 1 f' x) :
    C (s • f + t • f') x = s • C f x + t • C f' x := /-impl-/ by
  funext i
  by_cases hx : x = 0
  · simp [hx, C_zero]
  simp only [Pi.add_apply, Pi.smul_apply, C, pd_lin s t (hf hx) (hf' hx)]
  tens_ring

theorem D_lin {f' : Met} (s t : ℝ)
    (hf : x ≠ 0 → CAt 1 f x)
    (hf' : x ≠ 0 → CAt 1 f' x) :
    D g (s • f + t • f') x = s • D g f x + t • D g f' x := /-impl-/ by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, D_eq hf, D_eq hf', D_eq (lin_reg s t hf hf'),
    C_lin s t hf hf']
  tens_ring

theorem Z_lin {u v : Vec} (s t : ℝ)
    (hu : x ≠ 0 → CAt 1 u x)
    (hv : x ≠ 0 → CAt 1 v x) :
    Z g (s • u + t • v) x = s • Z g u x + t • Z g v x := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, Z_zero]
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, Z_eq hu, Z_eq hv, Z_eq (lin_reg s t hu hv),
    Mat.tp, pd_lin s t (hu hx) (hv hx)]
  tens_ring

theorem dD_lin {h' : Met} (s t : ℝ)
    (hg : x ≠ 0 → MetricAt 1 g x)
    (hh : x ≠ 0 → CAt 1 h x)
    (hh' : x ≠ 0 → CAt 1 h' x) :
    dD g (s • h + t • h') f x = s • dD g h f x + t • dD g h' f x := /-impl-/ by
  funext i
  by_cases hx : x = 0
  · simp [hx, dD_zero]
  have d (i j k) : dΓ g (s • h + t • h') x i j k =
      s * dΓ g h x i j k + t * dΓ g h' x i j k := by
    simp only [dΓ_eq hg hh, dΓ_eq hg hh', dΓ_eq hg (lin_reg s t hh hh'),
      pd_lin s t (hh hx) (hh' hx), Pi.add_apply, Pi.smul_apply]
    tens_ring
  simp only [Pi.add_apply, Pi.smul_apply, dD_eq, d]
  tens_ring

/-! ## Bianchi identities -/

theorem D_dens (hg : x ≠ 0 → MetricAt 1 g x)
    (hf : x ≠ 0 → CAt 1 f x) :
    D g (dens g f) x =
      ((len x)^3 * Real.sqrt |(g x).det|) •
        (g x).inv.mv (div2 g f x) := /-impl-/ by
  by_cases hx : x = 0
  · simp [D_zero, hx]
  let S : Met := fun y => (g y).dens • (g y).inv.mm ((f y).mm (g y).inv)
  have e : Filter.EventuallyEq (nhds x) (fun y => (len y)⁻¹ ^ 2 • dens g f y) S := by
    filter_upwards [eventually_ne_nhds hx, (hg hx).symm] with y hy hs
    funext i j
    simp only [dens, Mat.pull, Mat.mm, Mat.tp, Pi.smul_apply, S, Mat.dens]
    tens_ring [mul_inv_cancel₀ (len_ne_zero.mpr hy), hs.inv]
  unfold D
  rw [mul_smul]
  congr 1
  funext i
  simp only [div, pd_congr _ e, e.eq_of_nhds]
  exact (dens_div2_raise (hg hx) (hf hx) i).symm

theorem Bianchi (hg : x ≠ 0 → MetricAt 3 g x) :
    D g (E g) x = 0 := /-impl-/ by
  by_cases hx : x = 0
  · simp [D_zero, hx]
  have hg := hg hx
  rw [E, D_dens (fun _ => hg.lower (by decide))
    (fun _ => ein_reg hg.reg hg.det), div2_ein hg]
  simp

-- begin internal

private theorem jointE (m : ℝ → Met)
    (hm : CAt 4 (fun z : ℝ × X 4 => m z.1 z.2) (0, x)) (hd : (m 0 x).det ≠ 0) :
    CAt 2 (fun z : ℝ × X 4 => E (m z.1) z.2) (0, x) := by
  have hr := ric_jet.cAt_family (k := 2) (g := m) hm hd
  have hs := scal_jet.cAt_family (k := 2) (g := m) hm hd
  unfold E dens ein
  est
  · exact abs_ne_zero.mpr hd
  · simpa [Real.norm_eq_abs] using! (contDiffAt_id.norm ℝ hd)

private theorem derD (hx : x ≠ 0) (hg : MetricAt 1 g x) (hh : CAt 1 h x)
    (w : Met → Met)
    (hw : CAt 2 (fun z : ℝ × X 4 => w (g + z.1 • h) z.2) (0, x)) :
    HasDerivAt (fun t : ℝ => D (g + t • h) (w (g + t • h)) x)
      (D g (fun y => pd () (fun t : ℝ => w (g + t • h) y) 0) x + dD g h (w g) x) 0 := by
  -- Remove normalization, then commute the parameter derivative past the spatial pd.
  let W (t : ℝ) (y : X 4) := (len y)⁻¹ ^ 2 • w (g + t • h) y
  let W' (y : X 4) := (len y)⁻¹ ^ 2 • pd () (fun t : ℝ => w (g + t • h) y) 0
  have reg : CAt 2 (fun z : ℝ × X 4 => W z.1 z.2) (0, x) := by
    unfold W
    est
    exact len_ne_zero.mpr hx
  have dw : (fun y => pd () (fun t => W t y) 0) = W' :=
    funext fun _ => congrFun (pd_const_real_smul _ _ _) _
  have hw' : HasDerivAt (fun t => W t x) (W' x) 0 := by
    simp only [← dw, pd_real]
    exact (reg.left.diff (by decide)).hasDerivAt
  have hp (i) : HasDerivAt (fun t => pd i (W t) x) (pd i W' x) 0 := by
    rw [← dw, ← pd_interchange W reg, pd_real]
    exact (reg.pd_snd i le_rfl).left.diff1.hasDerivAt
  -- Product rule
  refine hasDerivAt_pi.mpr fun i => ?_
  have c := christ_variation hg hh
  have a := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hp j) j) i
  have b := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp c i) j) k).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hw' j) k)
  refine ((a.add b).const_mul (len x ^ 3)).congr_deriv ?_
  simp only [W, W', D, div, dD, Pi.add_apply, Pi.smul_apply, pd_real, c.deriv, zero_smul, add_zero]
  tens_ring [mul_inv_cancel₀ (len_ne_zero.mpr hx)]

-- end internal

theorem dBianchi (hg : x ≠ 0 → MetricAt 4 g x)
    (hh : x ≠ 0 → CAt 4 h x)
    (hs : x ≠ 0 → ∀ᶠ y in nhds x, (h y).Symm) :
    D g (dE g h) x + dD g h (E g) x = 0 := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, D_zero, dD_zero]
  have g0 := hg hx
  have rg := g0.reg
  have rh := hh hx
  let m := fun t : ℝ => g + t • h
  have mz : m 0 = g := by simp [m]
  have hm : CAt 4 (fun z : ℝ × X 4 => m z.1 z.2) (0, x) := by
    simp only [m, Pi.add_apply, Pi.smul_apply]
    est
  have hd : (m 0 x).det ≠ 0 := mz.symm ▸ g0.det
  have he := jointE m hm hd
  have hg1 : MetricAt 1 g x := g0.lower (by decide)
  refine (derD hx hg1 (rh.lower (by decide)) E he).unique
    ((hasDerivAt_const _ (0 : X 4)).congr_of_eventuallyEq ?_)
  filter_upwards [g0.perturb rh (hs hx)] with t ht
  exact Bianchi (fun _ => ht.lower (by decide))

/-! ## Scaling -/

theorem chr_scale (g : Met) (t : ℝ) :
    christ (fun y => g (t • y)) x = t • christ g (t • x) := /-impl-/ by
  funext i j k
  simp only [christ, pd_comp_smul, Pi.smul_apply]
  tens_ring

-- begin internal

private theorem div_pre (t c : ℝ) :
    div (fun y => g (t • y)) (c • fun y => f (t • y)) x =
      c • t • div g f (t • x) := by
  funext i
  simp only [div, pd_const_real_smul, pd_comp_smul, chr_scale, Pi.smul_apply]
  tens_ring

private theorem nabla_pre (t c : ℝ) (u : Vec) :
    nabla1 (fun y => g (t • y)) (c • fun y => u (t • y)) x =
      c • t • nabla1 g u (t • x) := by
  funext i j
  simp only [nabla1, pd_const_real_smul, pd_comp_smul, chr_scale, Pi.smul_apply]
  tens_ring

-- end internal

theorem D_scale {t : ℝ} (ht : 0 < t) :
    D (Gear.scale t g) (Gear.scale t f) = Gear.scale t (D g f) := /-impl-/ by
  funext x
  let F := fun y => (len y)⁻¹ ^ 2 • f y
  change len x ^ 3 • div (fun y => g (t • y)) (fun y => (len y)⁻¹ ^ 2 • f (t • y)) x =
    len (t • x) ^ 3 • div g F (t • x)
  have e : (fun y => (len y)⁻¹ ^ 2 • f (t • y)) = t ^ 2 • fun y => F (t • y) := by
    funext y
    simp only [Pi.smul_apply, F, len_smul, abs_of_pos ht, smul_smul, ← mul_pow, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [e, div_pre, len_smul, abs_of_pos ht, smul_smul, smul_smul]
  congr 1
  ring

theorem Z_scale {t : ℝ} (ht : 0 < t) {u : Vec} :
    Z (Gear.scale t g) (Gear.scale t u) = Gear.scale t (Z g u) := /-impl-/ by
  funext x
  let U := fun y => (len y)⁻¹ • u y
  have e : (fun y => (len y)⁻¹ • u (t • y)) = t • fun y => U (t • y) := by
    funext y
    simp only [Pi.smul_apply, U, len_smul, abs_of_pos ht, smul_smul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  change Z (fun y => g (t • y)) (fun y => u (t • y)) x = Z g u (t • x)
  unfold Z
  rw [e, nabla_pre]
  funext i j
  simp only [U, Mat.tp, len_smul, abs_of_pos ht, Pi.add_apply, Pi.smul_apply]
  tens_ring

theorem C_scale {t : ℝ} (ht : 0 < t) :
    C (Gear.scale t g) = Gear.scale t (C g) := /-impl-/ by
  funext x i
  change C (fun y => g (t • y)) x i = C g (t • x) i
  simp only [C, pd_comp_smul, len_smul, abs_of_pos ht, Pi.smul_apply]
  tens_ring

theorem dD_scale {t : ℝ} (ht : 0 < t) :
    dD (Gear.scale t g) (Gear.scale t h) (Gear.scale t f) =
      Gear.scale t (dD g h f) := /-impl-/ by
  funext x i
  have e : (fun s : ℝ => christ (Gear.scale t g + s • Gear.scale t h) x) =
      t • fun s => christ (g + s • h) (t • x) := by
    funext s
    exact chr_scale (g + s • h) t
  change dD _ _ (fun y => f (t • y)) x i = dD g h f (t • x) i
  unfold dD
  rw [e, pd_const_real_smul]
  simp only [len_smul, abs_of_pos ht, Pi.smul_apply]
  tens_ring

/-! ## Adjoint -/

-- begin internal

private def flux (f : Met) (u : Vec) (j : Fin 4) (x : X 4) :=
  ∑ i, f x j i * u x i

private theorem pd_flux {u : Vec} (hf : CAt 1 f x) (hu : CAt 1 u x) (j : Fin 4) :
    pd j (flux f u j) x = ∑ i, (pd j f x j i * u x i + f x j i * pd j u x i) := by
  have df := hf.diff1
  have du := hu.diff1
  have df' := differentiableAt_pi.mp df j
  have da := differentiableAt_pi.mp df'
  have db := differentiableAt_pi.mp du
  unfold flux
  rw [pd_sum j (fun i _ => (da i).fun_mul (db i))]
  simp only [pd_mul _ (da _) (db _), pd_apply _ df', pd_apply _ du, pd_apply _ df]

-- end internal

theorem sixC {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {k : ℕ} {u : X 4 → F} (hu : Gear.Has k 6 u) :
    COn 1 u {0}ᶜ := /-impl-/ DSS.Has.cOn (n := 1) hu.2 (by norm_num)

-- As in the applications we retain period positivity (here and below).

/-- Formal adjoint in the normalized L² pairing. -/
theorem adjoint {k : ℕ} (_hk : 0 < k) (hg : Gear.Has k 6 g) (ht : Temp g)
    {u : Vec} (hu : Gear.Has k 6 u) (hf : Gear.Has k 6 f) (hs : f.Symm) :
    (DSS.periodIntegral k fun x => D g f x ⬝ᵥ u x) =
      (DSS.periodIntegral k fun x => ∑ i, ∑ j, f x i j * Z g u x i j) := /-impl-/ by
  let F := flux f u
  have fr (j) : COn 1 (F j) {0}ᶜ := by
    intro x hx
    unfold F flux
    est [sixC hf x hx, sixC hu x hx]
  have per (j) : DSS.Per k (F j) := by
    intro x
    simp only [F, flux, hf.2.per x, hu.2.per x]
  let A (j : Fin 4) (x : X 4) :=
    DSS.rpd j (F j) x + (1 - ((4 : ℕ) : ℝ)) * (x j / len x) * F j x
  let R (x : X 4) := ∑ i, ∑ j, f x i j * Z g u x i j
  have ac (j) (x : X 4) (hx : x ≠ 0) : ContinuousAt (A j) x := by
    refine (show CAt 0 _ x from ?_).continuousAt
    unfold A DSS.rpd
    est [fr j x hx]
    exact len_ne_zero.mpr hx
  have rc (x : X 4) (hx : x ≠ 0) : ContinuousAt R x := by
    refine (show CAt 0 _ x from ?_).continuousAt
    unfold R Z nabla1
    est [sixC hf x hx, sixC hu x hx, sixC hg x hx] <;>
      first | exact len_ne_zero.mpr hx | exact (ht x hx).lorentz.det
  have z (j) : DSS.periodIntegral k (A j) = 0 :=
    DSS.periodIntegral_ibp (per j) (fr j) j
  calc
    _ = DSS.periodIntegral k (R + ∑ j, A j) := by
      apply DSS.periodIntegral_congr
      intro x hx
      simp only [dotProduct, D_eq (fun _ => sixC hf x hx), C, Pi.add_apply,
        Finset.sum_apply, R, Z_eq (fun _ => sixC hu x hx), Mat.tp,
        Pi.smul_apply, A, F, DSS.rpd, pd_flux (sixC hf x hx) (sixC hu x hx)]
      unfold flux
      tens_ring [hs x]
    _ = DSS.periodIntegral k R := by
      rw [DSS.periodIntegral_add k rc, DSS.periodIntegral_sum k _ A (fun j _ => ac j)]
      · simp [z]
      · intro x hx
        rw [show ∑ j, A j = fun x => ∑ j, A j x from funext fun _ => Finset.sum_apply ..]
        exact tendsto_finsetSum _ (fun j _ => ac j x hx)

/-! ## Uniform estimates -/

section Uniform

variable {k : ℋ ℕ} {q s : ℝ} {d : ℋ ℝ}

theorem C_bound (_hk : Ev (0 < k))
    {f : ℋ Met} (hf : Ev (Gear.Has k 6 f))
    (hd : Gear.O k s f d) :
    Gear.O k (s-1) (C f) d := /-impl-/ by
  have hp := hd.rpd (hf.mono (fun t => sixC t))
  refine (Gear.pace_pi hd.nn (fun i => Gear.pace_field_sum (S := Finset.univ) hd.nn
    (fun j _ => ((hp j).apply j).apply i))).congr ?_
  evt []
  funext x i
  simp [DSS.rpd, C, Finset.mul_sum]

namespace Based
open scoped Price

variable {g : ℋ Met}

theorem invBound (h : Based k q g) (hq : 0 < q) :
    Gear.Bounded k q (fun x => (g x).inv) := /-impl-/ by
  have b := h.bounded
  obtain ⟨K, H⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (q+1)
  refine b.post hq hm (isCompact_temporal 3 K) ?_ ?_ (by simp)
  · exact fun A a => (Mat.smoothAt_inv a.1.lorentz.det).lower le_top
  · exact H.mono fun r x hx => ⟨r.temp x hx, r.bound x hx⟩

-- begin internal

private theorem angBound (i : Fin 4) :
    Gear.Bounded k q (fun x : X 4 => x i / len x) := by
  refine Gear.bounded_of_all_periods ?_ ?_ (by simp)
  · intro n x
    dsimp only
    rw [len_smul, abs_of_pos (by positivity)]
    exact mul_div_mul_left _ _ (by positivity)
  · intro x hx
    have hx : x ≠ 0 := hx
    est
    exact len_ne_zero.mpr hx

-- end internal

theorem gamma (hg : Based k q g) (hq : 10 ≤ q) :
    Gear.Bounded k (q-1) (Γ g) := /-impl-/
  Tide.Hold.gamma_bd ⟨by price only [hq], by rwa [sub_add_cancel]⟩

-- begin internal

private theorem factor (hq : 10 ≤ q) (hs : -1 ≤ s) (hs' : s ≤ q-1)
    {u v : ℋ (X 4 → ℝ)}
    (hv : Gear.Bounded k (q-1) v) (hu : Gear.O k s u d) :
    Gear.O k s (fun x => v x * u x) d := by
  apply hu.mul_bound' hv <;> price only [hq, hs, hs']

-- end internal

/-- The lower-order terms in divergence act without loss. -/
theorem D_lower (hg : Based k q g) (hq : 10 ≤ q)
    (hs : -1 ≤ s) (hs' : s ≤ q-1)
    {f : ℋ Met} (hf : Ev (Gear.Has k 6 f))
    (hd : Gear.O k s f d) :
    Gear.O k s (D g f - C f) d := /-impl-/ by
  have gam := hg.gamma hq
  have nn := hd.nn
  have t (j i) := (hd.apply j).apply i
  have a (i) := (Gear.pace_field_sum (S := Finset.univ) nn fun j _ =>
    factor hq hs hs' (angBound j) (t j i)).const_smul 2
  have b (i) := Gear.pace_field_sum (S := Finset.univ) nn fun j _ =>
    Gear.pace_field_sum (S := Finset.univ) nn fun l _ =>
      factor hq hs hs' (((gam.apply i).apply j).apply l) (t j l)
  refine (Gear.pace_pi nn fun i => (b i).sub (a i)).congr ?_
  evt [hf]
  funext x i
  simp only [Pi.sub_apply, Pi.smul_apply, D_eq (fun hx => sixC hf x hx)]
  tens_ring

theorem D_bound (hg : Based k q g) (hq : 10 ≤ q)
    (hs : 0 ≤ s) (hs' : s ≤ q)
    {f : ℋ Met} (hf : Ev (Gear.Has k 6 f))
    (hd : Gear.O k s f d) :
    Gear.O k (s-1) (D g f) d := /-impl-/ by
  have hc := C_bound hg.pos hf hd
  have lower := hg.D_lower hq (by price only [hs]) (by price only [hs']) hf
    (hd.lower (show s-1 ≤ s by price only))
  exact (lower.add hc).congr (Ev.all (sub_add_cancel ..))

/-- Principal part estimate. If `p` approximates the normalized partials
(modulo order s), then `Z g f` is minus its symmetric part, modulo the same order. -/
theorem Z_error (hg : Based k q g) (hq : 10 ≤ q)
    (hs : -1 ≤ s) (hs' : s ≤ q-1)
    {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f))
    (hd : Gear.O k s f d)
    (p : ℋ (Fin 4 → Fin 4 → X 4 → ℝ))
    (hp : ∀ i j, Gear.O k s (fun x => len x * pd i f x j - p i j x) d) (i j : Fin 4) :
    Gear.O k s ((fun x => Z g f x i j) - (-1/2 : ℝ) • (p i j + p j i)) d := /-impl-/ by
  have gam := hg.gamma hq
  have a (i j) := ((hp i j).neg.add
    (factor hq hs hs' (angBound i) (hd.apply j))).add
    (Gear.pace_field_sum (S := Finset.univ) hd.nn fun l _ =>
      factor hq hs hs' (((gam.apply l).apply i).apply j) (hd.apply l))
  refine (((a i j).add (a j i)).const_smul (2 : ℝ)⁻¹).congr ?_
  evt [hf]
  funext x
  rw [Pi.sub_apply, Z_eq (fun hx => sixC hf x hx)]
  simp only [Mat.tp, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem Z_bound (hg : Based k q g) (hq : 10 ≤ q)
    (hs : 0 ≤ s) (hs' : s ≤ q)
    {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f))
    (hd : Gear.O k s f d) :
    Gear.O k (s-1) (Z g f) d := /-impl-/ by
  have p := hd.rpd (hf.mono fun h => sixC h)
  have h := hg.Z_error hq (by price only [hs]) (by price only [hs']) hf
    (hd.lower (show s-1 ≤ s by price only)) (fun _ _ => 0) (fun i j => by
      simpa only [Pi.zero_apply, sub_zero] using! (p i).apply j)
  refine Gear.pace_pi hd.nn fun i => Gear.pace_pi hd.nn fun j => ?_
  simpa using h i j

end Based
end Uniform

/-! ## Continuity with loss of one derivative -/

theorem frost_const {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : X d → F} :
    Frost n f f ↔ COn n f {0}ᶜ := /-impl-/
  ⟨fun h x hx => (h x hx x cv_const).reg, fun h x hx _ c => .fixed (h x hx) c⟩

-- begin internal

private theorem air_lin (s t : ℝ) (hg : CAt 1 g x) (hh : CAt 1 h x) :
    air (s • g + t • h) x = s • air g x + t • air h x :=
  Prod.ext rfl (funext fun i => pd_lin s t hg hh i)

private theorem air_line (t : ℝ) (hg : CAt 1 g x) (hh : CAt 1 h x) :
    air (g + t • h) x = air g x + t • air h x := by
  simpa only [one_smul] using air_lin 1 t hg hh

private theorem cv_air {n : ℕ∞} {g : ℋ Met} {g₀ : Met} {z : ℋ (X 4)}
    (j : CvJet (n+1) g z g₀ x) :
    CvJet n (air g) z (air g₀) x :=
  (j.lower (by simp)).prodMk (.pi fun i => j.pd i le_rfl)

-- end internal

namespace Frost

variable {n : ℕ∞} {g h f : ℋ Met} {g₀ h₀ f₀ : Met}

-- begin internal

open Tide (JA conn conn_reg)

private theorem ice_chr (hg : Frost (n+1) g g₀) (ht : Temp g₀) :
    Frost n (christ g) (christ g₀) :=
  fun x hx _ c => (cv_air (hg x hx _ c)).smooth (conn_reg _ (ht x hx).lorentz.det)

-- end internal

theorem D (hg : Frost (n+1) g g₀) (ht : Temp g₀) (hf : Frost (n+1) f f₀) :
    Frost n (D g f) (D g₀ f₀) := /-impl-/ by
  intro y hy x c
  have l : CAt n (fun z => len z ^ 3) y := (contDiffAt_len hy).pow _
  have l' : CAt (n+1) (fun z => (len z)⁻¹ ^ 2) y :=
    ((contDiffAt_len hy).inv (len_ne_zero.mpr hy)).pow _
  have a := (CvJet.fixed l' c).smul (hf y hy x c)
  have a₀ := a.lower (show n ≤ _ by simp)
  have b := ice_chr hg ht y hy x c
  unfold Red.D div
  refine (CvJet.fixed l c).smul (.pi fun i => ?_)
  exact (CvJet.sum _ (fun j _ => ((a.pd j le_rfl).apply j).apply i)).add
    (CvJet.sum _ fun j _ => CvJet.sum _ fun k _ =>
      (((b.apply i).apply j).apply k).mul ((a₀.apply j).apply k))

theorem Z {u : ℋ Vec} {u₀ : Vec}
    (hg : Frost (n+1) g g₀) (ht : Temp g₀) (hu : Frost (n+1) u u₀) :
    Frost n (Z g u) (Z g₀ u₀) := /-impl-/ by
  intro y hy x c
  have l : CAt n (fun z => -(len z ^ 2) / 2) y :=
    ((contDiffAt_len hy).pow _).neg.div_const _
  have l' : CAt (n+1) (fun z => (len z)⁻¹) y :=
    (contDiffAt_len hy).inv (len_ne_zero.mpr hy)
  have a := (CvJet.fixed l' c).smul (hu y hy x c)
  have a₀ := a.lower (show n ≤ _ by simp)
  have b := ice_chr hg ht y hy x c
  have r (i j) := ((a.pd i le_rfl).apply j).sub
    (CvJet.sum Finset.univ fun k _ => (((b.apply k).apply i).apply j).mul (a₀.apply k))
  unfold Red.Z
  exact (CvJet.fixed l c).smul (.pi fun i => .pi fun j => (r i j).add (r j i))

theorem C (hf : Frost (n+1) f f₀) :
    Frost n (C f) (C f₀) := /-impl-/ by
  intro y hy x c
  have l : CAt n len y := contDiffAt_len hy
  unfold Red.C
  exact .pi fun i => (CvJet.fixed l c).mul
    (CvJet.sum _ fun j _ => (((hf y hy x c).pd j le_rfl).apply j).apply i)

-- begin internal

private def dconn (j : JA × JA) : Arr3 4 :=
  pd () (fun s : ℝ => conn (j.1 + s • j.2)) 0

private theorem dconn_reg (j : JA × JA) (hd : j.1.1.det ≠ 0) : CAt n dconn j := by
  let A (z : (JA × JA) × ℝ) := z.1.1 + z.2 • z.1.2
  have h : CAt (n+1) A (j, 0) := by unfold A; est
  have r := (conn_reg (A (j, 0)) (by simpa [A])).chain h
  exact (r.pd_snd () le_rfl).left

private def dchr (g h : Met) (x : X 4) :=
  pd () (fun s : ℝ => christ (g + s • h) x) 0

private theorem dchr_jet {u v : Met} (hu : CAt 1 u x) (hv : CAt 1 v x) :
    Filter.EventuallyEq (nhds x) (dchr u v)
      (fun y => dconn (air u y, air v y)) := by
  filter_upwards [hu.ev (by decide), hv.ev (by decide)] with y a b
  unfold dchr dconn
  congr 2
  funext s
  rw [← air_line _ a b]; rfl

private theorem ice_dchr (hg : Frost (n+1) g g₀) (ht : Temp g₀)
    (hh : Frost (n+1) h h₀) :
    Frost n (dchr g h) (dchr g₀ h₀) := by
  intro y hy x c
  have a := hg y hy x c
  have b := hh y hy x c
  have j := (cv_air a).prodMk (cv_air b)
  refine (j.smooth (dconn_reg _ (ht y hy).lorentz.det)).congr ?_ ?_
  · evt [a.uc 1 (by simp), b.uc 1 (by simp)] with g1 h1
    exact dchr_jet g1 h1
  · exact dchr_jet (a.reg.lower (by simp)) (b.reg.lower (by simp))

-- end internal

theorem dD (hg : Frost (n+1) g g₀) (ht : Temp g₀)
    (hh : Frost (n+1) h h₀) (hf : Frost n f f₀) :
    Frost n (dD g h f) (dD g₀ h₀ f₀) := /-impl-/ by
  intro y hy x c
  have l : CAt n len y := contDiffAt_len hy
  have d := ice_dchr hg ht hh y hy x c
  have r := hf y hy x c
  unfold Red.dD
  exact .pi fun i => (CvJet.fixed l c).mul
    (CvJet.sum _ fun j _ => CvJet.sum _ fun k _ =>
      (((d.apply i).apply j).apply k).mul ((r.apply j).apply k))

end Frost

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
