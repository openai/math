module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BuildDatum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Harmonic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Weight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Tail recipes for Kerr and harmonic-radius examples

In the Kerr profile, absorb the shift of center and cancel spurious
radial-direction factors before evaluating at compactified infinity.
This makes it a recipe even off the physical cone in the compactifying
variables. The second form is still a recipe: directional derivatives
of recipes in recipe directions are recipes. Feeding this to the analytic
approximation construction discharges `SparkAPI`.

Then, via the transition from isotropic to marked radii, we discharge
`HarmonicAPI`, also giving analytic examples in this marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
section
namespace Tail

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open _root_.Filter _root_.Set

namespace Ember
open Ana.AtInfinity

variable {m : ℝ} {a z : V 3}

def VR {n : ℕ} (w : P → V n) := ∀ i, Recipe (fun p => w p i)

namespace VR
variable {n : ℕ} {u v : P → V n} {f : P → ℝ}

lemma sub (h : VR u) (k : VR v) : VR (fun p => u p - v p) := fun i => (h i).sub (k i)

lemma zero : VR (fun _ => (0 : V n)) := fun _ => Recipe.zero

lemma smul (hf : Recipe f) (h : VR u) : VR (fun p => f p • u p) :=
  fun i => hf.mul (h i)

lemma tx (hf : Recipe f) (h : VR u) : VR (fun p => tx (f p) (u p)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => simpa only [tx_succ] using h i

lemma dot (h : VR u) (k : VR v) : Recipe (fun p => u p ⬝ᵥ v p) :=
  Recipe.sum _ fun i => (h i).mul (k i)

lemma sq {w : P → V 4} (h : VR w) : MR (fun p => sq (w p)) :=
  fun i j => (h i).mul (h j)

lemma snd : VR Prod.snd := Recipe.snd

lemma cross {a b : P → V 3} (h : VR a) (k : VR b) :
    VR (fun p => a p ⨯₃ b p) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))
end VR

def model (m : ℝ) (a : V 3) (p : P) : Mat 4 4 :=
  let dt := tx 1 (0 : V 3)
  let u := 1 + m * p.1
  let σ := u^2 + (a ⬝ᵥ p.2)^2
  let d := (a ⬝ᵥ a) - m^2
  let Δ := 1 + p.1^2 * d
  let b := tx 0 (a ⨯₃ p.2)
  (-sq dt) + (-σ / Δ * d) • sq (tx 0 p.2) + σ • (1 - sq dt) + sq b +
    (2*m*p.1*u/σ) • sq (dt - b)

lemma model_zero : model m a 0 = eta 4 := by
  have he : sq (tx 0 (0 : V 3)) = 0 := by simp [sq]
  simp only [model, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, dotProduct_zero,
    map_zero, one_pow, he, smul_zero, zero_mul, zero_div, zero_smul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [eta_apply, Matrix.one_apply, sq, Matrix.vecMulVec, Ne.symm (Fin.succ_ne_zero _)]

lemma model_mr (hm : Recipe (fun _ => m)) (ha : VR (fun _ => a)) :
    MR (model m a) := by
  have dt := (VR.zero (n := 3)).tx Recipe.one
  have hu := Recipe.one.add (hm.mul .fst)
  have σ := (hu.pow 2).add ((ha.dot VR.snd).pow 2)
  have d := (ha.dot ha).sub (hm.pow 2)
  have Δ := Recipe.one.add ((Recipe.fst.pow 2).mul d)
  have b := (ha.cross VR.snd).tx Recipe.zero
  exact (((dt.sq.neg.add ((VR.snd.tx Recipe.zero).sq.smul
    ((σ.neg.div Δ (by simp)).mul d))).add ((MR.one.sub dt.sq).smul σ)).add b.sq).add
    ((dt.sub b).sq.smul ((((Recipe.two.mul hm).mul .fst).mul hu).div σ (by simp)))

def den (m : ℝ) (a : V 3) (p : P) := 1 + p.1^2 * ((a ⬝ᵥ a) - m^2)

lemma model_profile (e : ℝ) (n : V 3) (hn : den m a (e, e • n) ≠ 0) :
    profile m a e n = model m a (e, e • n) := by
  have htx (v : V 3) : tx 0 (e • v) = e • tx 0 v := by rw [← tx_smul, mul_zero]
  have hsq (v : V 4) : sq (e • v) = e^2 • sq v := by
    rw [sq, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, pow_two]
    rfl
  let d := (a ⬝ᵥ a) - m^2
  have h (σ : ℝ) : -σ / (1 + e^2*d) * d * e^2 = σ / (1 + e^2*d) - σ := by
    rw [neg_div]
    rarith [div_mul_cancel₀ σ (show 1 + e^2*d ≠ 0 from hn)]
  simp only [profile, model, map_smul, dotProduct_smul, smul_eq_mul, mul_pow, htx, hsq]
  rw [smul_smul, h]

lemma kerr_model (q : V 4) (hn : den m a (pin (sp q - z)) ≠ 0) :
    kerr m z a q = model m a (pin (sp q - z)) := by
  let y := sp q - z
  let e := (rad y)⁻¹
  have h : pin y = (e, e • e • y) := by rw [pin, ← inv_pow, pow_two, mul_smul]
  rw [h] at hn ⊢
  exact model_profile _ _ hn

/-! Derivatives in compactifying coordinates. -/

def roll (p : P) (v : V 3) : P :=
  (-p.1 * (p.2 ⬝ᵥ v), p.1^2 • v - (2 * (p.2 ⬝ᵥ v)) • p.2)

lemma fderiv_pin (x : V 3) (hx : 0 < rad x) :
    DifferentiableAt ℝ pin x ∧ ∀ v, fderiv ℝ pin x v = roll (pin x) v := by
  have hx₀ := rad_pos_iff.mp hx
  have h₁ := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (differentiableAt_rad hx₀).hasFDerivAt
  have h₂ := (hasDerivAt_inv (pow_ne_zero 2 hx.ne')).comp_hasFDerivAt x
    ((differentiableAt_rad hx₀).fun_pow 2).hasFDerivAt
  have h := h₁.prodMk (h₂.smul (hasFDerivAt_id x))
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [show fderiv ℝ pin x = _ from h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_sq_rad, fderiv_rad hx₀, ContinuousLinearMap.id_apply, id_eq, Function.comp_apply,
    smul_eq_mul, roll, pin, dir, smul_dotProduct, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [← inv_pow]
  apply Prod.ext
  · dsimp only; rarith
  dsimp only
  congr 2
  rarith

def tangent (G : P → Mat 4 4) (k i j : Fin 4) (p : P) :=
  fderiv ℝ (fun q => G q i j) p (roll p (sp (Pi.single k 1)))

lemma tangent_recipe {G : P → Mat 4 4} (h : MR G) (k i j : Fin 4) :
    Recipe (tangent G k i j) := by
  have hv : VR (fun _ => sp (Pi.single k 1)) := by
    intro l
    simp only [sp_apply, Pi.single_apply]
    split
    · exact Recipe.one
    · exact Recipe.zero
  have d := VR.snd.dot hv
  exact (h i j).derivative (Recipe.fst.neg.mul d) ((hv.smul (Recipe.fst.pow 2)).sub
    (VR.snd.smul (Recipe.two.mul d)))

def form (G : P → Mat 4 4) (p : P) : Q :=
  let g := G p
  (sliceMetric g, Matrix.of fun i j =>
    sliceLapse g * (2⁻¹ * ∑ l, g⁻¹ 0 l *
      (tangent G i.succ j.succ l p + tangent G j.succ i.succ l p -
        tangent G l i.succ j.succ p)))

lemma form_recipes {G : P → Mat 4 4} (h : MR G) (he : G 0 = eta 4) :
    Recipes (form G) ∧ form G 0 = (1, 0) := by
  have hs : Sliced (G 0) := he.symm ▸ sliced_eta _
  have hi := h.inv hs.det_ne
  have hn := neg_pos.mpr hs.inv_neg
  have w : Recipe (fun p => sliceLapse (G p)) :=
    ((hi 0 0).neg.sqrt hn).inv (Real.sqrt_pos.2 hn).ne'
  refine ⟨⟨fun i j => h i.succ j.succ, ?_⟩, ?_⟩
  · intro i j
    exact w.mul ((Recipe.two.inv two_ne_zero).mul (.sum _ fun l =>
      (hi 0 l).mul (((tangent_recipe h _ _ _).add (tangent_recipe h _ _ _)).sub
        (tangent_recipe h _ _ _))))
  · have hr (v : V 3) : roll 0 v = 0 := by simp [roll]
    rw [form, he, sliceMetric_eta]
    refine Prod.ext rfl ?_
    ext i j
    simp [tangent, hr]

lemma form_agrees [SecondAPI] {x : V 3} {g : V 4 → Mat 4 4} {G : P → Mat 4 4}
    (hr : 0 < rad (x - z))
    (hd : DifferentiableAt ℝ G (pin (x-z)))
    (he : g =ᶠ[𝓝 (tx 0 x)] (fun y => G (pin (sp y - z))))
    (hs : Sliced (g (tx 0 x))) :
    Coord.sliceData g 0 x = form G (pin (x-z)) := by
  let y := tx 0 x
  let f (q : V 4) := pin (sp q - z)
  have eq : g y = G (pin (x-z)) := by simpa only [sp_tx] using he.eq_of_nhds
  obtain ⟨hpin, hj⟩ := fderiv_pin (sp y - z) (sp_tx 0 x ▸ hr)
  replace hd : DifferentiableAt ℝ G (f y) := by simpa only [f, y, sp_tx]
  have hf : DifferentiableAt ℝ f y :=
    hpin.comp (f := fun q => sp q - z) y ((differentiable_sp y).sub_const z)
  have hg := (hd.comp _ hf).congr_of_eventuallyEq he
  have pj k : pd k f y = roll (f y) (sp (Pi.single k 1)) := by
    rw [show pd k f y = _ from pd_fun_comp (f := fun q => sp q - z) hpin
      ((differentiable_sp y).sub_const z), pd_sub_const, pd_sp, hj]
  have fy : f y = pin (x-z) := by simp only [f, y, sp_tx]
  have hp k i j : pd k g (tx 0 x) i j = tangent G k i j (pin (x-z)) := by
    have h : (fun q => g q i j) =ᶠ[𝓝 y] (fun q => G (f q) i j) :=
      he.mono fun _ h => congrArg (· i j) h
    rw [← pd_matrix_elem hg, (h.pd k).eq_of_nhds,
      pd_fun_comp (differentiableAt_matrix.mp hd i j) hf, pj, fy]
    rfl
  refine Prod.ext (congrArg sliceMetric eq) ?_
  ext i j
  rw [second_eq hs]
  change g (tx 0 x) = _ at eq
  simp only [Coord.christ, eq, hp, form, Matrix.of_apply]

lemma rest_agrees [SecondAPI] (h : MR (model m a)) :
    rest m z a =ᶠ[cocompact (V 3)] (fun x => form (model m a) (pin (x-z))) := by
  let L := cocompact (V 3)
  have ht : Tendsto (· - z) L L := (Homeomorph.subRight z).map_cocompact.le
  have hr := ht.eventually (large_rad.eventually (eventually_gt_atTop 0))
  have hp := tendsto_pin.comp ht
  have cd (p) : ContinuousAt (den m a) p :=
    continuousAt_const.add ((continuousAt_fst.pow 2).mul continuousAt_const)
  have he : ∀ᶠ x in L, kerr m z a =ᶠ[𝓝 (tx 0 x)]
      (fun q => model m a (pin (sp q - z))) := by
    filter_upwards [hr, hp.eventually ((cd 0).eventually_ne (y := 0) (by simp [den]))] with x hx hn
    have ht : Tendsto (fun q => sp q - z) (𝓝 (tx 0 x)) (𝓝 (x - z)) := by
      simpa only [sp_tx] using ((continuous_sp.continuousAt
        (x := tx 0 x)).tendsto.sub_const z)
    filter_upwards [((fderiv_pin _ hx).1.continuousAt.tendsto.comp ht).eventually
      ((cd _).eventually_ne hn)] with q hq using kerr_model q hq
  have ht' : Tendsto (fun x => kerr m z a (tx 0 x)) L (𝓝 (eta 4)) := by
    rw [← model_zero (m := m) (a := a)]
    apply (h.continuous.tendsto.comp hp).congr'
    filter_upwards [he] with x hx
    simpa only [Function.comp_apply, sp_tx] using hx.eq_of_nhds.symm
  have hs := ht'.eventually_sliced (sliced_eta _) (.of_forall (fun _ => kerr_symm ..))
  have hd : ∀ᶠ p in 𝓝 0, DifferentiableAt ℝ (model m a) p := by
    simp only [differentiableAt_matrix, eventually_all]
    exact fun i j => (h i j).diff
  filter_upwards [hr, hp.eventually hd, he, hs] with x hx hd he hs
  exact form_agrees hx hd he hs

/-! Translate from centered to uncentered compactifying variables. -/

def weight (z : V 3) (p : P) := 1 - 2 * (p.2 ⬝ᵥ z) + p.1^2 * (z ⬝ᵥ z)

def shift (z : V 3) (p : P) : P :=
  (p.1 / √(weight z p), (weight z p)⁻¹ • (p.2 - p.1^2 • z))

lemma shift_zero : shift z 0 = 0 := by simp [shift]

lemma shift_recipe {u : P → Q} (hu : Recipes u) (hz : VR (fun _ => z)) :
    Recipes (u ∘ shift z) := by
  have hw : Recipe (weight z) :=
    (Recipe.one.sub (Recipe.two.mul (VR.snd.dot hz))).add
      ((Recipe.fst.pow 2).mul (hz.dot hz))
  have h : 0 < weight z 0 := by simp [weight]
  have ht : Recipe (fun p => (shift z p).1) :=
    Recipe.fst.div (hw.sqrt h) (Real.sqrt_pos.2 h).ne'
  have hv : VR (fun p => (shift z p).2) :=
    (VR.snd.sub (hz.smul (Recipe.fst.pow 2))).smul (hw.inv h.ne')
  exact ⟨fun i j => (hu.fst i j).comp ht hv shift_zero,
    fun i j => (hu.snd i j).comp ht hv shift_zero⟩

lemma shift_pin (x : V 3) (hx : 0 < rad x) : shift z (pin x) = pin (x-z) := by
  have h : weight z (pin x) = (rad x ^ 2)⁻¹ * rad (x-z)^2 := by
    have hc := inv_mul_cancel₀ (pow_ne_zero 2 hx.ne')
    rw [weight, pin]
    dsimp only
    rw [smul_dotProduct, smul_eq_mul, inv_pow, rad_sq (x-z), sub_dotProduct,
      dotProduct_sub, dotProduct_sub, dotProduct_comm z x, ← rad_sq x]
    rarith [hc]
  rw [shift, h, pin, pin]
  congr 1
  · dsimp only
    rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)), Real.sqrt_inv, Real.sqrt_sq hx.le,
      Real.sqrt_sq (rad_nonneg _), div_eq_mul_inv, mul_inv, ← mul_assoc, inv_inv,
      inv_mul_cancel₀ hx.ne', one_mul]
  · dsimp only
    rw [inv_pow, ← smul_sub, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (inv_ne_zero (pow_ne_zero 2 hx.ne')), mul_one]

lemma tip [SecondAPI]
    (hm : ∃ q : ℚ, (q : ℝ) = m)
    (hz : ∀ i, ∃ q : ℚ, (q : ℝ) = z i)
    (ha : ∀ i, ∃ q : ℚ, (q : ℝ) = a i) :
    Tip (rest m z a) := by
  have rf {x : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x) : Recipe (fun _ => x) := by
    obtain ⟨q, rfl⟩ := hx
    exact Recipe.rat _
  have h := model_mr (rf hm) (a := a) (fun i => rf (ha i))
  obtain ⟨hr, he⟩ := form_recipes h model_zero
  refine ⟨_, shift_recipe (z := z) hr (fun i => rf (hz i)), ?_, ?_⟩
  · rw [Function.comp_apply, shift_zero, he]
  · filter_upwards [rest_agrees (z := z) h, large_rad.eventually (eventually_gt_atTop 0)]
      with x e hx
    rw [e, Function.comp_apply, Function.comp_apply, shift_pin _ hx]

end Ember

open Constraint

public theorem sparkProvider [SecondAPI] [Adj.API] [Change.API]
    [Ana.CorrectAPI] [Launch.StrongLift] : SparkAPI where
  approximate {j v} hv {m q d} hd seed rat := by
    obtain ⟨R, he⟩ := seed.exact
    obtain ⟨e, he, ha, hc, R', _, htail⟩ := Ana.Build.with_tip hv hd
      (Ember.tip rat.1 rat.2.1 rat.2.2) he (Ana.dense_of _ seed.valid seed.witness)
    exact ⟨e, he, ha, hc, R', htail⟩

end Tail
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Tail.sparkProvider

/-!
## Getting the exact static member

Start in an open class, as in `Ana.AnalyticDatumAPI`, at a datum
with splice witness and exact Schwarzschild tail in isotropic
coordinates. Here we already have rational mass.

We'd like to match exactly the static member of the Kerr family
(as marked in Zd3.1). In order to do this, it's enough to implant
that member *at very large distance*, using a change of coordinates
transitioning across a shell. On the zoomed shell:

* `boost` goes from isotropic to marked radius.
* Replace this by `ψ`, which switches to identity at larger radius.
  Insert marked static data read through ψ.
* The resulting error in any fixed derivative order, compared to the
  marked tail on this shell, loses only order τ⁴ (use a secant,
  `implant_small` gives the little-o needed at order 3).

For the accounting in the strong topology we reuse the estimates
for density gluing; finally apply Spark.
-/
section
namespace Harmonic

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open _root_.Filter _root_.Set

open Tail

variable {x : V 3} {m : ℝ}

/-! ### The exact transition from marked-radius to isotropic data -/

lemma horizontal [SecondAPI] {g : V 3 → Mat 4 4}
    (hg : DifferentiableAt ℝ g x) (hs : Sliced (g x))
    (hc : ∀ y (i : Fin 3), g y i.succ 0 = 0) :
    (cut g x).2 = 0 := by
  have h (j : Fin 4) :
      g x 0 0 * (g x)⁻¹ 0 j = (1 : Mat 4 4) 0 j := by
    have hz (i : Fin 3) : g x 0 i.succ = 0 := by rw [← hs.isSymm.apply, hc]
    rw [← Matrix.mul_nonsing_inv _ hs.det_ne.isUnit, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
  have hn : g x 0 0 ≠ 0 := left_ne_zero_of_mul (by rw [h 0]; simp)
  have ho (i : Fin 3) : (g x)⁻¹ 0 i.succ = 0 :=
    (mul_eq_zero.mp ((h _).trans (Matrix.one_apply_ne (Fin.succ_ne_zero i).symm))).resolve_left hn
  ext i j
  rw [cut_snd hg hs]
  simp [ho, W, hc, pd]

lemma shape_axis (m : ℝ) (x : V 3) : (shape m 0 x).θ = 0 := by simp [Shape.θ, shape]

lemma rest_snd [SecondAPI] (hm : 0 ≤ m) (hr : m < rad x) :
    (rest m 0 0 x).2 = 0 := by
  let g (x : V 3) := kerr m 0 0 (tx 0 x)
  have he : stationary g = kerr m 0 0 := by
    funext y
    change kerr m 0 0 (tx 0 (sp y)) = _
    rw [kerr_eq, kerr_eq, sp_tx]
  have hx : m < rad (sp (tx 0 x) - 0) := by simpa
  rw [rest, ← he]
  have hg : DifferentiableAt ℝ g x := (cd_kerr (k := 1) contDiffAt_const contDiffAt_const
    contDiffAt_const (contDiffAt_const.tx contDiffAt_id) hm hx).differentiableAt (by simp)
  refine horizontal hg (kerr_sliced hm hx) fun y i => ?_
  dsimp only [g]
  rw [kerr_eq, sp_tx, sub_zero]
  simpa [Shape.leaned, shear_zero, pull_one, shape_axis] using
    (shape m 0 y).leaned_cross 0 i

def t (m : ℝ) (x : V 3) := m / (2 * rad x)
def boost (m : ℝ) (x : V 3) := (1 + t m x ^ 2) • x

lemma boost_deriv (hr : 0 < rad x) (v : V 3) :
    fderiv ℝ (boost m) x v =
      (1+t m x ^ 2) • v + (-2 * t m x ^ 2 * (dir x ⬝ᵥ v)) • dir x := by
  have hn := rad_pos_iff.1 hr
  have hd := ((hasDerivAt_inv hr.ne').const_mul (m/2)).pow 2
  have h := ((hd.comp_hasFDerivAt x (differentiableAt_rad hn).hasFDerivAt).const_add 1).smul
    (hasFDerivAt_id x)
  have ht (y : V 3) : t m y = m/2 * (rad y)⁻¹ := by rw [t, ← div_div, ← div_eq_mul_inv]
  unfold boost
  simp only [ht]
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, id_eq, smul_apply,
    fderiv_rad hn]
  congr 1
  simp only [dir, smul_smul, smul_eq_mul, ← inv_pow]
  congr 1
  norm_num only [Nat.cast_ofNat]
  rarith

lemma isotropic [SecondAPI] (hm : 0 ≤ m) (hr : m < rad x) :
    (rest m 0 0).pullback (boost m) x = Data.schwarzschild m x := by
  have hr₀ := hm.trans_lt hr
  let t := t m x
  let y := boost m x
  let S := shape m 0 y
  have hb : 0 < 1+t^2 := by positivity
  have ry : rad y = (1+t^2)*rad x := by unfold y boost; rw [rad_smul, abs_of_pos hb]
  have hy : m < rad y := ry.symm ▸ hr.trans_le
    (le_mul_of_one_le_left hr₀.le (le_add_of_nonneg_right (sq_nonneg t)))
  have hq : S.q * (1+t^2) = 2*t := by
    apply mul_right_cancel₀ hr₀.ne'
    rw [mul_assoc, ← ry, show S.q = m / rad y from rfl, div_mul_cancel₀ _ (hm.trans_lt hy).ne']
    have : t * (2*rad x) = m := div_mul_cancel₀ _ (by positivity)
    rarith [this]
  have hz : S.β = 0 := smul_zero _
  have hd : S.Δ * (1+t^2)^2 = (1-t^2)^2 := by
    rw [Shape.Δ, hz, zero_dotProduct, sub_mul, ← mul_pow, hq]
    rarith
  have hσ : S.σ * (1+t^2)^2 = (1+t)^4 := by
    rw [Shape.σ, hz, zero_dotProduct, add_mul, ← mul_pow, add_mul, hq]
    rarith
  have hj : (S.σ / S.Δ - S.σ) * (1-t^2)^2 = 4*t^2*S.σ := by
    rw [sub_mul, ← hd, ← mul_assoc, div_mul_cancel₀ _ (shape_good hm hy).Δ_pos.ne', hd]
    rarith
  have hn : dir x ⬝ᵥ dir x = 1 := by rw [← rad_sq, rad_dir (rad_pos_iff.1 hr₀), one_pow]
  have dn : S.n = dir x := dir_smul hb x
  have hu (v : V 3) :
      dir x ⬝ᵥ fderiv ℝ (boost m) x v = (1-t^2) * (dir x ⬝ᵥ v) := by
    rw [boost_deriv hr₀, dotProduct_add, dotProduct_smul, dotProduct_smul, hn,
      smul_eq_mul, smul_eq_mul]
    rarith
  apply Prod.ext
  · apply bil_ext
    intro v w
    change bil (pull (sliceMetric (kerr m 0 0 (tx 0 y))) _) _ _ = bil ((1+t)^4 • _) _ _
    rw [bil_pull, jacmat_mulVec, jacmat_mulVec, bil_sliceMetric, kerr_eq, sp_tx, sub_zero,
      Shape.bil_metric, shape_axis, smul_bil, bil_one]
    rw [dn, hu, hu, zero_dotProduct, zero_dotProduct, ← hσ]
    simp only [boost_deriv hr₀, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
      hn, smul_eq_mul, dotProduct_comm v (dir x)]
    rarith [hj * ((dir x ⬝ᵥ v) * (dir x ⬝ᵥ w))]
  · change pull (rest m 0 0 y).2 _ = 0
    rw [rest_snd hm hy, pull]
    simp

/-! ### Smooth tail substitution -/

def distort (m s : ℝ) (x : V 3) :=
  (1 + Real.smoothTransition (9 - 10 * rad x) * s * t m x ^ 2) • x

lemma distort_id (m : ℝ) : distort m 0 = id := by funext x; simp [distort]

lemma cd_distort (m : ℝ) {p : ℝ × V 3} (h : 0 < rad p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (distort m)) p := by
  have hr := (contDiffAt_rad (k := ∞) (rad_pos_iff.1 h)).comp p contDiffAt_snd
  unfold distort t Function.uncurry
  fun_prop (disch := positivity)

lemma cd_jac (m : ℝ) {p : ℝ × V 3} (h : 0 < rad p.2) :
    ContDiffAt ℝ ∞ (fun q => jacmat (distort m q.1) q.2) p := by
  have hd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (distort m q.1) q.2) p := by
    refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_snd (by simp)
    exact (cd_distort m h).comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hj := ((matCL 3 3).symm.contDiff.contDiffAt).comp p hd
  simpa only [Function.comp_def, ← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply] using hj

def sweep (m : ℝ) (p : ℝ × ℝ × V 3) :=
  (rest (p.1^2*m) 0 0).pullback (distort m p.2.1) p.2.2

lemma sweep_zero (m t : ℝ) (x : V 3) : sweep m (t, 0, x) = rest (t^2*m) 0 0 x := by
  simp only [sweep, distort_id, Data.pullback, Coord.pullback, jacmat_id, pull_one, id_eq]

lemma cd_sweep [SecondAPI] (hm : 0 ≤ m) {p : ℝ × ℝ × V 3}
    (h : 0 < rad p.2.2) (hr : p.1^2*m < rad (distort m p.2.1 p.2.2)) :
    ContDiffAt ℝ ∞ (sweep m) p := by
  have hd := (cd_distort m (p := p.2) h).comp p contDiffAt_snd
  have hj := (cd_jac m (p := p.2) h).comp p contDiffAt_snd
  let a (q : ℝ × ℝ × V 3) : (ℝ × V 3 × V 3) × V 3 :=
    ((q.1^2*m,0,0), distort m q.2.1 q.2.2)
  have ha : ContDiffAt ℝ ∞ a p :=
    (((contDiffAt_fst.pow 2).mul contDiffAt_const).prodMk contDiffAt_const).prodMk hd
  have hc := (cd_rest (p := a p) (mul_nonneg (sq_nonneg _) hm) (by simpa [a])).comp p ha
  exact ((hj.matrix_transpose.matrix_mul hc.fst).matrix_mul hj).prodMk
    ((hj.matrix_transpose.matrix_mul hc.snd).matrix_mul hj)

lemma secant [SecondAPI] (hm : 0 ≤ m) (hx : 0 < rad x) :
    Factor True (fun r => r^3)
      (fun q => sweep m (q.1,q.1^4,q.2) - rest (q.1^2*m) 0 0 q.2) (0,x) := by
  let p : ℝ × ℝ × V 3 := (0,0,x)
  have hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (sweep m) y := by
    have hn := (continuous_rad.comp (continuous_snd.comp continuous_snd)).continuousAt
        (x := p)
    have hc := (cd_distort m (p := p.2) hx).continuousAt.comp continuousAt_snd (x := p)
    have hr : p.1^2*m < rad (distort m p.2.1 p.2.2) := by simpa [p, distort_id] using hx
    have hv : ContinuousAt (fun q => q.1^2*m) p := (continuousAt_fst.pow 2).mul continuousAt_const
    filter_upwards [hn.eventually_const_lt hx,
      hv.eventually_lt (continuous_rad.continuousAt.comp hc) hr] with y using cd_sweep hm
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.mp hd
  obtain ⟨S, hs, he, -⟩ := PDE.exists_smooth_secant (isCompact_closedBall p (r/2))
    Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self r0))
      (fun y hy => (show ContDiffAt ℝ ∞ (sweep m) y from hr hy).contDiffWithinAt)
  let a (q : ℝ × V 3) := (q.1,q.1^4,q.2)
  let b (q : ℝ × V 3) := (q.1,(0:ℝ),q.2)
  let e (q : ℝ × V 3) : ℝ × ℝ × V 3 := (0,q.1,0)
  have ca : ContDiffAt ℝ ∞ a (0,x) :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.pow 4).prodMk contDiffAt_snd)
  have cb : ContDiffAt ℝ ∞ b (0,x) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have ce : ContDiffAt ℝ ∞ e (0,x) :=
    contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_const)
  refine ⟨_, (hs.contDiffAt.comp _ (ca.prodMk cb)).clm_apply ce, ?_, ?_⟩
  · have hK := Metric.closedBall_mem_nhds p (half_pos r0)
    have eq : a (0,x) = p := by simp [a,p]
    filter_upwards [(show Tendsto a (𝓝 (0,x)) (𝓝 p) from eq ▸ ca.continuousAt.tendsto) hK,
      cb.continuousAt hK] with q h k
    rw [← sweep_zero, he (a q) h (b q) k, ← map_smul]
    congr 1
    simp [a,b,e,pow_succ]
  · exact fun _ => .of_forall fun _ => map_zero _

/-! ### Implant the desired static member in place of the old one -/

open Ultra

def ψ (m : ℝ) (n : ℕ) := distort m (τ n^4)

lemma ψ_out {x : V 3} (hx : 0.9 < rad x) (m : ℝ) (n : ℕ) : ψ m n =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  change 0.9 < rad y at hy
  rw [ψ, distort, Real.smoothTransition.zero_of_nonpos (by linarith only [hy])]
  simp

lemma ψ_in {x : V 3} (hx : rad x < 0.8) (m : ℝ) (n : ℕ) :
    ψ m n =ᶠ[𝓝 x] boost (τ n^2*m) := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  change rad y < 0.8 at hy
  rw [ψ, distort, Real.smoothTransition.one_of_one_le (by linarith only [hy]), boost, t, t]
  congr 1
  rarith

lemma ψ_exterior (hx : x ∈ exterior) (m : ℝ) (n : ℕ) : ψ m n x ∈ exterior := by
  have h : 1 ≤ 1 + Real.smoothTransition (9 - 10 * rad x) * τ n^4 * t m x ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (pow_nonneg (τ_pos _).le _)) (sq_nonneg _))
  change 0.25 < rad _
  rw [ψ, distort, rad_smul]
  exact hx.trans_le (le_mul_of_one_le_left (rad_nonneg _)
    (h.trans (le_abs_self _)))

lemma ψ_det {n : Hy ℕ} (hn : Huge n) (m : ℝ) :
    Ev (∀ x ∈ exterior, (jacmat (ψ m n) x).det ≠ 0) := by
  have h : Ev (∀ x ∈ compact 0.9, (jacmat (ψ m n) x).det ≠ 0) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨y, hy, hxy⟩ := near_of_isCompact (isCompact_compact _) hx
    have hd := cd_jac m (p := (0, y)) (rad_pos_iff.2 (compact_off hy))
    have ht : Near (𝓝 0) (τ n^4) := by simpa using (near_τ hn).pow 4
    apply (ht.prodMk hxy).ev (hd.continuousAt.matrix_det.eventually_ne ?_)
    simp [distort_id, jacmat_id]
  filter_upwards [h] with _ h x hx
  rcases le_or_gt (rad x) 0.9 with hr|hr
  · exact h x ⟨hx.le, hr⟩
  · rw [(ψ_out hr m n).jacmat_eq, jacmat_id, Matrix.det_one]
    exact one_ne_zero

def implant (m : ℝ) (n : ℕ) : Data := (base m n).pullback (ψ m n)

lemma implant_out (hx : 0.9 < rad x) (m : ℝ) (n : ℕ) :
    implant m n x = base m n x := by
  have h := ψ_out hx m n
  simp only [implant, Data.pullback, Coord.pullback, h.eq_of_nhds, h.jacmat_eq,
    jacmat_id, id_eq, pull_one]

lemma implant_vac [CurvatureAPI] [TailAPI] {n : Hy ℕ} (hn : Huge n) (hm : 0 < m) :
    Ev (Vac exterior (implant m n)) := by
  filter_upwards [(TailAPI.baseline hm hn).vac, ψ_det hn m] with _ hv hd x hx
  have hψ := ψ_exterior hx m n
  have hf : ContDiffAt ℝ ∞ (ψ m n) x := by
    have h := cd_distort m (p := (τ n^4, x)) ((by norm_num : (0 : ℝ) < 0.25).trans hx)
    have := h.comp x ((contDiffAt_const (c := τ n^4)).prodMk contDiffAt_id)
    exact this
  obtain ⟨cd, vac⟩ := hv _ hψ
  exact ⟨Data.contDiffAt_pullback cd (hf.of_le (by simp)),
    vac.pullback (cd.of_le (by decide))
      ((isOpen_exterior.eventually_mem hψ).mono fun y hy => (hv y hy).2.toValidAt)
      (hf.of_le (by decide)) (hd x hx)⟩

variable {S : ℝ} {d : Data}

lemma zoom_static {n : ℕ} (h : d.StaticEnd m S) (hx : S ≤ R n * rad x) :
    zoom (R n) d x = Data.schwarzschild (τ n^2*m) x := by
  have hr : rad (R n • x) = R n * rad x := by rw [rad_smul, abs_of_pos (R_pos _)]
  have e := h _ (hx.trans_eq hr.symm)
  change ((d _).1, R n • (d (R n • x)).2) = _
  have he : τ n^2 * m / (2 * rad x) = m / (2 * (R n * rad x)) := by
    simp only [τ_sq, div_eq_mul_inv, mul_inv_rev]
    rarith
  simp only [e, Data.schwarzschild, smul_zero, hr, he]

variable [SecondAPI] {n : Hy ℕ}

lemma implant_in (hn : Huge n) (hm : 0 < m) (h : d.StaticEnd m S) :
    Ev (∀ x ∈ exterior, rad x < 0.8 → implant m n x = zoom (R n) d x) := by
  have hl : Near (𝓝 0) (τ n^2 * m) := by simpa using ((near_τ hn).pow 2).mul (.const m)
  have ht : Near atTop (R n) := tends_R.comp hn
  filter_upwards [hl.ev_lt (Near.const 0.25) (by norm_num),
    near_atTop.mp ht (S/0.25)] with _ hl ht x hx hr
  have he := ψ_in hr m n
  rw [implant, base_eq, zoom_static h ((div_le_iff₀ (by norm_num)).mp ht |>.trans
      (mul_le_mul_of_nonneg_left hx.le (R_pos _).le)),
    ← isotropic (mul_nonneg (sq_nonneg _) hm.le) (hl.trans hx)]
  simp only [Data.pullback, Coord.pullback, he.eq_of_nhds, he.jacmat_eq]

lemma implant_small (hn : Huge n) (hm : 0 < m) (j) :
    SmallC j shell (implant m n - base m n) (τ n ^ 3) := by
  let f (r : ℝ) : Data := fun x => sweep m (r,r^4,x) - rest (r^2*m) 0 0 x
  have h := Factor.smallC (d := f) (isCompact_compact 2) (near_τ hn)
    (fun x hx => secant hm.le (rad_pos_iff.2 (compact_off hx))) (τ_pow_ne n 3) j
  simp only [implant, base_eq]
  exact h.restrict shell_compact

variable [CurvatureAPI] [TailAPI]

lemma transition (hn : Huge n) (hm : 0 < m) (hd : d.SmoothVac) (hs : d.StaticEnd m S) (j) :
    ∃ w : Hy Data, Ev w.SmoothVac ∧
      Ev (∀ x, rad x < 0.75 → w x = zoom (R n) d x) ∧
      Ev (∀ x, 1.4 ≤ rad x → w x = base m n x) ∧
      SmallC j shell (w - base m n) (τ n ^ 3) := by
  let w : Hy Data := fun x =>
    if rad x < 0.75 then zoom (R n) d x else implant m n x
  have ho : Ev (EqOn w (implant m n) exterior) := by
    filter_upwards [implant_in hn hm hs] with _ h x hx
    dsimp only [w]
    split
    · rename_i hr
      exact (h x hx (hr.trans (by norm_num))).symm
    · rfl
  refine ⟨w, ?_, .of_forall fun _ hx => ite_eq_left hx, ?_, ?_⟩
  · filter_upwards [implant_vac hn hm, ho] with _ hv ho
    apply vac_univ.mp
    intro x _
    rcases lt_or_ge (rad x) 0.75 with h|h
    · have he : w =ᶠ[𝓝 x] zoom (R n) d :=
        (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => ite_eq_left hy
      have hi : (zoom (R n) d).SmoothVac := hd.zoom _
      exact ⟨hi.cd.contDiffAt.congr_of_eventuallyEq he, (hi.vac _).congr he⟩
    · exact hv.congr isOpen_exterior ho x ((by norm_num : (0.25:ℝ) < 0.75).trans_le h)
  · filter_upwards [ho] with _ ho x hx
    have hr := (by norm_num : (0.9:ℝ) < 1.4).trans_le hx
    have he : x ∈ exterior := (by norm_num : (0.25:ℝ) < 0.9).trans hr
    rw [ho he, implant_out hr]
  · refine (implant_small hn hm j).congr isOpen_shell ?_
    filter_upwards [ho] with _ ho
    intro x hx
    rw [Pi.sub_apply, Pi.sub_apply, ho (shell_exterior hx)]

public theorem provider [SparkAPI] [WeightAPI] [Static.API] : HarmonicAPI where
  build {j v d m S} _ hv hd hs hw := by
    have h := hv.strong _ _ _ hd
    obtain ⟨n, hn⟩ := exists_near (atTop (α := ℕ))
    obtain ⟨w, vac, inner, outer, small⟩ := transition hn h.pos h.toSmoothVac hs j
    obtain ⟨b, hb, seed⟩ := static_harvest hv hd hw hn vac inner outer small
    have hz : ∀ i, ∃ q : ℚ, (q : ℝ) = (0 : V 3) i := fun _ => ⟨0, by simp⟩
    obtain ⟨e, he, spark⟩ := SparkAPI.approximate hv hb seed ⟨⟨m, rfl⟩, hz, hz⟩
    have orders {d : Data} (hd : ((m : ℝ), 0, d) ∈ v)
        (t : Exact m 0 0 d ∨ Spark m 0 0 d) :
        ∀ k, Wide k d ∧ Strong k m 0 d := by
      obtain ⟨_, _, h, H⟩ := WeightAPI.close (hv.strong _ _ _ hd) zero_lt_one
      exact (H _ _ _ _ h t).1
    exact ⟨b, e, hb, he, seed.exact, spark, orders hb (.inl seed.exact), orders he (.inr spark)⟩

end Harmonic
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Harmonic.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
